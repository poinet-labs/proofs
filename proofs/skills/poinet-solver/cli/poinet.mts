#!/usr/bin/env node
import { parseArgs } from "node:util";
import { ApiError, createClient } from "./client.mts";
import { bind } from "./bind.mts";

const usage = `Usage: poinet [--json] COMMAND

Set POINET_URL to your deployment. Protected commands use POINET_TOKEN.
Results are JSON on stdout. Wallet signatures and refresh tokens are read from stdin.
Put --json before a command to receive structured error output on stdout as well.

  problems [--q TEXT] [--status open|solved] [--category NAME] [--collection NAME] [--limit N] [--offset N]
  problem ID | bounties ID                   Read a statement or its rewards
  challenge ADDRESS [eip712|personal_sign]   Request a wallet login challenge
  login NONCE                               Read signature, output session credentials
  refresh                                   Read refresh token, output rotated credentials
  bind [--session]                          Connect GitHub; --session also outputs the new access token
  bind start                                Start GitHub device authorization and print the code and attempt
  bind poll --attempt ID                    Check a GitHub device authorization once
  me | wallets | rewards                    Read your identity, wallets or rewards
  submissions [--limit N] [--offset N]      Read your proof submissions, newest updates first
  recheck PR                                Ask to recheck your proof PR
  submit PR                                 Submit your proof PR with the signed-in wallet (start with a draft)
  publish [--request-id ID] < draft.json    Create a problem, or retry with the same request ID
                                            Optional: description, summary, category, source,
                                            initialBounty and bountyToken. Source fields:
                                            collection, label, url, repository, revision, path,
                                            declaration, copyright, license, adaptation
  publication ID | permit ID                Read publication progress or its payment permit
  publications                              List your recent publication drafts and their IDs
  config                                    Read the deployment chain, market, badge and repository
  assets | tx HASH                          Read asset settings or your transaction status
  logout                                    Revoke the current session's refresh token
`;

async function readInput(limit: number, message: string) {
  const chunks: Buffer[] = [];
  let size = 0;
  for await (const chunk of process.stdin) {
    size += chunk.length;
    if (size > limit) throw new Error(message);
    chunks.push(chunk);
  }
  const input = Buffer.concat(chunks).toString("utf8").trim();
  if (!input) throw new Error(message);
  return input;
}

function listQuery(command: string, args: string[]) {
  const text = { type: "string" } as const;
  const options: Record<string, { type: "string"; default?: string }> = {
    limit: { ...text, default: "20" },
    offset: { ...text, default: "0" },
  };
  if (command === "problems") {
    Object.assign(options, {
      status: { ...text, default: "open" },
      q: text,
      category: text,
      collection: text,
    });
  }
  const { values } = parseArgs({ args, options });
  const limit = Number(values.limit);
  const offset = Number(values.offset);
  if (
    !/^\d+$/.test(values.limit!) ||
    limit < 1 ||
    limit > 100 ||
    !/^\d+$/.test(values.offset!) ||
    !Number.isSafeInteger(offset)
  )
    throw new Error("Expected --limit 1–100 and a nonnegative --offset.");
  if (
    command === "problems" &&
    values.status !== "open" &&
    values.status !== "solved"
  )
    throw new Error("Expected --status open|solved.");
  const query = new URLSearchParams({
    limit: String(limit),
    offset: String(offset),
  });
  for (const key of ["status", "category", "collection", "q"] as const) {
    const value = values[key];
    if (value) query.set(key, value);
  }
  query.sort();
  return query.toString();
}

async function run(
  command: string | undefined,
  args: string[],
): Promise<string> {
  if (!command || ["help", "--help", "-h"].includes(command))
    return usage.trimEnd();
  const request = createClient(
    process.env.POINET_URL,
    process.env.POINET_TOKEN,
  );
  const auth = { authenticated: true };
  const post = { method: "POST" } as const;
  const [arg, second] = args;

  switch (command) {
    case "problems":
    case "submissions": {
      const query = listQuery(command, args);
      return command === "problems"
        ? request("/api/problems?" + query)
        : request("/api/me/submissions?" + query, auth);
    }
    case "problem":
    case "bounties":
    case "publication":
    case "permit": {
      if (args.length !== 1 || !/^\d{4,}$/.test(arg))
        throw new Error(
          "Supply a numeric problem ID, including its leading zeros.",
        );
      const path = "/api/problems/" + arg;
      if (command === "permit") return request(path + "/publish-permit", auth);
      if (command === "publication")
        return request(path + "/publication", auth);
      return request(command === "bounties" ? path + "/bounties" : path);
    }
    case "assets":
    case "config":
    case "me":
    case "wallets":
    case "rewards":
    case "publications":
    case "logout":
      if (args.length) throw new Error(command + " takes no arguments.");
      if (command === "assets") return request("/api/assets");
      if (command === "config") return request("/api/market/config");
      if (command === "logout")
        return request("/api/auth/logout", { ...post, ...auth });
      return request(command === "me" ? "/api/me" : "/api/me/" + command, auth);
    case "tx":
      if (args.length !== 1 || !/^0x[0-9a-f]{64}$/i.test(arg))
        throw new Error("Expected a 32-byte transaction hash.");
      return request("/api/me/transactions/" + arg, auth);
    case "challenge": {
      if (
        !arg ||
        args.length > 2 ||
        !/^(?:0x)?[0-9a-f]{40}$/i.test(arg) ||
        /^(?:0x)?0{40}$/i.test(arg)
      )
        throw new Error("Usage: challenge ADDRESS [eip712|personal_sign]");
      const format = second ?? "eip712";
      if (format !== "eip712" && format !== "personal_sign")
        throw new Error("Choose eip712 or personal_sign.");
      return request("/api/auth/wallet/challenge", {
        ...post,
        body: JSON.stringify({ wallet: arg, format }),
      });
    }
    case "login":
    case "refresh": {
      if (args.length !== (command === "login" ? 1 : 0))
        throw new Error(
          "Usage: login NONCE or refresh. Pass the secret on stdin.",
        );
      const secret = await readInput(
        4096,
        "Expected a signature or refresh token on stdin (up to 4096 bytes).",
      );
      if (command === "refresh")
        return request("/api/auth/refresh", {
          ...post,
          body: JSON.stringify({ refreshToken: secret }),
        });
      return request("/api/auth/wallet/verify", {
        ...post,
        body: JSON.stringify({ nonce: arg, signature: secret }),
      });
    }
    case "bind":
      return bind(request, args);
    case "submit":
    case "recheck": {
      const pr = Number(arg);
      if (
        args.length !== 1 ||
        !/^\d+$/.test(arg) ||
        !Number.isSafeInteger(pr) ||
        pr < 1
      )
        throw new Error("Expected a positive PR number.");
      const body =
        command === "submit" ? { pr, useSessionWallet: true } : { pr };
      return request("/api/submissions/recheck", {
        ...auth,
        ...post,
        body: JSON.stringify(body),
      });
    }
    case "publish": {
      if (
        args.length &&
        !(args.length === 2 && arg === "--request-id" && second)
      )
        throw new Error("Usage: publish [--request-id ID] < draft.json");
      const message =
        "Expected one publication draft JSON object on stdin (up to 2 MiB).";
      const draft = await readInput(2 * 1024 * 1024, message);
      try {
        JSON.parse(draft);
      } catch {
        throw new Error(message);
      }
      if (!draft.startsWith("{")) throw new Error(message);
      return request("/api/problems", {
        ...auth,
        ...post,
        body: draft,
        requestId: second,
      });
    }
    default:
      throw new Error(
        "Unknown command " + JSON.stringify(command) + " (see poinet help).",
      );
  }
}

const args = process.argv.slice(2);
const json = args[0] === "--json";
if (json) args.shift();
try {
  console.log(await run(args.shift(), args));
} catch (error) {
  const detail = error instanceof Error ? error.message : String(error);
  if (json) {
    const fields =
      error instanceof ApiError
        ? error.details
        : { status: 0, code: "cli_error", detail };
    console.log(JSON.stringify({ error: fields }));
  }
  console.error(detail);
  process.exitCode = 1;
}
