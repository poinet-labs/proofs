import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { once } from "node:events";
import { createServer } from "node:http";
import { text } from "node:stream/consumers";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

const cli = fileURLToPath(
  new URL("../skills/poinet-solver/cli/poinet.mts", import.meta.url),
);
const wallet = "0x" + "1".repeat(40);
const hash = "0x" + "2".repeat(64);

async function run(args, origin, input = "", token = "access") {
  const child = spawn(process.execPath, [cli, ...args], {
    env: { ...process.env, POINET_URL: origin, POINET_TOKEN: token },
    stdio: ["pipe", "pipe", "pipe"],
  });
  const done = once(child, "close");
  child.stdin.end(input);
  const [stdout, stderr, [code]] = await Promise.all([
    text(child.stdout),
    text(child.stderr),
    done,
  ]);
  return { code, stdout: stdout.trim(), stderr: stderr.trim() };
}

async function serve(t, handler) {
  const server = createServer(handler);
  server.listen(0, "127.0.0.1");
  await once(server, "listening");
  t.after(() => new Promise((resolve) => server.close(resolve)));
  return "http://127.0.0.1:" + server.address().port;
}

test("commands preserve API routes, credentials, filters and complete draft JSON", async (t) => {
  let received;
  const original = '{"number":9007199254740993123456}';
  const origin = await serve(t, async (req, res) => {
    received = {
      method: req.method,
      url: req.url,
      headers: req.headers,
      body: await text(req),
    };
    res.end(original);
  });
  const source = {
    collection: "examples",
    label: "Example 1",
    url: "https://example.org",
    path: "A.lean",
    repository: "org/proofs",
    revision: "abc",
    declaration: "Example",
    license: "MIT",
    copyright: "Author",
    adaptation: "Translated",
  };
  const draft = {
    title: "Example",
    description: "Description",
    summary: "Summary",
    category: "logic",
    statement: "True",
    source,
    feeToken: wallet,
    initialBounty: "9007199254740993123456",
    bountyToken: wallet,
  };
  const draftText = JSON.stringify(draft);
  const cases = [
    [
      [
        "problems",
        "--collection",
        "erdos",
        "--category",
        "logic",
        "--q",
        "prime number",
        "--offset",
        "20",
      ],
      "/api/problems?category=logic&collection=erdos&limit=20&offset=20&q=prime+number&status=open",
    ],
    [
      ["submissions", "--limit", "10"],
      "/api/me/submissions?limit=10&offset=0",
      true,
    ],
    [["problem", "0002"], "/api/problems/0002"],
    [["bounties", "0002"], "/api/problems/0002/bounties"],
    [["config"], "/api/market/config"],
    [["assets"], "/api/assets"],
    [["me"], "/api/me", true],
    [["wallets"], "/api/me/wallets", true],
    [["rewards"], "/api/me/rewards", true],
    [["publications"], "/api/me/publications", true],
    [["publication", "10000"], "/api/problems/10000/publication", true],
    [["permit", "10000"], "/api/problems/10000/publish-permit", true],
    [["tx", hash], "/api/me/transactions/" + hash, true],
    [
      ["challenge", wallet],
      "/api/auth/wallet/challenge",
      false,
      "POST",
      { wallet, format: "eip712" },
    ],
    [
      ["challenge", wallet, "personal_sign"],
      "/api/auth/wallet/challenge",
      false,
      "POST",
      { wallet, format: "personal_sign" },
    ],
    [
      ["login", "abc"],
      "/api/auth/wallet/verify",
      false,
      "POST",
      { nonce: "abc", signature: "signed" },
      "signed\n",
    ],
    [
      ["refresh"],
      "/api/auth/refresh",
      false,
      "POST",
      { refreshToken: "rotate" },
      "rotate",
    ],
    [["recheck", "42"], "/api/submissions/recheck", true, "POST", { pr: 42 }],
    [
      ["submit", "42"],
      "/api/submissions/recheck",
      true,
      "POST",
      { pr: 42, useSessionWallet: true },
    ],
    [
      ["publish", "--request-id", "saved-id"],
      "/api/problems",
      true,
      "POST",
      draft,
      draftText,
    ],
    [["publish"], "/api/problems", true, "POST", draft, draftText],
    [["logout"], "/api/auth/logout", true, "POST"],
  ];
  for (const [args, url, auth, method = "GET", body, input] of cases) {
    const result = await run(args, origin, input);
    assert.equal(result.code, 0, args + ": " + result.stderr);
    assert.equal(result.stdout, original);
    assert.equal(received.method, method);
    assert.equal(received.url, url);
    assert.equal(
      received.headers.authorization,
      auth ? "Bearer access" : undefined,
    );
    assert.equal(
      received.headers["idempotency-key"],
      args[1] === "--request-id" ? "saved-id" : undefined,
    );
    assert.deepEqual(
      received.body ? JSON.parse(received.body) : undefined,
      body,
    );
  }
});

test("device flow supports both single polls and interactive binding", async (t) => {
  let polls = 0;
  const device = {
    attempt: "one",
    interval: 1,
    expires_in: 30,
    user_code: "ABCD",
    verification_uri: "https://github.com/login/device",
  };
  const bound = {
    status: "bound",
    identity: { githubId: 42 },
    token: "new-access",
    expiresAt: "expiry",
  };
  const origin = await serve(t, async (req, res) => {
    assert.equal(req.headers.authorization, "Bearer access");
    assert.equal(req.method, "POST");
    if (req.url === "/api/auth/github/device")
      return res.end(JSON.stringify(device));
    assert.equal(req.url, "/api/auth/github/device/poll");
    assert.deepEqual(JSON.parse(await text(req)), { attempt: "one" });
    res.end(
      JSON.stringify(++polls % 2 ? { status: "pending", interval: 1 } : bound),
    );
  });
  const start = await run(["--json", "bind", "start"], origin);
  assert.deepEqual(JSON.parse(start.stdout), device);
  for (const status of ["pending", "bound"]) {
    const result = await run(
      ["--json", "bind", "poll", "--attempt", "one"],
      origin,
    );
    assert.equal(JSON.parse(result.stdout).status, status);
  }
  for (const args of [["bind"], ["bind", "--session"]]) {
    const result = await run(args, origin);
    assert.equal(result.code, 0, result.stderr);
    assert.match(result.stderr, /ABCD/);
    assert.deepEqual(
      JSON.parse(result.stdout),
      args.length === 1
        ? bound.identity
        : {
            token: bound.token,
            identity: bound.identity,
            expiresAt: bound.expiresAt,
          },
    );
  }
});

test("API errors retain reasons, cooldown and exit code; redirects are never followed", async (t) => {
  let status = 429;
  let requests = 0;
  const origin = await serve(t, (_req, res) => {
    requests++;
    res.writeHead(status, {
      "Content-Type":
        status === 429 ? "application/problem+json" : "text/plain",
      "Retry-After": "60",
      Location: "/redirected",
    });
    res.end(
      status === 429
        ? '{"code":"recheck_cooldown","detail":"Wait before rechecking"}'
        : "One proof file required",
    );
  });
  const result = await run(["--json", "recheck", "42"], origin);
  assert.equal(result.code, 1);
  const { error } = JSON.parse(result.stdout);
  assert.equal(error.status, 429);
  assert.equal(error.code, "recheck_cooldown");
  assert.equal(error.retry_after_seconds, 60);
  assert.match(error.detail, /Wait before rechecking/);
  status = 422;
  const plain = await run(["submit", "42"], origin);
  assert.equal(plain.code, 1);
  assert.equal(plain.stdout, "");
  assert.match(plain.stderr, /One proof file required/);
  status = 307;
  assert.equal((await run(["me"], origin)).code, 1);
  assert.equal(requests, 3);
});

test("rejects invalid inputs and missing credentials before sending a request", async () => {
  for (const [args, input] of [
    [["problem", "../me"]],
    [["problems", "--limit", "101"]],
    [["submissions", "--category", "logic"]],
    [["rewards"]],
    [["publish"], "[]"],
    [["recheck", "0"]],
    [["login", "abc"], "x".repeat(4097)],
    [["tx", "bad"]],
    [["challenge", "0x" + "0".repeat(40)]],
  ]) {
    const result = await run(
      ["--json", ...args],
      "http://localhost:1",
      input,
      "",
    );
    assert.equal(result.code, 1);
    assert.equal(JSON.parse(result.stdout).error.code, "cli_error");
  }
  const remote = await run(["me"], "http://example.com");
  assert.match(remote.stderr, /HTTPS/);
});
