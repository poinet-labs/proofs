import { setTimeout as delay } from "node:timers/promises";
import type { Client } from "./client.mts";

export async function bind(request: Client, args: string[]): Promise<string> {
  const path = "/api/auth/github/device";
  const post = { method: "POST", authenticated: true } as const;
  const poll = (attempt: string, signal?: AbortSignal) =>
    request(path + "/poll", {
      ...post,
      body: JSON.stringify({ attempt }),
      signal,
    });

  if (
    args.length === 3 &&
    args[0] === "poll" &&
    args[1] === "--attempt" &&
    args[2]
  )
    return poll(args[2]);
  const mode = args[0];
  if (
    args.length &&
    !(args.length === 1 && (mode === "start" || mode === "--session"))
  )
    throw new Error(
      "Usage: bind [--session] | bind start | bind poll --attempt ID",
    );

  const raw = await request(path, post);
  const start = JSON.parse(raw);
  if (
    start?.verification_uri !== "https://github.com/login/device" ||
    typeof start.attempt !== "string" ||
    !start.attempt ||
    typeof start.user_code !== "string" ||
    !start.user_code ||
    !Number.isSafeInteger(start.expires_in) ||
    start.expires_in <= 0 ||
    !Number.isSafeInteger(start.interval) ||
    start.interval <= 0
  )
    throw new Error("Invalid GitHub device authorization.");
  if (mode === "start") return raw;

  console.error(
    "Open %s and confirm code %s to bind this wallet.",
    start.verification_uri,
    start.user_code,
  );
  const deadline = AbortSignal.timeout(start.expires_in * 1000);
  let interval: number = start.interval;
  while (true) {
    await delay(interval * 1000, undefined, { signal: deadline });
    const reply = JSON.parse(await poll(start.attempt, deadline));
    if (reply.status === "pending") {
      interval = Math.max(1, reply.interval || 1);
      continue;
    }
    if (reply.status !== "bound") throw new Error("Unexpected binding status.");
    if (mode === "--session") {
      if (!reply.token)
        throw new Error(
          "Binding succeeded but the server omitted the new access token.",
        );
      return JSON.stringify({
        identity: reply.identity,
        token: reply.token,
        expiresAt: reply.expiresAt,
      });
    }
    console.error(
      "GitHub bound. Refresh your session and export the new POINET_TOKEN.",
    );
    return JSON.stringify(reply.identity);
  }
}
