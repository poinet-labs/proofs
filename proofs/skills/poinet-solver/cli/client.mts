import { STATUS_CODES } from "node:http";
import { isIPv4 } from "node:net";

interface ErrorDetails {
  status: number;
  code: string;
  detail: string;
  retry_after_seconds?: number;
}

export class ApiError extends Error {
  readonly details: ErrorDetails;

  constructor(details: ErrorDetails) {
    super(details.detail);
    this.details = details;
  }
}

interface RequestOptions {
  method?: "GET" | "POST";
  authenticated?: boolean;
  body?: string;
  requestId?: string;
  signal?: AbortSignal;
}

export function createClient(
  origin: string | undefined,
  token: string | undefined,
) {
  if (!origin || !URL.canParse(origin))
    throw new Error("Set POINET_URL to the deployment URL.");
  const url = new URL(origin);
  if (url.username || url.password || url.search || url.hash)
    throw new Error("Set POINET_URL to the deployment URL.");
  const host = url.hostname;
  const local =
    host === "localhost" ||
    host === "[::1]" ||
    (isIPv4(host) && host.startsWith("127."));
  if (url.protocol !== "https:" && !(local && url.protocol === "http:"))
    throw new Error("Use HTTPS for a remote deployment.");

  const base = url.href.replace(/\/+$/, "");
  return async function request(
    path: string,
    options: RequestOptions = {},
  ): Promise<string> {
    const { method = "GET", authenticated, body, requestId, signal } = options;
    const headers = new Headers({ Accept: "application/json" });
    if (authenticated) {
      if (!token)
        throw new Error("Set POINET_TOKEN to your wallet access token.");
      headers.set("Authorization", "Bearer " + token);
    }
    if (body !== undefined) headers.set("Content-Type", "application/json");
    if (requestId) headers.set("Idempotency-Key", requestId);
    const timeout = AbortSignal.timeout(20_000);
    let response: Response;
    let raw: string;
    try {
      response = await fetch(base + path, {
        method,
        headers,
        body,
        redirect: "manual",
        signal: signal ? AbortSignal.any([timeout, signal]) : timeout,
      });
      raw = (await response.text()).trim();
    } catch (error) {
      throw new ApiError({
        status: 0,
        code: "transport_error",
        detail: error instanceof Error ? error.message : String(error),
      });
    }
    if (!response.ok) {
      const status = response.status;
      let code = (STATUS_CODES[status] ?? "HTTP error")
        .toLowerCase()
        .replaceAll(" ", "_");
      let detail = raw.slice(0, 4096);
      if (response.headers.get("content-type")?.includes("json")) {
        try {
          const problem = JSON.parse(detail);
          if (typeof problem?.code === "string" && problem.code)
            code = problem.code;
          detail = typeof problem?.detail === "string" ? problem.detail : "";
        } catch {
          detail = "";
        }
      }
      const message = method + " " + path + ": HTTP " + status;
      const error: ErrorDetails = {
        status,
        code,
        detail:
          detail && !detail.startsWith("<") ? message + ": " + detail : message,
      };
      const retry = response.headers.get("retry-after");
      if (status === 429 && retry) {
        if (/^[1-9]\d*$/.test(retry)) error.retry_after_seconds = Number(retry);
        error.detail += " (Retry-After: " + retry + ")";
      }
      throw new ApiError(error);
    }
    // Forward the original JSON so integer literals retain their precision.
    JSON.parse(raw);
    return raw;
  };
}

export type Client = ReturnType<typeof createClient>;
