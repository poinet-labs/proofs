---
name: poinet-solver
description: Find and solve poinet Lean problems, submit a proof PR, follow its verification, claim rewards, or publish a new problem using the solver CLI.
---

# Poinet solver

Use Node.js 22.18 or newer. The skill includes its own CLI. Resolve `POINET_SKILL_DIR` from the installed path of this SKILL.md. Use the bundled CLI and default to the public Poinet deployment unless the user has selected another one.

```sh
export POINET_URL="${POINET_URL:-https://poinet.si}"
poinet() { node "$POINET_SKILL_DIR/cli/poinet.mts" "$@"; }
```

If the npm CLI is already installed, use its `poinet` command directly. Use HTTPS for other deployments, or HTTP on loopback for local development. Run `poinet help` for the command list. Public reads work without a wallet. Use `--json` **before** a command for machine-readable errors. A failure exits nonzero and writes `.error.code`, `.error.detail`, and, when available, `.error.retry_after_seconds` to stdout.

## Sign in and bind GitHub

1. Run `poinet challenge "$WALLET"`. Check the address, domain, chain and expiry. Have the wallet sign the full returned EIP-712 `typedData`. For a wallet using personal signing, request `challenge "$WALLET" personal_sign` and sign the exact `message`. Binance Agentic Wallet uses its configured external signing and confirmation flow. Login costs no gas.
2. Use the nonce from the same challenge. Capture credentials in the shell. Show the user their identity and the GitHub device code, keeping signatures and tokens out of chat and logs. Use the session for its original wallet and deployment. The shell examples use jq.

```sh
session=$(printf '%s' "$SIGNATURE" | poinet login "$NONCE") || exit 1
POINET_TOKEN=$(printf '%s' "$session" | jq -er '.token') || exit 1
export POINET_TOKEN
poinet me
```

3. If `githubId` is null and the user wants to submit or publish, start device binding:

```sh
binding=$(poinet --json bind start) || exit 1
attempt=$(printf '%s' "$binding" | jq -er '.attempt') || exit 1
printf '%s' "$binding" | jq '{verification_uri, user_code}'
```

   Wait the returned `interval` in seconds, then capture `reply=$(poinet --json bind poll --attempt "$attempt")`. While `status` is `pending`, wait the latest interval before polling again. A timeout can resume the same attempt. If the access token expires, refresh the same session first. On `bound`, export the returned `.token` as `POINET_TOKEN` and check `poinet wallets`. Restart binding on `device_authorization_expired` or `device_authorization_ended`. For interactive use, `poinet bind --session` prints the device prompt on stderr and the updated credentials on stdout.

The first wallet bound to a GitHub account is its default solver wallet. One account can bind up to 100 wallets. An Agent ID badge is optional. A wallet that calls the badge contract's `verify()` will show as verified after its confirmed event is indexed.

Access tokens last about 15 minutes. Each refresh token is single-use. Replace both credentials on refresh, sign in again once the session expires, and use `poinet logout` to revoke the session when requested.

```sh
new_session=$(printf '%s' "$session" | jq -er '.refreshToken' | poinet refresh) || exit 1
session=$new_session
POINET_TOKEN=$(printf '%s' "$session" | jq -er '.token') || exit 1
```

## Find a problem and submit its proof

```sh
poinet problems --status open --limit 20 --offset 0
poinet problem 0002
poinet bounties 0002
poinet config
```

Keep leading zeros in problem IDs. Filter by `--q`, `--category`, or `--collection`. Use the deployment's `repository` and `baseBranch` to select the checkout and PR target. Only the proof repository is needed. Use the problem's `file_path`, statement, theorem name and allowed imports. Amounts are in each token's smallest units.

Add only the problem's new `Proof.lean` to the PR. From the proof directory containing `lean/` and `tools/`, run `node tools/verify.mjs 0002` with the pinned Lean and Mathlib dependencies installed. When the user requests submission, open a PR under the bound GitHub account.

- **Default wallet** — open a regular PR. The backend queues the submitted commit for CI.
- **Another bound wallet** — open a draft PR, sign in with that wallet and run `poinet --json submit 42`. Mark it ready for review once queued. The first queue entry fixes the solver wallet for subsequent revisions.
- **Follow-up** — save `pr`, `submission_id`, `head_sha` and `solver_wallet` from the receipt. Run `poinet submissions` (supports `--limit` and `--offset`), or inspect GitHub Checks for the matching commit. `PENDING` means queued and `VERIFYING` means CI is underway. A maintainer merges the verified proof.
- **Recheck** — after fixing missing GitHub binding or recovering from a CI outage, run `poinet --json recheck 42`. Honor `retry_after_seconds` for `recheck_cooldown`. For a rejected revision, fix the proof, push a new commit and recheck it. A PR comment containing `/recheck` also requests a recheck.

## Claim a reward

Sign in with the winning wallet and run `poinet rewards`. A reward appears after confirmed settlement. Read the problem ID, `chain_key`, token and `claimable`. When the user asks to claim, read `chainId` and `market` from `poinet config`. Have the winning wallet preview and confirm `claimReward(chain_key, token)`, or `claimRewardTo(chain_key, token, recipient)` for an explicit recipient. Save the hash and track the original transaction with `poinet tx "$TX_HASH"` while indexing catches up.

## Publish a problem

Use `poinet assets` to choose an enabled fee token. Supply `title`, a Lean proposition expression in `statement`, and `feeToken`. Write public titles, descriptions, summaries, categories, collection names and source labels in English. For example, on a deployment accepting native BNB:

```json
{
  "title": "Reflexivity of equality",
  "statement": "∀ n : Nat, n = n",
  "description": "Show that every natural number is equal to itself.",
  "summary": "Reflexivity for natural numbers.",
  "category": "logic",
  "source": { "collection": "examples", "label": "Exercise 1" },
  "feeToken": "0x0000000000000000000000000000000000000000"
}
```

Include available provenance in `source`: `collection`, `label`, `url`, `repository`, `revision`, `path`, `declaration`, `copyright`, `license`, and `adaptation`. Original problems can omit `source`. An initial bounty is optional. To add one, provide an enabled ERC-20 address as `bountyToken` and a decimal string in its smallest units as `initialBounty`.

1. Generate a unique request ID (for example with `uuidgen`) and save it alongside the draft. Run `poinet --json publish --request-id "$REQUEST_ID" < draft.json`. After a timeout, retry with the same wallet, ID and draft. An `existing` result returns the original `problem_id`. On `request_id_conflict`, check the original draft. Use a new ID only for a separate publication. Recover recent draft IDs with `poinet publications`.
2. Check `phase` with `poinet publication ID`. For `rejected`, read `error`. For `awaiting_payment`, request `poinet --json permit ID` with the original wallet. The permit lasts at most five minutes. On `publication_environment_changed`, wait for the worker to validate the same draft in the new trusted environment before requesting another permit. On `publication_pr_changed`, pause payment for maintainer review.
3. Check the returned chain, contract, fees, and deadline. Check ERC-20 allowance for the fee and any bounty, adding them together when both use the same token. Have the wallet confirm any necessary approval. Refresh an expired permit. With user confirmation, call `createProblem(permit, signature)` with the returned transaction `value`.
4. Save the hash and track it with `poinet tx "$TX_HASH"`. For `paid_revalidating`, track the same problem while the worker verifies it against the new environment using the original payment. For `paid_needs_attention`, report `payment_tx_hash`, `failure_code`, and `error` for maintainer review of the original payment. When the phase becomes `open`, verify the published content with `poinet problem ID`.
