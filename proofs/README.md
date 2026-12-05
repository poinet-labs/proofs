# Proof tools

Run these commands from `proofs/`. The solver skill and CLI require Node.js 22.18 or later.

## Install

```sh
npx skills add poinet-labs/skills --skill poinet-solver
```

Start a new Codex session and invoke `$poinet-solver`. To install the shell commands `poinet` and `gh-poinet`, run `npm ci && npm run build && npm link`. Set `POINET_URL` to the backend origin.

## Verify

```sh
npm ci
npm test
node --test .github/scripts/proof-ci.test.mjs
(cd lean && lake exe cache get)
node tools/verify.mjs 0001
```

The last two commands require Elan and the pinned Lean toolchain. GitHub Actions verifies submitted proofs against their exact commit. See the [submission guide](CONTRIBUTING.md).

## Sources

The verifier and isolation scripts derive from [pequalnp-proofs](https://github.com/open-goat/pequalnp-proofs/tree/bb4f27ea2a8fd3ff84bff9663aca8f1c118ac870). Each research problem records its source, revision and attribution in `problem.json`. See the [license](LICENSE).
