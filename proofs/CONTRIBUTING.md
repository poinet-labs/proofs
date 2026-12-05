# Submit a Lean proof

1. Pick a problem directory under `lean/Problems/Outside/` without a `Proof.lean`.
2. Add `Proof.lean` with a theorem whose full name matches the module path. For `P0001`, use `Problems.Outside.P0001.Proof`.
3. For a trusted local proof, run `node tools/verify.mjs <id>`.
4. Push to your fork and run `gh pr create` targeting the proof repository. Include only the new proof file. The statement and metadata live on the target branch.

`P0001` contains a completed example.

For the rehearsal, choose `P0002`. A maintainer runs **Verify Proof** with the PR number and exact head SHA. Open the run from the repository Actions tab and download its `proof-result` artifact. A proof change requires a fresh run.
