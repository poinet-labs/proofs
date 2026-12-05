import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { checkProofFile, MAX_BYTES, Refused } from './outside-guard.mjs';

const [pr, headSha, outputDir] = process.argv.slice(2);
const git = (...args) => execFileSync('git', args);
const text = (...args) => git(...args).toString().trim();
const hash = (bytes) => createHash('sha256').update(bytes).digest('hex');
const baseSha = text('rev-parse', 'HEAD');
const prefix = text('rev-parse', '--show-prefix');
const checkerVersion = text('show', 'HEAD:./tools/check-lean.mjs')
  .match(/export const CHECKER_VERSION = '([^']+)'/)[1];
const result = {
  problem_id: null,
  pr: Number(pr),
  head_sha: headSha,
  base_sha: baseSha,
  statement_sha256: null,
  proof_sha256: null,
  verdict: 'fault',
  checker_version: checkerVersion,
};

mkdirSync(outputDir, { recursive: true });
const saveResult = () => writeFileSync(join(outputDir, 'result.json'), JSON.stringify(result, null, 2) + '\n');
function reject(message) {
  result.verdict = 'rejected';
  saveResult();
  console.error(message);
  process.exit(1);
}

saveResult();
if (text('rev-parse', 'refs/unsorry/pr-head') !== headSha) {
  reject('The PR head changed. Run verification with its current SHA.');
}
const mergeBase = text('merge-base', baseSha, headSha);
const change = text('diff', '--no-renames', '--name-status', mergeBase, headSha);
const added = `A\t${prefix}`;
const relativeChange = change.startsWith(added) ? change.slice(added.length) : '';
const match = /^(lean\/Problems\/Outside\/P([0-9]{4,})\/Proof\.lean)$/.exec(relativeChange);
if (!match) reject('A PR must add exactly one proof file.');

const [, proofPath, problemId] = match;
const problemDir = proofPath.slice(0, -'/Proof.lean'.length);
result.problem_id = problemId;
const baseEntries = text('ls-tree', '--name-only', baseSha, '--',
  `${problemDir}/problem.json`, `${problemDir}/statement.txt`, proofPath).split('\n');
if (baseEntries.length !== 2 || baseEntries.includes(proofPath)) reject('The problem is unknown or already has a proof.');

const blob = `${headSha}:./${proofPath}`;
const entry = text('ls-tree', headSha, '--', proofPath);
if (!entry.startsWith('100644 blob ') || Number(text('cat-file', '-s', blob)) > MAX_BYTES) {
  reject('The proof must be a regular non-executable file of at most 512 KiB.');
}

const problem = JSON.parse(text('show', `${baseSha}:./${problemDir}/problem.json`));
const statement = git('show', `${baseSha}:./${problemDir}/statement.txt`);
const proof = git('show', blob);
result.statement_sha256 = hash(statement);
result.proof_sha256 = hash(proof);
saveResult();

const moduleName = proofPath.slice('lean/'.length, -'.lean'.length).replaceAll('/', '.');
try {
  const imports = checkProofFile(proof, problem.imports, moduleName);
  for (const name of imports) {
    if (!problem.imports.includes(name)) reject(`Import ${name} is not declared for this problem.`);
  }
} catch (error) {
  if (!(error instanceof Refused)) throw error;
  reject(error.message);
}

writeFileSync(join(outputDir, 'proof.lean'), proof);
