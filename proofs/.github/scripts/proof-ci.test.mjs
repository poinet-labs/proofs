import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';

const path = 'lean/Problems/Outside/P0002/Proof.lean';
const statement = '∀ n : ℕ, 0 + n = n\n';
const proof = 'import Mathlib\n\ntheorem Problems.Outside.P0002.Proof : ∀ n : ℕ, 0 + n = n :=\n  Nat.zero_add\n';
const sha256 = (value) => createHash('sha256').update(value).digest('hex');

test('local Git PR intake and verification record', async (t) => {
  const dir = mkdtempSync(join(tmpdir(), 'unsorry-ci-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const repo = join(dir, 'repo');
  const proofRoot = join(repo, 'proofs');
  mkdirSync(proofRoot, { recursive: true });
  cpSync(new URL('./', import.meta.url), join(proofRoot, '.github/scripts'), { recursive: true });
  mkdirSync(join(proofRoot, 'tools'));
  cpSync(new URL('../../tools/check-lean.mjs', import.meta.url), join(proofRoot, 'tools/check-lean.mjs'));
  const git = (...args) => execFileSync('git', args, { cwd: repo }).toString().trim();
  const put = (file, content) => {
    const absolute = join(proofRoot, file);
    mkdirSync(join(absolute, '..'), { recursive: true });
    writeFileSync(absolute, content);
  };
  const commit = (message) => {
    git('add', '-A');
    git('-c', 'user.name=Fixture', '-c', 'user.email=fixture@example.invalid', 'commit', '-qm', message);
    return git('rev-parse', 'HEAD');
  };
  git('init', '-qb', 'main');
  put('lean/Problems/Outside/P0002/problem.json', '{"id":"0002","imports":["Mathlib"]}');
  put('lean/Problems/Outside/P0002/statement.txt', statement);
  put('lean/Problems/Outside/P0001/problem.json', '{"id":"0001","imports":["Mathlib"]}');
  put('lean/Problems/Outside/P0001/statement.txt', 'True\n');
  put('lean/Problems/Outside/P0001/Proof.lean', 'original\n');
  put('lean/Problems/Outside/P10000/problem.json', '{"id":"10000","imports":["Mathlib"]}');
  put('lean/Problems/Outside/P10000/statement.txt', statement);
  const base = commit('Catalog');

  const accept = (requested, output) => spawnSync(process.execPath, [
    '.github/scripts/prepare-proof.mjs', '42', requested, output,
  ], { cwd: proofRoot, encoding: 'utf8' });
  const readResult = (output) => JSON.parse(readFileSync(join(output, 'result.json'), 'utf8'));

  await t.test('accepts a five-digit problem path', () => {
    put(path.replace('P0002', 'P10000'), proof.replace('P0002', 'P10000'));
    const head = commit('Five-digit proof');
    git('update-ref', 'refs/unsorry/pr-head', head);
    git('checkout', '-q', '--detach', base);
    const output = join(dir, 'five-digit');
    const prepared = accept(head, output);
    assert.equal(prepared.status, 0, prepared.stderr);
    assert.equal(readResult(output).problem_id, '10000');
  });

  for (const [name, changes, message] of [
    ['one valid proof', () => put(path, proof), null],
    ['statement edit', () => { put(path, proof); put(path.replace('Proof.lean', 'statement.txt'), 'True'); }, /exactly one/],
    ['workflow edit', () => { put(path, proof); mkdirSync(join(repo, '.github/workflows'), { recursive: true }); writeFileSync(join(repo, '.github/workflows/authoritative.yml'), 'changed'); }, /exactly one/],
    ['multiple files', () => { put(path, proof); put('extra.txt', 'extra'); }, /exactly one/],
    ['proof overwrite', () => put(path.replace('P0002', 'P0001'), proof), /exactly one/],
    ['unknown problem', () => put(path.replace('P0002', 'P9999'), proof), /unknown/],
    ['non-regular file', () => symlinkSync('statement.txt', join(proofRoot, path)), /regular/],
    ['undeclared Mathlib module', () => put(path, proof.replace('Mathlib', 'Mathlib.Data.Nat.Basic')), /not declared/],
    ['undeclared import', () => put(path, proof.replace('Mathlib', 'Problems.Outside.P0001.Proof')), /import .* is not allowed/],
  ]) {
    await t.test(name, () => {
      git('checkout', '-q', '--detach', base);
      changes();
      const head = commit(name);
      git('update-ref', 'refs/unsorry/pr-head', head);
      git('checkout', '-q', '--detach', base);
      const output = join(dir, name);
      const prepared = accept(head, output);
      const result = readResult(output);
      if (message) {
        assert.equal(prepared.status, 1, prepared.stderr);
        assert.match(prepared.stderr, message);
        assert.equal(result.verdict, 'rejected');
        return;
      }

      assert.equal(prepared.status, 0, prepared.stderr);
      assert.equal(readFileSync(join(output, 'proof.lean'), 'utf8'), proof);
      assert.deepEqual(result, {
        problem_id: '0002', pr: 42, head_sha: head, base_sha: base,
        statement_sha256: sha256(statement), proof_sha256: sha256(proof),
        verdict: 'fault', checker_version: 'check-lean 4',
      });
      for (const [code, expected, status] of [['0', 'accepted', 0], ['1', 'rejected', 1], ['124', 'fault', 3]]) {
        const report = spawnSync(process.execPath, [
          '.github/scripts/report-proof.mjs', join(output, 'result.json'), code,
        ], { cwd: proofRoot });
        assert.equal(report.status, status);
        assert.equal(readResult(output).verdict, expected);
      }
      const stale = accept(base, join(dir, 'stale'));
      assert.equal(stale.status, 1);
      assert.match(stale.stderr, /head changed/);
    });
  }
});
