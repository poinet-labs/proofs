import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const [problemId] = process.argv.slice(2);
if (!/^[0-9]{4,}$/.test(problemId ?? '')) {
  console.error('Usage: node tools/verify.mjs <problem ID with at least four digits>');
  process.exit(3);
}

const root = fileURLToPath(new URL('../', import.meta.url));
const problemDir = `lean/Problems/Outside/P${problemId}`;
const result = spawnSync(process.execPath, [
  'tools/check-lean.mjs',
  `${problemDir}/Proof.lean`,
  `${problemDir}/statement.txt`,
  'check',
], { cwd: root, stdio: 'inherit' });

process.exitCode = result.status ?? 3;
