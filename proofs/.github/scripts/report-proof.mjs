import { readFileSync, writeFileSync } from 'node:fs';

const [file, code, statementLog] = process.argv.slice(2);
const result = JSON.parse(readFileSync(file, 'utf8'));
result.verdict = code === '0' ? 'accepted' : code === '1' ? 'rejected' : 'fault';
if (statementLog && result.verdict === 'rejected') {
  const detail = readFileSync(statementLog, 'utf8').match(/^REJECTED \(statement\): (.+)$/m)?.[1];
  if (!detail) {
    result.verdict = 'fault';
  } else if (detail === 'expected a proposition in the pinned environment') {
    result.reason = 'Lean expects a proposition. For example, n = n is a proposition, and Nat is a type. Check the expression and any definitions it references.';
  } else if (detail === 'use mathematical notation and named definitions') {
    result.reason = 'Write the statement using a mathematical expression or an existing definition.';
  } else {
    result.reason = 'Lean could not validate the statement. ' + Array.from(detail.trim()).slice(0, 350).join('');
  }
}
writeFileSync(file, JSON.stringify(result, null, 2) + '\n');
console.log(`Proof verification: ${result.verdict}`);
process.exitCode = result.verdict === 'accepted' ? 0 : result.verdict === 'rejected' ? 1 : 3;
