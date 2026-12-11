// Independent structural readback of the complete authenticated audit artifact.
// This checks representation and exact repeated types, not mathematical acceptance.
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const crypto = require('node:crypto');
const assert = require('node:assert/strict');

const [directory, reportPath] = process.argv.slice(2);
assert(directory && reportPath, 'Usage: node check-actual-dags.cjs EVIDENCE REPORT');
const validatorPath = path.join(__dirname, 'validate-expr-dag.js');
const validatorBytes = fs.readFileSync(validatorPath);
const sha256 = b => crypto.createHash('sha256').update(b).digest('hex');
assert.equal(sha256(validatorBytes), '63758cc40830c2bfc7841a3b4c11ea522f1708947f4bb3c14826ba9486014acf');
const validate = vm.runInNewContext(validatorBytes.toString('utf8') + '\nvalidateExprDag', {});
const names = ['RawSectionAudit', 'CompactAudit', 'MovingAudit', 'CompactSelectedAudit',
  'CompactCylindricalAudit', 'MovingRegularAttachmentAudit'];
const expectedCounts = [12, 1, 30, 5, 3, 19];
const rows = [], files = [], heads = new Map(), bodies = [], graphs = new Map();
let observations = 0, maxNodes = 0, maxWork = 0;
function graph(text, label) {
  assert.equal(typeof text, 'string', 'Complete expression must be a string: ' + label);
  const rawHash = sha256(text);
  let result = graphs.get(rawHash);
  if (!result) {
    const checked = validate(text);
    result = {sha256: rawHash, canonical_sha256: sha256(checked.canonical),
      bytes: Buffer.byteLength(text), nodes: checked.nodes, work: checked.work,
      closed: checked.closed, complete: checked.complete};
    assert(checked.closed && checked.complete);
    graphs.set(rawHash, result);
  }
  observations++;
  maxNodes = Math.max(maxNodes, result.nodes);
  maxWork = Math.max(maxWork, result.work);
  return result;
}
function read(relative) {
  const bytes = fs.readFileSync(path.join(directory, relative));
  files.push({path: relative, bytes: bytes.length, sha256: sha256(bytes)});
  return JSON.parse(bytes);
}
function visit(value, label) {
  if (typeof value === 'string' && value.startsWith('{')) {
    let parsed;
    try { parsed = JSON.parse(value); } catch { return; }
    if (parsed && parsed.schema === 'lean-expr-dag-v1') graph(value, label);
  } else if (Array.isArray(value)) {
    value.forEach((child, i) => visit(child, label + '/' + i));
  } else if (value && typeof value === 'object') {
    for (const [key, child] of Object.entries(value)) visit(child, label + '/' + key);
  }
}
for (let i = 0; i < names.length; i++) {
  const records = read('contracts/' + names[i] + '.json');
  assert(Array.isArray(records));
  assert.equal(records.length, expectedCounts[i]);
  for (const record of records) {
    assert.equal(typeof record.head, 'string');
    const type = graph(record.complete_type, record.head + '/type');
    if (heads.has(record.head)) assert.equal(heads.get(record.head), type.canonical_sha256);
    else heads.set(record.head, type.canonical_sha256);
    const row = {audit: names[i], name: record.head, type};
    if ('complete_definition_body' in record) {
      row.body = graph(record.complete_definition_body, record.head + '/body');
      bodies.push(record.head);
    }
    rows.push(row);
  }
  visit(read('audits/' + names[i] + '.json'), names[i]);
}
assert.equal(rows.length, 70);
assert.equal(heads.size, 67);
assert.equal(bodies.length, 3);
assert.equal(new Set(bodies).size, 3);
const report = {schema: 'relative-fredholm-actual-independent-dag-readback/v1',
  validator_sha256: sha256(validatorBytes), records: rows.length, distinct_heads: heads.size,
  complete_definition_bodies: bodies, graph_observations: observations,
  unique_exact_graphs: graphs.size, max_nodes: maxNodes, max_work: maxWork,
  all_closed_and_complete: true, repeated_full_types_equal: true, files, rows,
  mathematical_acceptance: 'separate full original-contract review required'};
fs.writeFileSync(reportPath, JSON.stringify(report, null, 2) + '\n');
console.log(JSON.stringify({records: rows.length, distinct_heads: heads.size, bodies: bodies.length,
  graph_observations: observations, unique_exact_graphs: graphs.size, max_nodes: maxNodes,
  max_work: maxWork, report_sha256: sha256(fs.readFileSync(reportPath))}));
