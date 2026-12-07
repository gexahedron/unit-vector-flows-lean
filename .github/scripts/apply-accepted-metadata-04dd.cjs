'use strict';
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const crypto = require('node:crypto');
const cp = require('node:child_process');
const [repoArg, acceptanceFile] = process.argv.slice(2);
if (!repoArg || !acceptanceFile) throw new Error('Usage: node apply.cjs REPOSITORY ACTUAL_ACCEPTANCE_JSON');
const repo = fs.realpathSync(repoArg);
const read = p => fs.readFileSync(path.join(repo, p), 'utf8');
const hash = s => crypto.createHash('sha256').update(s, 'utf8').digest('hex');
const toolRoot = __dirname;
const program = fs.readFileSync(path.join(toolRoot, 'prepare.js'), 'utf8');
const specification = fs.readFileSync(path.join(toolRoot, 'spec.json'), 'utf8');
if (hash(program) !== '38f78bc8dcaaf2ea9beff9922e660e2eeb7bc3fb88fcaf6026859b109e8bf850' ||
    hash(specification) !== '376ee51f179f6eab201d0af6cc9c10530502e72e0429184952928f3358d2fb59')
  throw new Error('Reviewed transformation or specification changed');
const input = JSON.parse(fs.readFileSync(acceptanceFile, 'utf8'));
const edits = JSON.parse(specification);
const head = cp.execFileSync('git', ['rev-parse', 'HEAD'], {cwd: repo, encoding: 'utf8'}).trim();
if (head !== input.target_commit) throw new Error('Checkout is not the independently reviewed integration target');
if (cp.execFileSync('git', ['status', '--porcelain'], {cwd: repo, encoding: 'utf8'}).trim())
  throw new Error('Metadata must start from a clean checkout');
const paths = new Set([
  'blueprint/milestones.json', 'blueprint/atomic/catalogue.json',
  'blueprint/atomic/decisions.json', 'blueprint/evidence/complete-source-audit.json',
  'blueprint/atomic/manifest.json', 'blueprint/math-references.json',
  'blueprint/README.md', 'blueprint/coordination.md'
]);
for (const p of Object.keys(edits.source_hashes)) {
  if (p.startsWith('JainFirst/Pairwise/') ? input.groups.includes('ordinary') : input.groups.includes('face'))
    paths.add(p);
}
for (const group of input.groups) paths.add(input.gates[group].report_path);
if (input.groups.includes('face')) {
  paths.add(edits.generic_acceptance.path);
  paths.add('blueprint/frozen.lock.json');
  for (const p of Object.keys(JSON.parse(read('blueprint/frozen.lock.json')).files)) paths.add('blueprint/' + p);
}
input.files = Object.fromEntries([...paths].map(p => [p, read(p)]));
const build = vm.runInNewContext('(' + program + ')', {}, {timeout: 1000});
const result = build(input, edits, hash);
for (const [p, content] of Object.entries(result.files)) {
  if (!p.startsWith('blueprint/') || p.split('/').includes('..')) throw new Error('Unexpected output path');
  const target = path.join(repo, p);
  fs.mkdirSync(path.dirname(target), {recursive: true});
  fs.writeFileSync(target, content, 'utf8');
}
console.log(JSON.stringify({...result.summary, files: Object.keys(result.files)}, null, 2));
