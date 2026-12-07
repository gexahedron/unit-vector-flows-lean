"""Read-only factual graph/receipt review of the completed fixed hosted epoch.

No Lean, helper, assembler, staging or integration code is imported or executed.
Only the two outside review-result files at the end are written.
"""
import ast
from collections import Counter
import graphlib
import hashlib
import json
from pathlib import Path
import re
import subprocess
import zipfile

B = Path('/workspace/scratch/8cfeab54e326/build')
R = B.parent / 'unit-vector-flows-lean'
D = Path('/tmp/jain-8cfeab54e326-publication/hosted-candidate-47659476237')
EXPECTED = '7d58d0e90075fe42ca47998249a084420d2371ea91c3315271358a03db2fb0e8'
PROOF = '11248a73024068183c228d8436dbe1ff88c0328b'
HELPER = '92c6f57ff72e9e412c42a6cfaafd4f860cc817ab'
BASE = '1cabafaff1e8a0c9833e419511dd08a774218a27'
PARTS = ('.olean', '.olean.private', '.olean.server', '.ir', '.ilean', '.ir.sig')
fingerprints = {}
sha = lambda raw: hashlib.sha256(raw).hexdigest()
canon = lambda obj: json.dumps(obj, sort_keys=True, separators=(',', ':')).encode()


def stamp(path):
    s = path.stat()
    return s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns


def read(path):
    path = Path(path)
    before = stamp(path)
    if path in fingerprints:
        assert fingerprints[path] == before
    raw = path.read_bytes()
    assert stamp(path) == before
    fingerprints[path] = before
    return raw


def git(*args):
    return subprocess.check_output(['git', '-C', str(R), *args])


def blobs(commit):
    result = {}
    for row in git('ls-tree', '-rz', '--full-tree', commit).split(b'\0'):
        if row:
            head, path = row.split(b'\t', 1)
            mode, kind, oid = head.split()
            if kind == b'blob':
                result[path.decode()] = oid.decode()
    return result


candidate_raw = read(D / 'candidate.json')
assert sha(candidate_raw) == EXPECTED
C = json.loads(candidate_raw)
assert C['status'] == 'pending-independent-acceptance' and C['source']['proofCommit'] == PROOF
V, H = C['verification'], C['verification']['hosted']
assert H['helperCommit'] == HELPER and str(H['runId']) == '47659476237' and str(H['runAttempt']) == '1'
targets = set(V['expectedStrictRoots'])
assert len(targets) == 13 and targets == set(V['strictReceipts']) and V['freshRootCount'] == 13
logical, compiler = H['logicalRepository'], V['compilerSha256']
head = git('rev-parse', 'HEAD').decode().strip()
zip_path = D / H['archive']['path']
zip_raw = read(zip_path)
assert sha(zip_raw) == H['archive']['sha256'] == 'b2a94cb232207142828a3a158e2bf96b2f3e4bf0dfb34ae50ae8a761904afb90'
assert len(zip_raw) == H['archive']['bytes'] == 16809784
provider = json.loads(read(D / H['providerMetadata']['path']))['structuredContent']
artifact = next(x for x in provider['artifacts'] if x['id'] == 15993346865)
assert artifact['digest'] == 'sha256:' + sha(zip_raw) and artifact['size_in_bytes'] == len(zip_raw)
assert artifact['workflow_run']['head_sha'] == HELPER and artifact['workflow_run']['id'] == 47659476237
jobs = json.loads(read(D / H['jobsMetadata']['path']))['structuredContent']['jobs']
job = next(x for x in jobs if x['id'] == H['providerJobId'])
assert job['conclusion'] == 'success'

with zipfile.ZipFile(zip_path) as archive:
    names = archive.namelist()
    assert len(names) == len(set(names))
    manifest_raw = archive.read('manifest.json')
    manifest = json.loads(manifest_raw)
    assert sha(manifest_raw) == H['manifest']['sha256']

    def raw(name):
        value = archive.read(name)
        assert sha(value) == manifest['files'][name]['sha256']
        assert len(value) == manifest['files'][name]['bytes']
        return value

    nodes = json.loads(raw('current-closure.json'))
    before = json.loads(raw('ci-bootstrap/source-config-before.json'))
    hashes = json.loads(raw('ci-bootstrap/source-config-after.json'))
    assert before == hashes
    provenance = json.loads(raw('ci-bootstrap/provenance.json'))
    assert provenance['closure_sha256'] == sha(raw('current-closure.json')) == H['sourceClosure']['sha256']
    assert provenance['repository']['head'] == PROOF
    external = json.loads(raw('ci-bootstrap/external-artifacts.json'))
    hosted = json.loads(raw('cylindrical-zero-acceptance-candidate.json'))
    assert hosted['source_replay_validation'] == H['sourceReplayValidation']
    assert hosted['proof_source_commit'] == PROOF and hosted['workflow_commit'] == H['githubSha']
    assert hosted['workflow_sha'] == H['workflowSha'] and hosted['target_receipts'] == V['originalReceiptSha256']
    assert H['githubSha'] == H['workflowSha'] == 'e8f5e2e52916e403aaef3e31fab5e5ba6d676dae'
    assert len({PROOF, HELPER, H['githubSha']}) == 3
    policy_raw = raw('transitive-source-replay-policy.json')
    policy = json.loads(policy_raw)
    project = {m for m, n in nodes.items() if n['root'] == logical}
    assert len(nodes) == 10212 and len(project) == 1913 and len(external) == 8299
    assert set(external) == set(nodes) - project
    assert provenance['external_module_count'] == len(external) and provenance['artifact_part_count'] == 6 * len(external)
    configurations = V['configurationSha256']
    global_configs = {logical + '/' + p: h for p, h in configurations.items()}
    assert all(hashes[p] == h for p, h in global_configs.items())
    checked = json.loads(read(D / H['projectSourceCheck']['path']))
    expected_paths = {m.replace('.', '/') + '.lean' for m in project}
    assert set(checked['projectSourceSha256']) == expected_paths and checked['actualHostedProofCommit'] == PROOF
    paths = sorted(expected_paths | set(configurations))
    batch = subprocess.run(['git', '-C', str(R), 'cat-file', '--batch'], input=('\n'.join(PROOF + ':' + p for p in paths) + '\n').encode(), stdout=subprocess.PIPE, check=True).stdout
    source_bytes, offset = {}, 0
    for path in paths:
        end = batch.index(b'\n', offset)
        header = batch[offset:end].split()
        assert len(header) == 3 and header[1] == b'blob'
        size = int(header[2]); start = end + 1
        value = batch[start:start + size]
        assert batch[start + size:start + size + 1] == b'\n'
        expected = checked['projectSourceSha256'].get(path, configurations.get(path))
        assert sha(value) == expected == hashes[logical + '/' + path] == sha(read(R / path))
        source_bytes[path] = value
        offset = start + size + 1
    assert offset == len(batch)
    assert {p: checked['projectSourceSha256'][p] for p in C['source']['ownedSourceSha256']} == C['source']['ownedSourceSha256']
    changed_at_integration = set(git('diff', '--name-only', '--no-renames', '-z', PROOF, head).decode().split('\0'))
    assert not changed_at_integration.intersection(paths)
    p = 'paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex'
    assert sha(read(R / p)) == C['source']['paperSourceSha256'] and p not in changed_at_integration

    # Existing official Lean header-parser evidence covers these 1751 project nodes.
    old_graph = json.loads(read(B / 'hosted-local-header-graph-review-47650057083.json'))
    extension = json.loads(read(B / 'retained-member-energy-index-static-closure-review-58474e6a.json'))
    plan_raw = read(Path(extension['baseline_plan']))
    assert sha(plan_raw) == extension['baseline_plan_sha256']
    plan = json.loads(plan_raw)
    old_project = {m: n for m, n in plan['nodes'].items() if n['origin'] == 'project'}
    assert len(old_project) == 1751 and set(old_project) <= project
    for module, n in old_project.items():
        imports = [row[0] for row in n['imports']]
        assert imports[:2] == ['Init', 'Init']
        imports = imports[2:]
        if module == 'JainFirst.Pairwise.NativeCylindricalIsolatedFinitenessAligned':
            imports = nodes[module]['imports'].copy()
            imports.remove('JainFirst.Unconditional.CrossBlock.Energy.RetainedMemberEnergyIndex')
            assert imports == [row[0] for row in n['imports']][2:]
        else:
            assert nodes[module]['imports'] == imports

    # Independently inspect every actual project header. This is a bounded lexical
    # source check, not an additional execution of Lean.Elab.parseImports.
    header_first_body = Counter()
    def project_imports(value):
        text = value.decode(); position = nesting = 0; line = ''; result = []
        while position < len(text):
            pair = text[position:position + 2]
            if pair == '/-': nesting += 1; position += 2; continue
            if nesting and pair == '-/': nesting -= 1; position += 2; continue
            char = text[position]; position += 1
            if not nesting and pair == '--':
                newline = text.find('\n', position)
                position = len(text) if newline < 0 else newline
                continue
            if nesting and char != '\n': continue
            if char != '\n': line += char; continue
            stripped, line = line.strip(), ''
            if not stripped or stripped in {'module', 'prelude'}: continue
            match = re.fullmatch(r'(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z_][A-Za-z_0-9.]*(?:\s+[A-Za-z_][A-Za-z_0-9.]*)*)', stripped)
            if match:
                result.extend(match[1].split()); continue
            assert not re.search(r'\bimport\b', stripped), stripped
            assert stripped not in nodes, 'Unhandled bare module continuation'
            header_first_body[stripped.split()[0]] += 1
            return result
        assert not line.strip() and nesting == 0
        return result
    for module in project:
        assert project_imports(source_bytes[module.replace('.', '/') + '.lean']) == nodes[module]['imports'], module

    proof_tree, baseline_tree = blobs(PROOF), blobs(BASE)
    changed = {p[:-5].replace('/', '.') for p, oid in proof_tree.items() if p.startswith('JainFirst/') and p.endswith('.lean') and baseline_tree.get(p) != oid}
    assert policy['baseline_immutable_source'] == BASE and set(policy['changed_project_sources']) == changed
    seeds = set(policy['seeds'])
    assert policy['seeds'] == sorted(changed | targets)
    graph = {m: set(n['imports']) for m, n in nodes.items()}
    order = list(graphlib.TopologicalSorter(graph).static_order())
    builtins = set(order) - set(nodes)
    assert all(m.split('.')[0] in {'Init', 'Lean', 'Std', 'Lake'} for m in builtins)
    bit = {m: 1 << i for i, m in enumerate(sorted(nodes))}
    digest, mask, affected = {}, {}, {}
    def options(module, root):
        if root.endswith('/mathlib') and module.split('.')[0] in {'Mathlib', 'Archive', 'Counterexamples'}:
            return ['-Dpp.unicode.fun=true', '-DautoImplicit=false', '-DmaxSynthPendingDepth=3', '-Dweak.linter.unreachableTactic=false', '-Dweak.linter.unnecessarySeqFocus=false', '-Dweak.linter.mathlibStandardSet=true', '-Dweak.linter.style.header=true', '-Dweak.linter.checkInitImports=true', '-Dweak.linter.allScriptsDocumented=true', '-Dweak.linter.style.longFile=1500']
        if root.endswith('/TauCeti') and module.split('.')[0] == 'TauCeti':
            return ['-Dweak.linter.mathlibStandardSet=true', '-Dweak.linter.unusedVariables.analyzeTactics=true', '-Dweak.linter.style.longFile=1500', '-Dweak.linter.style.longFileDefValue=1500', '-Dweak.linter.style.header=true', '-DwarningAsError=true']
        return []
    for module in order:
        if module not in nodes:
            value = {'builtin': module, 'compiler': compiler}; mask[module] = 0; affected[module] = False
        else:
            n = nodes[module]; package = {} if n['root'] == logical else {n['root'] + '/' + p: hashes[n['root'] + '/' + p] for p in ('lakefile.lean', 'lakefile.toml', 'lean-toolchain', 'lake-manifest.json') if n['root'] + '/' + p in hashes}
            value = {'module': module, 'source': n['source'], 'source_sha256': hashes[n['source']], 'configuration': global_configs, 'packageConfiguration': package, 'packageOptions': options(module, n['root']), 'compiler': compiler, 'imports': [[p, digest[p]] for p in n['imports']]}
            mask[module] = bit[module]
            for child in n['imports']: mask[module] |= mask[child]
            affected[module] = module in seeds or any(affected[p] for p in n['imports'])
        digest[module] = sha(canon(value))
    reached = 0
    for module in targets: reached |= mask[module]
    assert reached.bit_count() == len(nodes)
    cert = lambda m: {'schema': 'recursive-source-dag-sha256-v1', 'module': m, 'sha256': digest[m], 'source_modules': mask[m].bit_count()}
    artifacts = {}
    for module, q in external.items():
        n = nodes[module]; stem = n['output'][:-6]
        assert not affected[module] and q['source_sha256'] == hashes[n['source']] and set(q['artifacts']) == set(PARTS)
        artifacts[module] = {}
        for suffix, part in q['artifacts'].items():
            assert part['path'] == stem + suffix and re.fullmatch('[0-9a-f]{64}', part['sha256'])
            artifacts[module][part['path']] = part['sha256']
    receipts, receipt_hashes, owned_rows = {}, {}, []
    for module in sorted(project):
        value = raw('receipts/' + module + '.json'); q = json.loads(value); n = nodes[module]
        assert q['module'] == module and q['exit_code'] == 0 and q['stable'] is True and q['all_six_artifacts'] is True
        assert q['source_and_imports_before'] == q['source_and_imports_after']
        assert set(q['artifacts']) == {n['output'][:-6] + s for s in PARTS}
        assert q['compilerDistribution'] == {'release': 'v4.36.0', 'lean_binary_sha256': compiler}
        assert q['cwd'] == logical and q['packageOptions'] == [] and q['packageConfiguration'] == {}
        assert q['command'][0] == H['logicalCompiler'] and q['command'][1] == '-j1'
        log = raw('logs/' + module + '.log'); assert sha(log) == q['log_sha256']
        if affected[module]:
            replay = q['sourceReplay']
            assert replay['kind'] == 'fresh-compiler' and replay['strictInvocation'] == q['warningAsError']
            assert replay['before'] == replay['after'] == cert(module)
        if module in targets:
            entry = V['strictReceipts'][module]
            assert sha(value) == entry['sha256'] == hosted['target_receipts'][module]
            assert read(D / entry['path']) == value and q['warningAsError'] is True
            e = q['ciExecution']
            assert str(e['GITHUB_RUN_ID']) == '47659476237' and str(e['GITHUB_RUN_ATTEMPT']) == '1'
            assert e['GITHUB_SHA'] == H['githubSha'] and e['CONSERVATION_CI_WORKFLOW_SHA'] == H['workflowSha']
            assert hosted['started_unix'] <= e['started_unix_time'] <= e['finished_unix_time'] <= hosted['finished_unix']
            assert q['command'] == [H['logicalCompiler'], '-j1', '-M10000', '-DwarningAsError=true', '-o', n['output'], '-i', n['output'][:-6] + '.ilean', n['source']]
            owned_rows.append({'module': module, 'receiptSha256': sha(value), 'sourceCertificate': cert(module), 'ciExecution': e, 'seconds': q['seconds'], 'logSha256': sha(log), 'artifactCount': len(q['artifacts'])})
        artifacts[module] = q['artifacts']; receipts[module] = q; receipt_hashes[module] = sha(value)
    for module, q in receipts.items():
        n = nodes[module]; expected = {n['source']: hashes[n['source']], **global_configs}
        for child in n['imports']:
            if child in nodes:
                expected[nodes[child]['source']] = hashes[nodes[child]['source']]
                expected.update(artifacts[child])
        assert q['source_and_imports_after'] == expected, module
    expected_affected = {m for m in nodes if affected[m]}
    replay = hosted['source_replay_validation']
    assert replay['policy_sha256'] == sha(policy_raw)
    assert replay['affected_count'] == len(expected_affected) == len(replay['validated']) == 25
    assert {x['module'] for x in replay['validated']} == expected_affected
    for row in replay['validated']:
        m = row['module']
        assert row['certificate'] == cert(m) and row['receipt_sha256'] == receipt_hashes[m]
        assert row['receipt'] == '/workspace/scratch/33b22a72589c/build/receipts/' + m + '.json'
    replay_runs = Counter(str(receipts[m].get('ciExecution', {}).get('GITHUB_RUN_ID', 'unrecorded')) for m in expected_affected)
    inventory_raw = read(D / C['audit']['inventory'])
    assert sha(inventory_raw) == C['audit']['inventorySha256'] == 'eb1dea4ca2ed831916f9baa4ec7c185ff3576f6156687da6d04796ac3bc3fcdd'

assert git('rev-parse', 'HEAD').decode().strip() == head
for path, before in fingerprints.items(): assert stamp(path) == before, path
assert sha(read(D / 'candidate.json')) == EXPECTED
result = {'status': 'independent-factual-review-passed-not-coordinator-acceptance',
          'candidateSha256': EXPECTED, 'archiveSha256': sha(zip_raw), 'archiveBytes': len(zip_raw),
          'actualHostedProof': PROOF, 'helperProviderHead': HELPER, 'githubMergeIdentity': H['githubSha'],
          'workflowIdentity': H['workflowSha'], 'currentIntegrationCommit': head,
          'sourceGraph': {'actualSourceNodes': len(nodes), 'actualProjectNodes': len(project), 'externalFoundationNodes': len(external),
                          'builtinNamesOutsideSourceGraph': len(builtins), 'completeReachabilityAndAcyclicity': True,
                          'immutableGitAndCurrentProjectHashesChecked': len(project), 'rootConfigurationsChecked': len(configurations),
                          'previousLeanHeaderParserProjectNodes': len(old_project), 'additionalProjectHeadersLexicallyInspected': len(project - set(old_project)),
                          'leanHeaderParserLimitation': 'No new Lean.Elab.parseImports execution for all1913. Existing1751 official-parser comparison plus explicit one-import Aligned change and independent bounded lexical inspection of all1913 actual project headers.',
                          'currentProofToIntegrationSourceConfigPaperDiff': [], 'headerFirstBodyTokens': dict(header_first_body)},
          'receipts': {'stableProjectSuccessesWithExactDirectInputs': len(receipts), 'freshOwnedStrictCurrentRun': len(owned_rows),
                       'freshValidationInterval': [hosted['started_unix'], hosted['finished_unix']], 'owned': owned_rows},
          'sourceReplay': {'policySha256': sha(policy_raw), 'changedProjectSeedSources': len(changed), 'affectedCount': len(expected_affected),
                           'reconstructedAllRecursiveCertificates': True, 'affectedReceiptRunDistribution': dict(replay_runs),
                           'meaning': 'All25 source-affected receipts bind fresh-compiler source certificates to this actual graph. Only the13 owned receipts are claimed fresh in this current run; inherited receipts retain their producer identities.'},
          'auditInventorySha256': sha(inventory_raw), 'auditObservedSummary': C['audit'],
          'externalFoundationLimit': provenance['trust_scope'],
          'reviewScopeLimit': 'No new proof kernel, compiler, helper, assembler, staging or integration execution. Parent independently checks all78 owned ZIP artifacts and the actual audit inventory. This review binds their receipt/source graph and preserves the pending candidate.',
          'readFilesStable': len(fingerprints)}
out = B / 'hosted-candidate-47659476237-graph-receipt-independent-review.json'
assert not out.exists()
out.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'report': str(out), 'reportSha256': sha(out.read_bytes()), 'sourceNodes': len(nodes), 'projectNodes': len(project), 'freshOwned': len(owned_rows), 'affected': len(expected_affected), 'replayRunDistribution': dict(replay_runs), 'status': result['status']}, indent=2))
