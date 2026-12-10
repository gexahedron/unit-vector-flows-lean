#!/usr/bin/env python3
"""Independent PR262 compact-evidence checker. Never runs Lean/Lake or network.

Original-run imported binary rehashing is authenticated through the exact reviewed
helper's runtime_consistency record. This local review rehashes owned native
facets, reconciles every imported fingerprint, and independently parses all audit
rows. It does not claim locally rehashed external native binaries or mathematical
acceptance. All writes stay beneath this script's review directory.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import zipfile

OUT = Path(__file__).resolve().parent
REPO = Path('/Users/n.ulyanov/devel/backlog/graph-book/stuff/more_stuff/snarks/jain1')
PREFIX = 'JainFirst.Unconditional.ContinuationIdentityFace.'
ACTION = 'continuation-homotopies--identity-face-count'
SPEC = 'ci/lean/contributions/identity-face-count-20261210-969b.json'
CONTROL = 'ci/cache-transport/identity-face-969b.json'
EP = 'identity-face-969b/proof-evidence/'
REMOTE = '/home/runner/work/unit-vector-flows-lean/unit-vector-flows-lean'
SOURCE_PATH = REMOTE + '/source'
EVIDENCE_PATH = REMOTE + '/identity-face-969b/proof-evidence'
COMPILER = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
ABI = '46bc52e7df9951794fac271d46a5013a'
FACETS = ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
KINDS = {'axiom', 'definition', 'theorem', 'opaque', 'quotient', 'inductive', 'constructor', 'recursor'}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def unique_object(pairs):
    obj = {}
    for k, v in pairs:
        require(k not in obj, 'Duplicate JSON key: ' + k)
        obj[k] = v
    return obj


def reject_constant(value):
    raise ValueError('Nonfinite JSON constant: ' + value)


def js(b):
    return json.loads(b, object_pairs_hook=unique_object, parse_constant=reject_constant)


def natural(v):
    return type(v) is int and v >= 0


def digest_string(v):
    return isinstance(v, str) and re.fullmatch(r'[0-9a-f]{64}', v) is not None


def safe_relative(name):
    p = PurePosixPath(name)
    return (not p.is_absolute() and '..' not in p.parts and '\\' not in name
            and p.as_posix() == name)


def git_content(commit, path):
    return subprocess.check_output(['git', '--no-optional-locks', '-c', 'core.fsmonitor=false',
                                    'show', commit + ':' + path], cwd=REPO)


def git_blob(b):
    return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()


def zip_packet(path, digest):
    b = path.read_bytes()
    require(sha(b) == digest, 'Provider ZIP SHA256 differs: ' + str(path))
    z = zipfile.ZipFile(io.BytesIO(b))
    infos = z.infolist()
    require(len(infos) == len({i.filename for i in infos}), 'Duplicate ZIP member')
    require(len(infos) <= 1024 and sum(i.file_size for i in infos) <= 192 * 1024**2,
            'Compact archive exceeds bounded review size')
    for i in infos:
        require(safe_relative(i.filename) and not i.flag_bits & 1 and not i.is_dir(),
                'Unsafe, directory, or encrypted ZIP member')
        require(stat.S_IFMT(i.external_attr >> 16) in (0, stat.S_IFREG), 'Nonregular ZIP member')
    require(z.testzip() is None, 'ZIP CRC failure')
    inventory = {i.filename: {'bytes': i.file_size, 'sha256': sha(z.read(i.filename))} for i in infos}
    return z, {'bytes': len(b), 'sha256': sha(b), 'members': len(infos),
               'uncompressed_bytes': sum(i.file_size for i in infos), 'inventory': inventory}


def strip_comments_and_strings(text):
    out, depth, i = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                depth += 1; i += 2
            elif text.startswith('-/', i):
                depth -= 1; i += 2
            else:
                out.append('\n' if text[i] == '\n' else ' '); i += 1
        elif text.startswith('/-', i):
            depth = 1; i += 2
        elif text.startswith('--', i):
            j = text.find('\n', i)
            if j < 0:
                break
            i = j
        elif text[i] == '"':
            out.append(' '); i += 1
            while i < len(text):
                if text[i] == '\\':
                    i += 2
                elif text[i] == '"':
                    i += 1; break
                else:
                    out.append('\n' if text[i] == '\n' else ' '); i += 1
        else:
            out.append(text[i]); i += 1
    require(depth == 0, 'Unclosed Lean block comment')
    return ''.join(out)


def imports(text):
    return sorted(set(n for match in re.finditer(
        r'^\s*(?:public\s+)?import\s+(?:all\s+)?([^\n]+)',
        strip_comments_and_strings(text), re.M) for n in match[1].split()))


def source_inventory(source, owners, audit_source):
    public, private = {}, []
    for owner in owners:
        text = strip_comments_and_strings(source[owner].decode())
        require(not re.search(r'\b(?:sorry|admit|axiom|unsafe|partial)\b', text),
                'Prohibited implementation token: ' + owner)
        namespaces = re.findall(r'^namespace (\S+)', text, re.M)
        require(len(namespaces) == 1, 'Expected one source namespace: ' + owner)
        for line in text.splitlines():
            m = re.match(r'^\s*(?:@\[[^]]+\]\s*)*(?:(private|public)\s+)?'
                         r'(?:noncomputable\s+)?(theorem|lemma|def|abbrev|structure|inductive|opaque)\s+(\S+)', line)
            if not m:
                continue
            visibility, kind, name = m.groups()
            name = namespaces[0] + '.' + name
            kind = ('theorem' if kind == 'lemma' else 'definition' if kind in ('def', 'abbrev') else kind)
            if visibility == 'private':
                private.append((name, owner))
            else:
                require(name not in public, 'Duplicate source public head')
                public[name] = (owner, kind)
    required = re.findall(r'\(`([^,]+), `([^,]+), "([^"]+)"\)',
                          audit_source.split('let required :', 1)[1].split('unless owners.size', 1)[0])
    require(len(required) == len({n for n, _, _ in required}) == 70, 'Expected70distinctAuditheads')
    require(public == {n: (m, k) for n, m, k in required}, 'Source public heads differ from Audit')
    require(Counter(k for _, k in public.values()) == {'theorem': 64, 'definition': 6},
            'Public declaration-kind inventory differs')
    contracts = re.findall(r'`([A-Za-z0-9_.]+)',
                           audit_source.split('let contractDefinitions', 1)[1].split('let kindOf', 1)[0])
    require(len(contracts) == len(set(contracts)) == 6 and
            set(contracts) == {n for n, (_, k) in public.items() if k == 'definition'},
            'Expanded definition inventory differs')
    actual_owners = re.findall(r'`([A-Za-z0-9_.]+)',
                               audit_source.split('let owners :', 1)[1].split('let required :', 1)[0])
    require(len(actual_owners) == len(set(actual_owners)) == 12 and set(actual_owners) == set(owners),
            'Actual-origin owner array differs')
    return public, set(contracts), private


def indexed(rows, key, label):
    result = {}
    for row in rows:
        require(isinstance(row, dict) and isinstance(row.get(key), str), 'Malformed ' + label)
        require(row[key] not in result, 'Duplicate ' + label + ': ' + row[key])
        result[row[key]] = row
    return result


def complete_text(row, key):
    v = row.get(key)
    require(isinstance(v, str) and v.strip() and '⋯' not in v and 'sorryAx' not in v,
            'Incomplete or invalid printed ' + key)


def audit_rows(log, required, contracts, owners, private_source):
    rows = {k: [] for k in ('PUBLIC', 'CONTRACT', 'AXIOMS', 'ORIGIN', 'TOTAL')}
    pattern = re.compile(r'\bIDENTITY_FACE_(PUBLIC|CONTRACT|AXIOMS|ORIGIN|TOTAL)\s+(\{.*\})\s*$')
    for number, line in enumerate(log.decode().splitlines(), 1):
        require(not re.search(r'(^error:|:\d+:\d+: error:)', line), 'Error in Audit log')
        if 'IDENTITY_FACE_' not in line:
            continue
        m = pattern.search(line)
        require(m is not None, 'Malformed audit row on line ' + str(number))
        row = js(m[2]); require(isinstance(row, dict), 'Nonobject audit row')
        rows[m[1]].append(row)
    require(len(rows['TOTAL']) == 1, 'Missing or duplicate completed audit TOTAL')
    public = indexed(rows['PUBLIC'], 'name', 'PUBLIC')
    bodies = indexed(rows['CONTRACT'], 'name', 'CONTRACT')
    actual = indexed(rows['AXIOMS'], 'name', 'AXIOMS')
    origins = indexed(rows['ORIGIN'], 'module', 'ORIGIN')
    require(set(public) == set(required) and set(bodies) == contracts and set(origins) == set(owners)
            and set(required) <= set(actual), 'Audit public/body/origin coverage differs')
    for name, row in actual.items():
        require(row['module'] in owners and row['kind'] in KINDS, 'Wrong actual origin or kind')
        require(all(type(row[k]) is bool for k in ['private', 'exported', 'required_public']),
                'Untyped audit boolean')
        require(row['required_public'] == (name in required), 'Incorrect required-public flag')
        require(natural(row['type_fingerprint']), 'Invalid type fingerprint')
        require(isinstance(row['axioms'], list) and all(isinstance(v, str) for v in row['axioms'])
                and len(row['axioms']) == len(set(row['axioms'])) and set(row['axioms']) <= ALLOWED,
                'Unexpected recursive axiom')
    for name, (owner, kind) in required.items():
        row, origin = public[name], actual[name]
        require(row['module'] == origin['module'] == owner and row['kind'] == origin['kind'] == kind,
                'Required public owner/kind mismatch')
        require(origin['exported'] and not origin['private'], 'Required head not exported')
        require(natural(row['type_fingerprint']) and row['type_fingerprint'] == origin['type_fingerprint'],
                'Public/actual type fingerprint mismatch')
        require(isinstance(row['level_parameters'], list) and
                all(isinstance(v, str) for v in row['level_parameters']), 'Invalid level parameters')
        complete_text(row, 'type')
    for name, row in bodies.items():
        require(row['module'] == required[name][0] and natural(row['body_fingerprint']),
                'Expanded definition owner/body fingerprint mismatch')
        complete_text(row, 'body')
    for name, owner in private_source:
        require(any(n.endswith('.' + name) and r['module'] == owner and r['private']
                    for n, r in actual.items()), 'Named private source lemma absent: ' + name)

    def summary(row, declarations, heads):
        kinds = Counter(k for _, k in heads.values())
        expected = {'declarations': len(declarations), 'private': sum(r['private'] for r in declarations),
                    'exported': sum(r['exported'] for r in declarations), 'required_public': len(heads),
                    'required_theorems': kinds['theorem'], 'required_definitions': kinds['definition'],
                    'required_inductives': kinds['inductive']}
        require(all(natural(row.get(k)) and row[k] == v for k, v in expected.items()),
                'Audit summary counts differ')
        ax = set().union(*(set(r['axioms']) for r in declarations))
        require(isinstance(row['distinct_axioms'], list) and len(row['distinct_axioms']) == len(ax)
                and set(row['distinct_axioms']) == ax, 'Axiom summary differs')
    for owner, row in origins.items():
        declarations = [r for r in actual.values() if r['module'] == owner]
        require(declarations, 'Empty origin inventory')
        summary(row, declarations, {n: v for n, v in required.items() if v[0] == owner})
    total = rows['TOTAL'][0]
    summary(total, list(actual.values()), required)
    require(type(total['modules']) is int and total['modules'] == 12 and
            isinstance(total['allowed_axioms'], list) and len(total['allowed_axioms']) == 3
            and set(total['allowed_axioms']) == ALLOWED, 'Wrong TOTAL owner/axiom allowlist')
    return {'row_counts': {k: len(v) for k, v in rows.items()}, 'total': total,
            'per_origin': origins, 'public_rows': public, 'expanded_definitions': bodies,
            'private_source_lemmas_verified': len(private_source)}


def verify(args):
    require(all(re.fullmatch(r'[0-9a-f]{40}', x) for x in [args.source_commit, args.helper_commit]),
            'Use full source/helper commit SHAs')
    z, zi = zip_packet(args.evidence, args.evidence_sha256)
    zs, si = zip_packet(args.status, args.status_sha256)
    cbytes = z.read('helper/' + CONTROL)
    require(cbytes == git_content(args.helper_commit, CONTROL), 'Helper control source differs')
    c = js(cbytes)
    require(c['source_commit'] == args.source_commit and c['compiler_sha256'] == COMPILER and
            c['abi_key'] == ABI, 'Wrong source/compiler/ABI')
    specbytes = git_content(args.source_commit, SPEC); spec = js(specbytes)
    require(spec == c['proof']['expected'] and git_blob(specbytes) == c['proof']['contribution_git_blob_sha']
            and c['proof']['contribution'] == SPEC, 'Wrong contribution binding')
    owners = spec['roots']; roots = owners + spec['audits']; rootset = set(roots)
    require(spec['action'] == ACTION and len(owners) == len(set(owners)) == 12 and len(rootset) == 13
            and spec['audits'] == [PREFIX + 'Audit'], 'Wrong 12+1 contribution scope')
    source = {}
    for module, record in c['modules'].items():
        source[module] = git_content(args.source_commit, module.replace('.', '/') + '.lean')
        require(sha(source[module]) == record['sha256'] and git_blob(source[module]) == record['git_blob']
                and imports(source[module].decode()) == record['imports'], 'Source/import binding: ' + module)
    for p, h in c['configuration_sha256'].items():
        require(sha(git_content(args.source_commit, p)) == h, 'Pinned configuration/controller changed')
    required, contracts, private_source = source_inventory(source, owners, source[PREFIX + 'Audit'].decode())
    # This exact donor marker and compact diagnostics were independently
    # reconciled from the preceding failed run. No multi-GB cache read is needed
    # to bind the new job to the same immutable progress inventory.
    marker_bytes = z.read('identity-face-969b/donor-checkpoint.json')
    marker = js(marker_bytes)
    donor = js(z.read('identity-face-969b/donor.json'))
    ready = js(z.read('identity-face-969b/restore-ready.json'))
    require(sha(marker_bytes) == donor['marker_sha256'] ==
            'c560f25bf2880fc5805386696047f11a4f0fc7fd8471cb875c4538d4f5e6379c',
            'Restored donor marker inventory changed')
    require(marker['source_commit'] == c['donor']['source'] and
            marker['acceptance'] == 'cache-and-progress-only' and
            donor['run']['id'] == ready['donor_run'] == c['donor']['run'] and
            donor['artifact']['id'] == ready['donor_artifact'] == c['donor']['artifact'] and
            donor['checkpoint_sha256'] == c['donor']['checkpoint_sha256'] and
            donor['artifact']['digest'] == 'sha256:' + c['donor']['zip_sha256'],
            'Donor/current restore provenance differs')
    for member, digest in [('donor-progress-evidence.zip', c['donor']['diagnostic_zip_sha256']),
                           ('donor-progress-status.zip', c['donor']['status_zip_sha256'])]:
        require(sha(z.read('identity-face-969b/' + member)) == digest,
                'Embedded original donor diagnostic/status changed')
    gb = z.read(EP + 'guard.json'); g = js(gb)
    require(zs.read('guard.json') == gb, 'Evidence/final-status guard bytes differ')
    require(g['source_commit'] == args.source_commit and g['source_sha256'] == {m: r['sha256'] for m, r in c['modules'].items()}
            and g['source_git_blobs'] == {m: r['git_blob'] for m, r in c['modules'].items()}, 'Guard source binding differs')
    require(g['identity']['compiler_sha256'] == COMPILER and g['status'] == 'guarded-checks-complete'
            and type(g['exit_code']) is int and g['exit_code'] == 0 and g['inputs_stable'] is True,
            'No complete successful guarded result')
    require(marker['identity'] == ready['identity'] == g['identity'] and
            ready['source_commit'] == args.source_commit and ready['abi_key'] == ABI,
            'Original/current restore compiler or source identity differs')
    manifest = js(git_content(args.source_commit, 'lake-manifest.json'))
    require(ready['package_heads'] == {p['name']: p['rev'] for p in manifest['packages']},
            'Locked package source heads differ')
    require(g['acceptance'] == 'fresh-compiler-and-runtime-consistency-results; independent-exhaustive-axiom-and-original-contract-review-required',
            'Wrong independent-acceptance boundary')
    require(g['requested_roots'] == owners and g['requested_audits'] == spec['audits'], 'Guard requested roots differ')
    require(len(g['owned_results']) == 12 and {r['module'] for r in g['owned_results']} == set(owners)
            and all(r['status'] == 'passed' and r['fresh'] is False and r['exit_code'] == 0 for r in g['owned_results']),
            'Incomplete incremental owned gate')
    require(g['passed_incremental_owned_roots'] == sorted(owners) and g['complete_non_owned_boundary'] is True,
            'Incomplete final external boundary')
    probes = indexed(g['probes'], 'name', 'probe')
    expected_probes = {}
    for stage in c['warmup_stages']:
        mods = stage['modules']
        expected_probes['stage-' + stage['name']] = sorted({d for m in mods for d in c['modules'][m]['imports'] if d not in mods} - {'Lean'})
    for row in g['owned_results']:
        expected_probes[row['name']] = sorted(set(c['modules'][row['module']]['imports']) - {'Lean'})
    expected_probes['complete-owned-import-boundary'] = sorted({d for m in roots for d in c['modules'][m]['imports'] if d not in rootset and d != 'Lean'})
    require(set(probes) == set(expected_probes), 'Probe inventory differs')
    for label, modules in expected_probes.items():
        row = probes[label]
        require(row['modules'] == modules and row['exit_code'] == 0 and
                row['command'] == ['lake', '--no-ansi', '--wfail', '--no-build', 'build'] + ['+' + m + ':olean' for m in modules],
                'Boundary probe differed/failed: ' + label)
        require(sha(z.read(EP + 'probes/' + label + '.log')) == row['log_sha256'], 'Probe log hash differs')
    require(len(g['warmups']) == len(c['warmup_stages']) == 2 and
            all(r['status'] == 'passed' and r['exit_code'] == 0 for r in g['warmups']), 'Warmup stage failed')
    for stage, row in zip(c['warmup_stages'], g['warmups']):
        require(row['name'] == 'stage-' + stage['name'] and row['roots'] == sorted(stage['modules'])
                and row['fresh'] is False, 'Warmup stage scope changed')
    all_builds = g['warmups'] + g['owned_results'] + [g['full_fresh']]
    for row in all_builds:
        name = row['name']; pb = z.read(EP + 'plans/' + name + '.json'); p = js(pb)
        require(sha(pb) == row['plan_sha256'] and sha(z.read(EP + 'logs/' + name + '-build.log')) == row['log_sha256'],
                'Guard-selected plan/build log hash differs')
        require(p['source_commit'] == args.source_commit and p['roots'] == row['roots'] and p['whole_project'] is False
                and p['source_sha256'] == {m: c['modules'][m]['sha256'] for m in row['roots']}, 'Build plan scope/source differs')
        rid = PurePosixPath(row['common_latest']['run']).name
        require(re.fullmatch(r'[0-9]+', rid), 'Invalid common run ID')
        rp = EP + 'state/runs/' + rid + '/'
        summary = js(z.read(rp + 'summary.json'))
        require(js(z.read(rp + 'plan.json')) == p and summary['plan'] == p and summary['identity'] == g['identity']
                and summary['exit_code'] == row['exit_code'] == 0, 'Common summary/source differs')
        expected_status = 'strict-roots-passed-review-required' if row['fresh'] else 'incremental-build-passed'
        require(summary['status'] == row['common_latest']['status'] == expected_status, 'Wrong common build outcome')
        require(p['audits'] == (spec['audits'] if row['fresh'] else []), 'Audit plan differs')
    fresh = g['full_fresh']; run = fresh['common_latest']['run']
    require(fresh['fresh'] is True and fresh['roots'] == sorted(rootset)
            and run.startswith(EVIDENCE_PATH + '/state/runs/'), 'Wrong full fresh contribution')
    rid = PurePosixPath(run).name; rp = EP + 'state/runs/' + rid + '/'
    rb = z.read(rp + 'strict-results.json'); ib = z.read(rp + 'strict-inherited.json')
    results, inherited = js(rb), js(ib)
    runtime = g['runtime_consistency']
    require(runtime == {'fresh_roots': 13, 'imports_and_outputs_rehashed': True,
                        'strict_results_sha256': sha(rb), 'strict_inherited_sha256': sha(ib),
                        'independent_acceptance': False}, 'Original-runtime consistency receipt differs')
    require(results['acceptance'] == 'compiler-results-only-independent-audit-review-required' and
            results['audits'] == spec['audits'], 'Wrong strict acceptance/audit boundary')
    require(inherited['inputs_stable'] is True and set(inherited['owned_roots']) == rootset
            and len(inherited['owned_roots']) == 13, 'Fresh namespace was unstable or incomplete')
    records = indexed(results['records'], 'module', 'fresh-root receipt')
    require(set(records) == rootset and len(results['records']) == 13, 'Fresh exact13root inventory differs')
    borrowed = inherited['borrowed']; owned_stems = {m.replace('.', '/') for m in rootset}
    strict_prefix = run + '/strict/'
    for p, row in borrowed.items():
        require(p.startswith(strict_prefix) and safe_relative(p[len(strict_prefix):]), 'Borrowed path outside fresh namespace')
        relative = p[len(strict_prefix):]
        require(not any(relative.startswith(stem + '.') for stem in owned_stems), 'Cached owned output leaked into fresh namespace')
        require(row['source'] == SOURCE_PATH + '/.lake/build/lib/lean/' + relative and digest_string(row['sha256']),
                'Malformed borrowed dependency source/fingerprint')
    output_hashes = {run + '/' + p: h for row in records.values() for p, h in row['outputs_sha256'].items()}
    imports_seen, occurrences = {}, Counter(); output_count = 0; seen_owned = set()
    for row in results['records']:
        module = row['module']; stem = module.replace('.', '/')
        require(row['status'] == 'passed' and type(row['exit_code']) is int and row['exit_code'] == 0
                and row['inputs_stable'] is True and row['source_sha256'] == c['modules'][module]['sha256']
                and row['compiler_sha256'] == COMPILER, 'Fresh row did not pass exact stable source/compiler')
        command = row['compiler_command']
        expected_args = ['-DwarningAsError=true', '-j1', '-M6000', '-o', run + '/strict/' + stem + '.olean',
                         '-i', run + '/strict/' + stem + '.ilean', SOURCE_PATH + '/' + stem + '.lean']
        require(command == ['/home/runner/work/_temp/identity-face-969b-toolchain/lean-4.36.0-linux/bin/lean'] + expected_args
                and row['command'] == [EVIDENCE_PATH + '/state/toolchains/' + ABI + '/bin/lean'] + expected_args,
                'Strict compiler/gate path or warning/thread/memory/source flags differ')
        log = z.read(rp + 'logs/' + module + '.log')
        require(sha(log) == row['log_sha256'], 'Strict root log hash differs')
        require(not re.search(rb'(?m)^(?:error:|warning:)|:\d+:\d+: (?:error|warning):', log), 'Strict root emitted error/warning')
        expected_outputs = {'strict/' + stem + facet for facet in FACETS}
        require(set(row['outputs_sha256']) == expected_outputs, 'Expected all six owned native output facets')
        for p, h in row['outputs_sha256'].items():
            require(safe_relative(p) and digest_string(h) and sha(z.read(rp + p)) == h, 'Strict native output hash differs')
            output_count += 1
        require(isinstance(row['imports_sha256'], dict) and row['imports_sha256'], 'Missing imported fingerprints')
        for path, digest in row['imports_sha256'].items():
            require(digest_string(digest), 'Invalid import fingerprint')
            require(path not in imports_seen or imports_seen[path] == digest, 'Import changed between fresh roots')
            imports_seen[path] = digest
            if path in borrowed:
                require(borrowed[path]['sha256'] == digest, 'Borrowed imported fingerprint differs')
                occurrences['borrowed_project'] += 1
            elif path.startswith(strict_prefix):
                require(path in output_hashes and output_hashes[path] == digest, 'Fresh owned import has no matching output receipt')
                imported_owner = next((m for m in rootset if path.startswith(strict_prefix + m.replace('.', '/') + '.')), None)
                require(imported_owner in seen_owned, 'Owned import not compiled earlier in fresh namespace')
                occurrences['earlier_fresh_owned'] += 1
            elif path.startswith(SOURCE_PATH + '/.lake/packages/'):
                relative = path[len(SOURCE_PATH + '/.lake/packages/'):]
                require(safe_relative(relative) and '/.lake/build/lib/lean/' in relative, 'Unexpected package import artifact path')
                occurrences['locked_package_original_runtime_rehashed'] += 1
            elif path.startswith('/home/runner/work/_temp/identity-face-969b-toolchain/lean-4.36.0-linux/lib/lean/'):
                require(safe_relative(path.split('/lib/lean/', 1)[1]), 'Unexpected pinned SDK import path')
                occurrences['pinned_sdk_original_runtime_rehashed'] += 1
            else:
                raise ValueError('Unclassified imported artifact path: ' + path)
        seen_owned.add(module)
    require(output_count == 78, 'Incomplete78ownednativefacets')
    native_members = {n for n in z.namelist() if '/strict/' in n}
    require(native_members == {rp + 'strict/' + m.replace('.', '/') + f for m in rootset for f in FACETS},
            'Unexpected or missing strict native artifact inventory')
    audit = audit_rows(z.read(rp + 'logs/' + PREFIX + 'Audit.log'), required, contracts, owners, private_source)
    pack = js(zs.read('checkpoint-pack.json'))
    require(pack['source_commit'] == args.source_commit, 'Checkpoint pack source differs')
    if pack['status'] == 'packed':
        require(pack['exit_code'] == 0 and natural(pack['archive_bytes']) and digest_string(pack['archive_sha256']),
                'Malformed packed checkpoint receipt')
    preservation = OUT / ('successful-run-' + str(args.run_id))
    preservation.mkdir(exist_ok=True)
    for name, data in [('guard.json', gb), ('strict-results.json', rb), ('strict-inherited.json', ib),
                       ('source-control.json', cbytes), ('checkpoint-pack.json', zs.read('checkpoint-pack.json'))]:
        (preservation / name).write_bytes(data)
    (preservation / 'all-imported-fingerprints.json').write_text(json.dumps(imports_seen, indent=2, sort_keys=True) + '\n')
    report = {'review': 'independent #262 compact artifact, strict receipts, runtime fingerprint and actual-origin audit reconciliation',
              'provider_run_id_supplied_by_parent': args.run_id, 'source_commit': args.source_commit, 'helper_commit': args.helper_commit,
              'provider_metadata_authentication': 'Parent verifies GitHub run/attempt/repository/workflow/artifact metadata; this check verifies supplied provider ZIP SHA256s.',
              'evidence_packet': zi, 'status_packet': si, 'guard_sha256': sha(gb),
              'strict_results_sha256': sha(rb), 'strict_inherited_sha256': sha(ib),
              'fresh_roots': 13, 'fresh_logs_rehashed': 13, 'owned_native_facets_rehashed': output_count,
              'borrowed_dependency_entries': len(borrowed), 'distinct_imported_fingerprints': len(imports_seen),
              'import_fingerprint_occurrences': dict(occurrences), 'source_binding_modules': len(c['modules']),
              'restored_donor_marker_sha256': sha(marker_bytes),
              'restored_donor_inventory_entries': len(marker['files_sha256']),
              'original_runtime_consistency': runtime, 'audit': audit, 'checkpoint_pack': pack,
              'external_native_bytes_locally_downloaded_or_rehashed': False,
              'external_import_evidence_basis': 'Exact authenticated reviewed helper rehashed real imported bytes on original runner; local review reconciles every receipt fingerprint and preserved source/output provenance.',
              'mathematical_acceptance': 'separate independent original-contract decision required; this checker never changes action status',
              'preserved_receipts_directory': str(preservation)}
    return report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ['evidence', 'status']:
        p.add_argument('--' + name, type=Path, required=True)
        p.add_argument('--' + name + '-sha256', required=True)
    p.add_argument('--source-commit', required=True); p.add_argument('--helper-commit', required=True)
    p.add_argument('--run-id', type=int, required=True); p.add_argument('--output', type=Path, required=True)
    args = p.parse_args()
    require(args.output.resolve().is_relative_to(OUT), 'Write review output only inside own review directory')
    try:
        report = verify(args); status = 0
    except Exception as error:
        report = {'review': 'rejected', 'error': str(error), 'mathematical_acceptance': False}; status = 1
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    print(json.dumps({k: report[k] for k in ['review', 'error', 'fresh_roots', 'owned_native_facets_rehashed'] if k in report}))
    return status


if __name__ == '__main__':
    raise SystemExit(main())
