#!/usr/bin/env python3
"""Independently accept an actual complete hosted profile-mass artifact.

This program never runs Lean, modifies a Git checkout, or consults a live build
cache. It reads immutable Git blobs, authentic provider metadata supplied by the
caller, and the original downloaded ZIP. It writes PASS only after every gate.
Owned output bytes are rehashed. Imported project outputs are checked through
recursive source-bound receipt consistency; external outputs remain the pinned
public-cache foundation recorded by the reviewed producer.
"""
from __future__ import annotations

import argparse
import ast
import datetime as dt
import hashlib
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import zipfile

SCHEMA = 'jain-first.profile-mass-hosted-independent-acceptance.v1'
REPOSITORY = 'gexahedron/unit-vector-flows-lean'
REPOSITORY_ID = 1477884363
HEAD_BRANCH = 'codex/profile-mass-verification-20261206-606cb5'
BASE_BRANCH = 'codex/base-conservation-verification-20261206-33b22'
WORKFLOW = '.github/workflows/cylindrical-profile-mass-validation.yml'
HELPERS = '.github/scripts/cylindrical-profile-mass/'
LOGICAL_BASE = '/workspace/scratch/33b22a72589c'
LOGICAL_REPO = LOGICAL_BASE + '/unit-vector-flows-lean'
LOGICAL_BUILD = LOGICAL_BASE + '/build'
LEAN = '/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux/bin/lean'
COMPILER = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
ARCHIVE = '2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb'
BASELINE = '1cabafaff1e8a0c9833e419511dd08a774218a27'
REPLAY_SCHEMA = 'recursive-source-dag-sha256-v1'
PARTS = ('.olean', '.olean.private', '.olean.server', '.ir', '.ilean', '.ir.sig')
CONFIGS = ('lean-toolchain', 'lake-manifest.json', 'lakefile.toml')
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
PREFIX = 'JainFirst.Pairwise.'
TARGETS = {PREFIX + 'NativeCylindricalProfileMass' + suffix for suffix in
           ('', 'Weights', 'Audit', 'Unconditional', 'Selected', 'SelectedAudit')}
MODULE = re.compile(r'[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*\Z')
HEX40 = re.compile(r'[0-9a-f]{40}\Z')
HEX64 = re.compile(r'[0-9a-f]{64}\Z')


class Rejected(Exception):
    pass


def require(condition, message):
    if not condition:
        raise Rejected(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_digest(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(chunk)
    return h.hexdigest()


def unique_object(items):
    result = {}
    for key, value in items:
        require(key not in result, 'Duplicate JSON key: ' + key)
        result[key] = value
    return result


def json_bytes(data):
    return json.loads(data, object_pairs_hook=unique_object,
                      parse_constant=lambda value: (_ for _ in ()).throw(Rejected('Invalid JSON number: ' + value)))


def read_json(path):
    return json_bytes(Path(path).read_bytes())


def finite_number(value):
    return type(value) in (int, float) and math.isfinite(value)


def timestamp(value):
    return dt.datetime.fromisoformat(value.replace('Z', '+00:00')).timestamp()


def safe_relative(name):
    require(isinstance(name, str) and name and '\\' not in name and '\x00' not in name,
            'Unsafe archive/manifest path')
    path = PurePosixPath(name)
    require(not path.is_absolute() and all(p not in ('', '.', '..') for p in name.split('/')),
            'Unsafe archive/manifest path: ' + name)
    require(str(path) == name and ':' not in path.parts[0], 'Noncanonical archive path: ' + name)
    return path


def output_parts(node):
    require(node['output'].endswith('.olean'), 'Unexpected module output suffix')
    stem = node['output'][:-6]
    return {suffix: stem + suffix for suffix in PARTS}


def is_project(module):
    return module == 'JainFirst' or module.startswith('JainFirst.')


class GitBlobs:
    """Immutable Git reads only; no fetch, checkout, worktree or cache writes."""
    def __init__(self, path):
        self.path = Path(path).resolve()
        self.process = None
        self.blobs = {}

    def git(self, *args):
        result = subprocess.run(['git', '-C', str(self.path), *args], stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, check=False)
        require(result.returncode == 0, 'Immutable Git read failed: ' + ' '.join(args) + ': ' +
                result.stderr.decode(errors='replace').strip())
        return result.stdout

    def tree(self, commit):
        require(bool(HEX40.fullmatch(commit)), 'Nonimmutable Git source identifier')
        result = {}
        for row in self.git('ls-tree', '-rz', '--full-tree', commit).split(b'\0'):
            if not row:
                continue
            header, name = row.split(b'\t', 1)
            mode, kind, blob = header.split()
            if kind == b'blob':
                result[name.decode()] = blob.decode()
        return result

    def blob(self, oid):
        if oid not in self.blobs:
            if self.process is None:
                self.process = subprocess.Popen(['git', '-C', str(self.path), 'cat-file', '--batch'],
                                                stdin=subprocess.PIPE, stdout=subprocess.PIPE)
            self.process.stdin.write((oid + '\n').encode())
            self.process.stdin.flush()
            header = self.process.stdout.readline().split()
            require(len(header) == 3 and header[1] == b'blob', 'Missing immutable Git blob: ' + oid)
            value = self.process.stdout.read(int(header[2]))
            require(len(value) == int(header[2]) and self.process.stdout.read(1) == b'\n',
                    'Truncated immutable Git blob')
            self.blobs[oid] = value
        return self.blobs[oid]

    def close(self):
        if self.process is not None:
            self.process.stdin.close()
            self.process.stdout.close()
            require(self.process.wait() == 0, 'Git blob reader failed')
            self.process = None


def header_imports(text):
    """Independent Lean header scanner, including nested block comments."""
    pos = 0
    result = []
    while pos < len(text):
        while pos < len(text):
            if text[pos].isspace():
                pos += 1
            elif text.startswith('--', pos):
                end = text.find('\n', pos)
                pos = len(text) if end < 0 else end + 1
            elif text.startswith('/-', pos):
                depth = 1
                pos += 2
                while depth and pos < len(text):
                    if text.startswith('/-', pos):
                        depth += 1
                        pos += 2
                    elif text.startswith('-/', pos):
                        depth -= 1
                        pos += 2
                    else:
                        pos += 1
                require(depth == 0, 'Unterminated Lean header comment')
            else:
                break
        if pos >= len(text):
            break
        end = text.find('\n', pos)
        end = len(text) if end < 0 else end
        line = text[pos:end].strip()
        pos = end + 1
        if line in ('module', 'prelude'):
            continue
        match = re.fullmatch(r'(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+)', line)
        if not match:
            break
        names = match.group(1).split('--', 1)[0].split()
        require(all(MODULE.fullmatch(name) for name in names), 'Unsupported Lean import syntax')
        result.extend(names)
    return result


def topological_order(nodes, targets):
    state = {}
    result = []
    for start in targets:
        if start not in nodes or state.get(start) == 2:
            continue
        stack = [(start, iter(nodes[start]['imports']))]
        state[start] = 1
        while stack:
            name, deps = stack[-1]
            dependency = next(deps, None)
            if dependency is None:
                state[name] = 2
                result.append(name)
                stack.pop()
            elif dependency not in nodes:
                require(dependency.split('.')[0] in {'Init', 'Lean', 'Std', 'Lake'},
                        'Unresolved nonbuiltin import: ' + dependency)
            elif state.get(dependency) == 1:
                raise Rejected('Source import cycle at ' + dependency)
            elif state.get(dependency) != 2:
                state[dependency] = 1
                stack.append((dependency, iter(nodes[dependency]['imports'])))
    require(set(result) == set(nodes), 'Closure contains unreachable nodes or omits an owned root')
    return result


def public_inventory(selected):
    if not selected:
        core = PREFIX + 'NativeCylindricalProfileMass'
        weights = PREFIX + 'NativeCylindricalProfileMassWeights'
        result = {core + '.retainedData_' + side + '_' + suffix: (core, 'theorem')
                  for side in ('outgoing', 'incoming') for suffix in ('retainedChain', 'profileBubbleMass')}
        result.update({PREFIX + 'NativeCylindricalBroken.retained_crossIncoming_original_' + suffix +
                       '_of_energyIndex': (weights, 'theorem') for suffix in ('exponents', 'weights')})
        return result
    core = PREFIX + 'NativeCylindricalProfileMassUnconditional'
    selected_owner = PREFIX + 'NativeCylindricalProfileMassSelected'
    result = {core + '.retainedData_' + side + '_' + suffix: (core, 'theorem')
              for side in ('outgoing', 'incoming')
              for suffix in ('retainedChain', 'profileBubbleMass', 'retainedChain_indexNonpos')}
    for name in ('SelectedStageCrossIncomingNoConcentration', 'SelectedStageProfileConcentrationEmpty',
                 'selectedStageCrossIncomingNoConcentration', 'selectedStageProfileConcentrationEmpty',
                 'select_originalPacket_regularCylindricalMembers_noConcentration'):
        result[selected_owner + '.' + name] = (selected_owner, 'definition' if name[0].isupper() else 'theorem')
    return result


def parse_audit(raw, selected):
    prefix = 'NATIVE_CYLINDRICAL_PROFILE_MASS' + ('_SELECTED' if selected else '')
    records = {kind: [] for kind in ('AXIOMS', 'ORIGIN', 'SUMMARY')}
    for kind, body in re.findall(re.escape(prefix) + r'_(AXIOMS|ORIGIN|SUMMARY) (\{[^\n]*\})', raw.decode()):
        records[kind].append(json_bytes(body))
    require(len(records['SUMMARY']) == 1, 'Missing or duplicate audit summary: ' + prefix)
    summary = records['SUMMARY'][0]
    required = public_inventory(selected)
    owners = {owner for owner, _ in required.values()}
    rows = records['AXIOMS']
    origins = records['ORIGIN']
    require(len(origins) == summary['origins'] == 2 and {r['module'] for r in origins} == owners,
            'Audit origin inventory mismatch')
    require(len(rows) == summary['declarations'] and len({r['name'] for r in rows}) == len(rows),
            'Audit declaration inventory incomplete or duplicated')
    require(all(type(r['private']) is bool and type(r['required_public']) is bool and
                r['module'] in owners and len(r['axioms']) == len(set(r['axioms'])) and
                set(r['axioms']) <= ALLOWED_AXIOMS for r in rows), 'Invalid audit declaration or axiom')
    actual_public = {r['name']: r['module'] for r in rows if r['required_public']}
    require(actual_public == {name: owner for name, (owner, _) in required.items()},
            'Audit does not contain every exact required public head at its actual owner')
    require(all(not r['private'] for r in rows if r['required_public']), 'Required head is private')
    require(summary['required_public'] == len(required) and summary['private'] == sum(r['private'] for r in rows),
            'Audit aggregate counts disagree')
    observed = set().union(*(set(r['axioms']) for r in rows))
    require(set(summary['distinct_axioms']) == observed <= ALLOWED_AXIOMS,
            'Audit summary axioms disagree with originating declarations')
    for origin in origins:
        own_rows = [r for r in rows if r['module'] == origin['module']]
        require(origin['declarations'] == len(own_rows) > 0 and
                origin['private'] == sum(r['private'] for r in own_rows) and
                origin['required_public'] == sum(r['required_public'] for r in own_rows),
                'Audit per-origin counts disagree')
    if selected:
        require(summary['required_theorems'] == 9 and summary['required_definitions'] == 2,
                'Supplemental audit declaration-kind counts disagree')
    return {'summary': summary, 'origins': origins,
            'requiredPublicHeads': {name: {'module': owner, 'kind': kind}
                                    for name, (owner, kind) in sorted(required.items())},
            'logSha256': digest(raw)}


def parse_resource_recipe(raw, expected_targets):
    tree = ast.parse(raw)
    assignments = {n.targets[0].id: n.value for n in tree.body
                   if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name)}
    owned = ast.literal_eval(assignments['OWNED_ROOT_RESOURCE_MODULES'].args[0])
    require(owned == expected_targets, 'Frozen builder owned resource set differs from roots')
    fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == 'module_memory_mib')
    require(len(fn.body) == 3 and isinstance(fn.body[0], ast.If) and isinstance(fn.body[1], ast.If),
            'Unreviewed builder memory-policy shape')
    require(ast.unparse(fn.body[0].test) == 'module in OWNED_ROOT_RESOURCE_MODULES' and
            ast.literal_eval(fn.body[0].body[0].value) == 10000 and
            ast.literal_eval(fn.body[1].body[0].value) == 10000,
            'Unreviewed owned or inherited memory cap')
    large = ast.literal_eval(fn.body[1].test.comparators[0]) | owned
    require(ast.unparse(fn.body[2].value) ==
            "6144 if module == 'JainFirst.DiscRotatingFredholm' else 4096", 'Unreviewed default memory recipe')
    return lambda module: 10000 if module in large else 6144 if module == 'JainFirst.DiscRotatingFredholm' else 4096


def package_options(module, root):
    package = root.rsplit('/', 1)[-1]
    if package == 'mathlib' and module.split('.')[0] in {'Mathlib', 'Archive', 'Counterexamples'}:
        return ['-Dpp.unicode.fun=true', '-DautoImplicit=false', '-DmaxSynthPendingDepth=3',
                '-Dweak.linter.unreachableTactic=false', '-Dweak.linter.unnecessarySeqFocus=false',
                '-Dweak.linter.mathlibStandardSet=true', '-Dweak.linter.style.header=true',
                '-Dweak.linter.checkInitImports=true', '-Dweak.linter.allScriptsDocumented=true',
                '-Dweak.linter.style.longFile=1500']
    if package == 'TauCeti' and module.split('.')[0] == 'TauCeti':
        return ['-Dweak.linter.mathlibStandardSet=true', '-Dweak.linter.unusedVariables.analyzeTactics=true',
                '-Dweak.linter.style.longFile=1500', '-Dweak.linter.style.longFileDefValue=1500',
                '-Dweak.linter.style.header=true', '-DwarningAsError=true']
    return []


class Acceptor:
    def __init__(self, args):
        self.args = args
        self.stage = 'provider'
        self.owned_checked = 0
        self.directory = Path(args.artifact_directory).resolve()
        self.git = GitBlobs(args.proof_repo)
        self.baseline_git = GitBlobs(args.baseline_repo or args.proof_repo)
        self.files = {}

    def data(self, name):
        require(name in self.files, 'Missing manifested evidence: ' + name)
        value = (self.directory / name).read_bytes()
        require(len(value) == self.files[name]['bytes'] and digest(value) == self.files[name]['sha256'],
                'Extracted evidence changed after verified extraction: ' + name)
        return value

    def obj(self, name):
        return json_bytes(self.data(name))

    def hash(self, name):
        require(name in self.files, 'Missing manifested evidence: ' + name)
        return digest(self.data(name))

    def provider(self):
        self.run = read_json(self.args.run_metadata)
        self.artifact = read_json(self.args.artifact_metadata)
        run, artifact = self.run, self.artifact
        require(run['status'] == 'completed' and run['conclusion'] == 'success',
                'Provider run is not completed successfully; no owned proof acceptance is possible')
        require(bool(HEX40.fullmatch(self.args.expected_helper_commit)), 'Expected helper commit must be immutable')
        require(run['head_sha'] == self.args.expected_helper_commit and run['head_commit']['id'] == run['head_sha'],
                'Provider workflow head is not the reviewed helper commit')
        require(run['repository']['full_name'] == run['head_repository']['full_name'] == REPOSITORY and
                run['repository']['id'] == run['head_repository']['id'] == REPOSITORY_ID,
                'Provider repository identity differs')
        require(run['event'] == 'pull_request' and run['head_branch'] == HEAD_BRANCH and run['path'] == WORKFLOW,
                'Unexpected provider workflow/event/branch')
        prs = [p for p in run['pull_requests'] if p['number'] == self.args.pull_request]
        require(len(prs) == 1 and prs[0]['head']['ref'] == HEAD_BRANCH and prs[0]['base']['ref'] == BASE_BRANCH,
                'Unexpected validation pull request or base branch')
        require(prs[0]['head']['repo']['id'] == prs[0]['base']['repo']['id'] == REPOSITORY_ID,
                'Provider pull request is not same-repository')
        self.run_id = str(run['id'])
        self.attempt = str(run['run_attempt'])
        require(not self.args.expected_run_id or self.run_id == self.args.expected_run_id,
                'Unexpected provider run id')
        require(not self.args.expected_artifact_id or str(artifact['id']) == self.args.expected_artifact_id,
                'Unexpected provider artifact id')
        require(artifact['expired'] is False and artifact['name'] ==
                'cylindrical-profile-mass-evidence-' + self.run_id + '-' + self.attempt,
                'Wrong or expired provider artifact')
        producer = artifact['workflow_run']
        require(str(producer['id']) == self.run_id and producer['head_sha'] == run['head_sha'] and
                producer['head_branch'] == HEAD_BRANCH and
                producer['repository_id'] == producer['head_repository_id'] == REPOSITORY_ID,
                'Artifact provider/run identity mismatch')
        self.zip_hash = file_digest(self.args.artifact_zip)
        require(artifact['digest'] == 'sha256:' + self.zip_hash and
                Path(self.args.artifact_zip).stat().st_size == artifact['size_in_bytes'],
                'Provider archive digest or size mismatch')
        self.run_start = timestamp(run['run_started_at'])
        self.run_end = timestamp(run['updated_at'])
        self.artifact_time = timestamp(artifact['created_at'])
        require(self.run_start <= self.artifact_time <= self.run_end + 5, 'Provider timestamps disagree')

    def extract(self):
        self.stage = 'archive'
        require(not self.directory.exists(), 'Refuse an existing artifact extraction directory')
        with zipfile.ZipFile(self.args.artifact_zip) as archive:
            files = {}
            total = 0
            for entry in archive.infolist():
                name = entry.filename.rstrip('/') if entry.is_dir() else entry.filename
                safe_relative(name)
                kind = stat.S_IFMT(entry.external_attr >> 16)
                require(kind in (0, stat.S_IFREG, stat.S_IFDIR), 'Nonregular ZIP entry: ' + name)
                require(not entry.flag_bits & 1, 'Encrypted evidence ZIP is unsupported')
                if entry.is_dir():
                    continue
                require(name not in files, 'Duplicate ZIP member: ' + name)
                files[name] = entry
                total += entry.file_size
            require(total <= self.args.max_expanded_bytes, 'Evidence ZIP exceeds the explicit expansion bound')
            require('manifest.json' in files, 'Evidence ZIP has no manifest')
            manifest = json_bytes(archive.read(files['manifest.json']))
            require(manifest.get('candidate_complete') is True,
                    'Artifact is an incomplete diagnostic checkpoint, not a successful owned candidate')
            inventory = manifest['files']
            require(set(inventory) == set(files) - {'manifest.json'}, 'Manifest and ZIP file sets differ')
            for name, row in inventory.items():
                safe_relative(name)
                require(type(row['bytes']) is int and row['bytes'] >= 0 and HEX64.fullmatch(row['sha256']),
                        'Malformed manifest row: ' + name)
                require(row['bytes'] == files[name].file_size, 'Manifest size differs: ' + name)
            self.directory.mkdir(parents=True)
            for name, entry in files.items():
                destination = self.directory / name
                destination.parent.mkdir(parents=True, exist_ok=True)
                h = hashlib.sha256()
                size = 0
                with archive.open(entry) as source, destination.open('xb') as output:
                    for block in iter(lambda: source.read(1024 * 1024), b''):
                        size += len(block)
                        h.update(block)
                        output.write(block)
                require(size == entry.file_size, 'Truncated ZIP member: ' + name)
                if name != 'manifest.json':
                    require(h.hexdigest() == inventory[name]['sha256'], 'Manifest hash differs: ' + name)
            self.files = inventory
            self.manifest = manifest
            self.manifest_hash = file_digest(self.directory / 'manifest.json')

    def identities(self):
        self.stage = 'source and runtime identities'
        self.helper_hashes = read_json(self.args.helper_hashes)
        self.source_hashes = read_json(self.args.source_hashes)
        self.spec = read_json(self.args.spec)
        require(self.spec['files'] == self.source_hashes and set(self.spec['targets']) == TARGETS and
                len(self.spec['targets']) == 6 and len(self.source_hashes) == 6, 'Frozen six-root source specification differs')
        self.targets = self.spec['targets']
        self.source = self.spec['source_commit']
        require(HEX40.fullmatch(self.source), 'Proof source pin is not immutable')
        require(digest(Path(self.args.spec).read_bytes()) == self.helper_hashes[HELPERS + 'expected-sources.json'],
                'External source spec is not the reviewed helper file')
        expected_helper_members = {}
        for path, sha in self.helper_hashes.items():
            require(path == WORKFLOW or path.startswith(HELPERS), 'Unexpected frozen helper path')
            member = 'helpers/' + PurePosixPath(path).name
            require(member not in expected_helper_members and HEX64.fullmatch(sha), 'Duplicate or invalid frozen helper binding')
            expected_helper_members[member] = sha
            require(self.hash(member) == sha, 'Exported helper/workflow differs from frozen review: ' + path)
        require({n for n in self.files if n.startswith('helpers/')} == set(expected_helper_members),
                'Exported helper inventory differs from frozen review')
        self.memory = parse_resource_recipe(self.data('helpers/lean_build.py'), TARGETS)
        require(self.obj('helpers/expected-sources.json') == self.spec, 'Artifact source spec differs')
        self.candidate = self.obj('cylindrical-profile-mass-acceptance-candidate.json')
        c, m = self.candidate, self.manifest
        require(c['schema'] == 'cylindrical-profile-mass-hosted-candidate/v1' and
                c['status'] == 'strict-checks-complete-independent-review-required', 'Not the reviewed candidate schema/status')
        require(m['schema'] == 'cylindrical-profile-mass-evidence/v1' and
                m['source_commit'] == c['proof_source_commit'] == self.source and
                m['compiler_sha256'] == c['compiler_sha256'] == COMPILER,
                'Candidate/source/compiler identity mismatch')
        for value in (c, m):
            require(str(value['run_id']) == self.run_id and str(value['run_attempt']) == self.attempt,
                    'Candidate run/attempt differs from provider')
        require(c['targets'] == self.targets and c['owned_source_sha256'] == self.source_hashes,
                'Candidate target/source bindings differ')
        require(c['restored_checkpoint'] == self.spec['checkpoint'] and
                self.obj('ci-cache-pin.json') == self.spec['checkpoint']['marker'], 'Restored checkpoint marker differs')
        self.merge = c['workflow_commit']
        require(HEX40.fullmatch(self.merge) and c['workflow_sha'] == self.merge,
                'Missing or inconsistent runtime workflow merge commit')
        require(finite_number(c['started_unix']) and finite_number(c['finished_unix']) and
                self.run_start - 5 <= c['started_unix'] <= c['finished_unix'] <= self.artifact_time + 5,
                'Candidate validation interval is outside provider execution')
        preparation = self.obj('ci-prepare.json')
        require(preparation['proof_source_commit'] == self.source and preparation['files'] == self.source_hashes and
                preparation['workflow_commit'] == preparation['workflow_sha'] == self.merge and
                preparation['compiler_sha256'] == COMPILER and preparation['toolchain_archive_sha256'] == ARCHIVE,
                'Preparation identity differs from candidate')
        require(preparation['logical_repo'] == LOGICAL_REPO and preparation['logical_base'] == LOGICAL_BASE and
                preparation['logical_lean'] == LEAN, 'Unexpected producer logical paths')
        self.tree = self.git.tree(self.source)
        self.project_sources = {}
        self.project_bodies = {}
        for path, expected in self.source_hashes.items():
            require(path in self.tree and digest(self.git.blob(self.tree[path])) == expected,
                    'Owned source differs from immutable proof Git blob: ' + path)
            require(self.hash('proof-sources/' + path) == expected, 'Exported owned source differs: ' + path)
        require({n for n in self.files if n.startswith('proof-sources/')} ==
                {'proof-sources/' + p for p in self.source_hashes}, 'Unexpected exported proof source inventory')
        self.configs = {p: digest(self.git.blob(self.tree[p])) for p in CONFIGS}
        self.config_paths = {LOGICAL_REPO + '/' + p: h for p, h in self.configs.items()}
        self.package_manifest = json_bytes(self.git.blob(self.tree['lake-manifest.json']))
        self.packages = {p['name']: p for p in self.package_manifest['packages']}
        require(len(self.packages) == len(self.package_manifest['packages']) == 10, 'Unexpected external package inventory')

    def foundation(self):
        self.stage = 'pinned external foundation and exact source graph'
        self.nodes = self.obj('current-closure.json')
        self.provenance = self.obj('ci-bootstrap/provenance.json')
        p = self.provenance
        before = self.obj('ci-bootstrap/source-config-before.json')
        require(before == self.obj('ci-bootstrap/source-config-after.json'), 'Bootstrap sources/configurations changed')
        require(all(HEX64.fullmatch(v) for v in before.values()), 'Invalid source snapshot digest')
        self.snapshot = before
        require(p['status'] == 'ready' and p['all_six_external_parts'] is True and
                p['sources_and_configurations_unchanged'] is True and p['external_proof_build_fallback'] is False,
                'External bootstrap was incomplete or used a proof-build fallback')
        require(p['compiler']['lean_sha256'] == COMPILER and p['compiler']['toolchain'] == 'leanprover/lean4:v4.36.0' and
                p['root_configs'] == self.configs and p['repository']['head'] == self.source and
                p['repository']['tree'] == self.git.git('rev-parse', self.source + '^{tree}').decode().strip(),
                'Bootstrap compiler/configuration/proof identity differs')
        ci = p['ci']
        require(ci['GITHUB_REPOSITORY'] == REPOSITORY and ci['GITHUB_JOB'] == 'cylindrical-profile-mass' and
                ci['GITHUB_RUN_ID'] == self.run_id and ci['GITHUB_RUN_ATTEMPT'] == self.attempt and
                ci['GITHUB_SHA'] == ci['GITHUB_WORKFLOW_SHA'] == self.merge and
                ci['GITHUB_WORKFLOW_REF'] == REPOSITORY + '/' + WORKFLOW + '@refs/pull/' + str(self.args.pull_request) + '/merge',
                'Bootstrap runtime context differs')
        require(p['builder_sha256'] == self.hash('helpers/lean_build.py') and
                p['helper_sha256'] == self.hash('helpers/bootstrap_external.py') and
                p['target_inventory_sha256'] == self.hash('helpers/targets.txt') and
                set(p['targets']) == TARGETS and len(p['targets']) == 6 and
                p['closure_sha256'] == self.hash('current-closure.json') and p['closure_count'] == len(self.nodes),
                'Bootstrap helper/closure/target bindings differ')
        require(p['lake_config_sha256'] == self.hash('ci-bootstrap/lake-config.toml'), 'External Lake configuration hash differs')
        require(set(p['packages']) == set(self.packages), 'Bootstrap external package set differs')
        for name, package in self.packages.items():
            row = p['packages'][name]
            require(row['head'] == row['revision'] == package['rev'] and row['url'].removesuffix('.git') ==
                    package['url'].removesuffix('.git') and HEX40.fullmatch(row['tree']),
                    'External package identity differs: ' + name)
        for command in p['commands']:
            path = 'ci-bootstrap/' + str(safe_relative(command['log']))
            require(command['exit_code'] == 0 and self.hash(path) == command['log_sha256'],
                    'Bootstrap command failed or its original log differs: ' + command['name'])
        self.external = self.obj('ci-bootstrap/external-artifacts.json')
        require(p['external_artifact_inventory_sha256'] == self.hash('ci-bootstrap/external-artifacts.json') and
                p['external_module_count'] == len(self.external) and p['artifact_part_count'] == 6 * len(self.external),
                'External artifact inventory binding differs')
        allowed_roots = {LOGICAL_REPO} | {LOGICAL_REPO + '/.lake/packages/' + n for n in self.packages}
        project_nodes = set()
        for name, node in self.nodes.items():
            require(MODULE.fullmatch(name) and node['root'] in allowed_roots and
                    type(node['imports']) is list and all(MODULE.fullmatch(d) for d in node['imports']),
                    'Invalid source-graph module/import/root: ' + name)
            relative = name.replace('.', '/')
            require(node['source'] == node['root'] + '/' + relative + '.lean' and
                    node['output'] == node['root'] + '/.lake/build/lib/lean/' + relative + '.olean',
                    'Noncanonical source/artifact graph path: ' + name)
            require(node['source'] in before, 'Source graph node missing from bootstrap snapshot: ' + name)
            if is_project(name):
                require(node['root'] == LOGICAL_REPO and relative + '.lean' in self.tree,
                        'Missing immutable project source: ' + name)
                body = self.git.blob(self.tree[relative + '.lean'])
                sha = digest(body)
                require(before[node['source']] == sha and header_imports(body.decode()) == node['imports'],
                        'Project source/header differs from immutable Git blob: ' + name)
                self.project_sources[relative + '.lean'] = sha
                self.project_bodies[name] = body
                project_nodes.add(name)
            else:
                require(node['root'] != LOGICAL_REPO and name in self.external, 'Unpinned external graph node: ' + name)
                row = self.external[name]
                require(row['source_sha256'] == before[node['source']] and set(row['artifacts']) == set(PARTS),
                        'External source/artifact inventory differs: ' + name)
                for suffix, path in output_parts(node).items():
                    part = row['artifacts'][suffix]
                    require(part['path'] == path and HEX64.fullmatch(part['sha256']) and
                            type(part['bytes']) is int and part['bytes'] >= 0, 'Invalid external artifact part: ' + name)
        require(set(self.external) == set(self.nodes) - project_nodes, 'External inventory and source graph differ')
        require(TARGETS <= project_nodes, 'Source graph omits an owned root')
        self.order = topological_order(self.nodes, self.targets)
        self.project_nodes = project_nodes
        for path, value in self.config_paths.items():
            require(before.get(path) == value, 'Root configuration snapshot differs')
        self.package_configs = {root: {root + '/' + name: before[root + '/' + name]
                                      for name in ('lakefile.lean', 'lakefile.toml', 'lean-toolchain', 'lake-manifest.json')
                                      if root + '/' + name in before}
                                for root in allowed_roots if root != LOGICAL_REPO}
        self.package_configs[LOGICAL_REPO] = {}

    def replay_policy(self):
        self.stage = 'independent changed-source replay policy'
        self.policy = self.obj('transitive-source-replay-policy.json')
        require(self.policy['schema'] == 'forced-transitive-source-replay-v1' and
                self.policy['baseline_immutable_source'] == BASELINE, 'Unexpected source replay baseline/policy')
        baseline_tree = self.baseline_git.tree(BASELINE)
        changed = {path[:-5].replace('/', '.') for path, blob in self.tree.items()
                   if path.startswith('JainFirst/') and path.endswith('.lean') and baseline_tree.get(path) != blob}
        require(set(self.policy['changed_project_sources']) == changed and
                len(self.policy['changed_project_sources']) == len(changed) and
                set(self.policy['seeds']) == changed | TARGETS and len(self.policy['seeds']) == len(changed | TARGETS),
                'Producer replay seeds differ from the actual immutable source diff')
        require('JainFirst' not in self.project_nodes or self.tree.get('JainFirst.lean') == baseline_tree.get('JainFirst.lean'),
                'Changed root umbrella is outside the producer replay scanner')
        affected = set()
        certificates = {}
        digests = {}
        for name in self.order:
            node = self.nodes[name]
            if name in changed | TARGETS or any(d in affected for d in node['imports']):
                affected.add(name)
            children = []
            for child in node['imports']:
                if child not in digests:
                    require(child not in self.nodes, 'Source graph topological order is invalid')
                    value = {'builtin': child, 'compiler': COMPILER}
                    digests[child] = digest(json.dumps(value, sort_keys=True, separators=(',', ':')).encode())
                children.append([child, digests[child]])
            payload = {'module': name, 'source': node['source'], 'source_sha256': self.snapshot[node['source']],
                       'configuration': self.config_paths, 'packageConfiguration': self.package_configs[node['root']],
                       'packageOptions': package_options(name, node['root']), 'compiler': COMPILER, 'imports': children}
            digests[name] = digest(json.dumps(payload, sort_keys=True, separators=(',', ':')).encode())
        for name in affected:
            seen = set()
            todo = [name]
            while todo:
                m = todo.pop()
                if m in seen or m not in self.nodes:
                    continue
                seen.add(m)
                todo.extend(self.nodes[m]['imports'])
            certificates[name] = {'schema': REPLAY_SCHEMA, 'module': name, 'sha256': digests[name],
                                  'source_modules': len(seen)}
        self.affected = affected
        self.certificates = certificates
        self.changed_reachable = changed & self.project_nodes
        replay = self.candidate['source_replay_validation']
        require(replay['schema'] == REPLAY_SCHEMA and replay['policy_sha256'] == self.hash('transitive-source-replay-policy.json') and
                replay['affected_count'] == len(affected) and len(replay['validated']) == len(affected),
                'Candidate replay counts/policy binding differs')
        self.replay_rows = {r['module']: r for r in replay['validated']}
        require(set(self.replay_rows) == affected, 'Candidate replay inventory is incomplete or duplicated')
        state = self.obj('replay-status.json')
        require(state['targets'] == self.targets and state['total'] == state['done'] == len(self.nodes) and
                state['pending'] == 0 and state['running'] == [] and state['failed'] is False and
                set(state['strict_roots_done']) == TARGETS and set(state['source_replay_required']) == affected and
                set(state['source_replay_done']) == affected, 'Final scheduler checkpoint is not complete')

    def receipts(self):
        self.stage = 'recursive project receipts and six fresh strict roots'
        output_hashes = {name: {part['path']: part['sha256'] for part in row['artifacts'].values()}
                         for name, row in self.external.items()}
        strict_checks = []
        fresh_dependencies = 0
        reused_dependencies = 0
        current_receipts = {}
        for name in self.order:
            if not is_project(name):
                continue
            node = self.nodes[name]
            receipt_name = 'receipts/' + name + '.json'
            log_name = 'logs/' + name + '.log'
            q = self.obj(receipt_name)
            require(q['module'] == name and q['exit_code'] == 0 and q['stable'] is True and
                    q['all_six_artifacts'] is True and not q.get('verificationKind'),
                    'Project receipt is failed, unstable, incomplete, or a peer-reuse substitute: ' + name)
            require(type(q['warningAsError']) is bool and finite_number(q['seconds']) and q['seconds'] >= 0,
                    'Invalid project invocation metadata: ' + name)
            require(q['compilerDistribution']['release'] == 'v4.36.0' and
                    q['compilerDistribution']['lean_binary_sha256'] == COMPILER and
                    q['packageOptions'] == [] and q['packageConfiguration'] == {}, 'Project compiler/options differ: ' + name)
            require(self.hash(log_name) == q['log_sha256'], 'Project original compiler log differs: ' + name)
            expected_command = [LEAN, '-j1', '-M' + str(self.memory(name))]
            if q['warningAsError']:
                expected_command.append('-DwarningAsError=true')
            expected_command += ['-o', node['output'], '-i', node['output'][:-6] + '.ilean', node['source']]
            require(q['command'] == expected_command and q['cwd'] == LOGICAL_REPO,
                    'Project compiler recipe/path differs: ' + name)
            expected_inputs = {node['source']: self.snapshot[node['source']], **self.config_paths}
            for child in node['imports']:
                if child not in self.nodes:
                    continue
                require(child in output_hashes, 'Dependency receipt must be validated before its consumer: ' + child)
                expected_inputs[self.nodes[child]['source']] = self.snapshot[self.nodes[child]['source']]
                expected_inputs.update(output_hashes[child])
            require(q['source_and_imports_before'] == q['source_and_imports_after'] == expected_inputs,
                    'Project source/configuration/direct-import receipt differs: ' + name)
            parts = output_parts(node)
            require(set(q['artifacts']) == set(parts.values()) and all(HEX64.fullmatch(h) for h in q['artifacts'].values()),
                    'Project six-output receipt inventory differs: ' + name)
            output_hashes[name] = q['artifacts']
            execution = q['ciExecution']
            require(finite_number(execution['started_unix_time']) and finite_number(execution['finished_unix_time']) and
                    execution['started_unix_time'] <= execution['finished_unix_time'], 'Invalid project execution interval')
            fresh = execution['GITHUB_RUN_ID'] == self.run_id and execution['GITHUB_RUN_ATTEMPT'] == self.attempt
            if fresh:
                require(execution['GITHUB_SHA'] == execution['CONSERVATION_CI_WORKFLOW_SHA'] == self.merge and
                        self.candidate['started_unix'] - 1 <= execution['started_unix_time'] <=
                        execution['finished_unix_time'] <= self.candidate['finished_unix'] + 1,
                        'Same-run project invocation context/time differs: ' + name)
            if name in self.affected:
                replay = q['sourceReplay']
                require(replay['kind'] == 'fresh-compiler' and type(replay['strictInvocation']) is bool and
                        replay['strictInvocation'] == q['warningAsError'] and
                        replay['before'] == replay['after'] == self.certificates[name],
                        'Current recursive source certificate differs: ' + name)
                require(finite_number(replay['started_unix_time']) and finite_number(replay['finished_unix_time']) and
                        replay['started_unix_time'] == execution['started_unix_time'] <= replay['finished_unix_time'],
                        'Invalid recursive replay invocation interval: ' + name)
                row = self.replay_rows[name]
                require(row['receipt'] == LOGICAL_BUILD + '/receipts/' + name + '.json' and
                        row['receipt_sha256'] == self.hash(receipt_name) and row['certificate'] == self.certificates[name],
                        'Candidate recursive receipt binding differs: ' + name)
            if name in TARGETS:
                require(fresh and q['warningAsError'] and q['sourceReplay']['strictInvocation'],
                        'Owned target was not freshly and strictly compiled in this run: ' + name)
                require(self.candidate['target_receipts'][name] == self.hash(receipt_name),
                        'Owned candidate receipt hash differs: ' + name)
                for suffix, producer_path in parts.items():
                    member = 'target-artifacts/' + name.replace('.', '/') + suffix
                    require(self.hash(member) == q['artifacts'][producer_path], 'Owned artifact bytes differ: ' + member)
                strict_checks.append({'module': name, 'sourceSha256': self.snapshot[node['source']],
                                      'exitCode': 0, 'seconds': q['seconds'],
                                      'receipt': str(self.directory / receipt_name), 'receiptSha256': self.hash(receipt_name),
                                      'log': str(self.directory / log_name), 'logSha256': self.hash(log_name),
                                      'warningAsError': True, 'sameRun': True})
                self.owned_checked += 1
            elif fresh:
                fresh_dependencies += 1
            else:
                reused_dependencies += 1
            current_receipts[name] = self.hash(receipt_name)
        require(len(strict_checks) == self.owned_checked == 6 and set(self.candidate['target_receipts']) == TARGETS,
                'Six exact owned receipts were not accepted')
        expected_artifacts = {'target-artifacts/' + name.replace('.', '/') + suffix for name in TARGETS for suffix in PARTS}
        require({n for n in self.files if n.startswith('target-artifacts/')} == expected_artifacts,
                'Exported owned output inventory is not exactly thirty-six parts')
        self.strict_checks = sorted(strict_checks, key=lambda row: row['module'])
        self.validation_counts = {'manifestFiles': len(self.files), 'ownedStrictFresh': 6, 'ownedArtifactPartsRehashed': 36,
                                  'projectClosureModules': len(self.project_nodes),
                                  'projectSourceHeadersVerified': len(self.project_sources),
                                  'projectReceiptsValidated': len(current_receipts),
                                  'freshProjectDependencies': fresh_dependencies,
                                  'reusedProjectDependencies': reused_dependencies,
                                  'externalPinnedFoundationModules': len(self.external),
                                  'externalPinnedFoundationArtifactParts': 6 * len(self.external),
                                  'changedReachableProjectSources': len(self.changed_reachable),
                                  'recursiveReplayCertificates': len(self.affected)}

    def audits(self):
        self.stage = 'two complete actual-origin audit transcripts'
        audits = {}
        all_required = set()
        for selected, label, suffix, candidate_key in (
                (False, 'original', 'Audit', 'actual_origin_audit'),
                (True, 'selected', 'SelectedAudit', 'selected_actual_origin_audit')):
            name = PREFIX + 'NativeCylindricalProfileMass' + suffix
            member = 'logs/' + name + '.log'
            actual = parse_audit(self.data(member), selected)
            recorded = self.candidate[candidate_key]
            require(actual['summary'] == recorded['summary'] and actual['origins'] == recorded['origins'] and
                    actual['logSha256'] == recorded['log_sha256'], 'Candidate audit summary/log differs: ' + label)
            if selected:
                require(recorded['required_public'] == {n: owner for n, (owner, _) in public_inventory(True).items()},
                        'Candidate supplemental public-head binding differs')
            require(not (all_required & actual['requiredPublicHeads'].keys()), 'Duplicate public head across the two audits')
            all_required.update(actual['requiredPublicHeads'])
            actual['log'] = str(self.directory / member)
            audits[label] = actual
        require(len(all_required) == 17, 'Combined exact public audit inventory is not seventeen heads')
        self.audit = audits
        self.validation_counts.update(auditOrigins=4, auditedRequiredPublicHeads=17,
                                      auditedRequiredTheorems=15, auditedRequiredDefinitions=2,
                                      auditedOriginatingDeclarations=sum(a['summary']['declarations'] for a in audits.values()),
                                      auditedPrivateDeclarations=sum(a['summary']['private'] for a in audits.values()))

    def accept(self):
        self.provider()
        self.extract()
        self.identities()
        self.foundation()
        self.replay_policy()
        self.receipts()
        self.audits()
        self.stage = 'complete'
        return {'schema': SCHEMA, 'status': 'PASS', 'artifactDirectory': str(self.directory),
                'proofSourceCommit': self.source, 'sourceHashes': self.source_hashes,
                'projectSourceSha256': dict(sorted(self.project_sources.items())),
                'rootConfigSha256': self.configs, 'strictChecks': self.strict_checks, 'audit': self.audit,
                'validationCounts': self.validation_counts,
                'validationScope': {
                    'owned': 'All six owned roots freshly compiled with strict warnings in this provider run; all thirty-six exported output parts independently rehashed.',
                    'projectDependencies': 'Every current project source and import header checked against immutable Git; successful exact compiler recipes, logs, configurations and complete direct input/output receipt maps checked recursively. Dependencies are counted separately as same-run or reused; non-owned output bytes are not exported and are not represented as independently rehashed.',
                    'changedSources': 'Actual baseline-to-proof source diff independently recomputed; every affected descendant checked against a complete current recursive source/configuration/compiler certificate, even when output bytes coincide.',
                    'externalFoundation': 'Exact pinned official external cache foundation and six-part inventories verified through producer bootstrap evidence; inherited external proof kernels and non-exported external output bytes are not independently replayed here.',
                    'audit': 'Both fresh strict actual-origin audits; exact four owners and seventeen public heads; all reported generated/private declarations and recursive standard-three axiom inventories checked.',
                    'authority': 'Authentic raw provider API objects are supplied by the caller; archive digest, provider run/head/artifact relationships and reviewed helper hashes are independently checked. No status promotion or local Lean pass is fabricated.'},
                'runId': self.run_id, 'runAttempt': self.attempt, 'artifactId': str(self.artifact['id']),
                'artifactSha256': self.zip_hash, 'workflowHeadSha': self.args.expected_helper_commit,
                'workflowMergeSha': self.merge,
                'candidateSha256': self.hash('cylindrical-profile-mass-acceptance-candidate.json'),
                'manifestSha256': self.manifest_hash, 'helperHashes': self.helper_hashes,
                'providerRunMetadata': str(Path(self.args.run_metadata).resolve()),
                'providerArtifactMetadata': str(Path(self.args.artifact_metadata).resolve()),
                'artifactZip': str(Path(self.args.artifact_zip).resolve()),
                'providerRunMetadataSha256': file_digest(self.args.run_metadata),
                'providerArtifactMetadataSha256': file_digest(self.args.artifact_metadata),
                'sourceReplayBaseline': BASELINE, 'sourceReplayModules': sorted(self.affected),
                'acceptorSha256': file_digest(__file__)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('artifact-zip', 'artifact-metadata', 'run-metadata', 'expected-helper-commit',
                 'spec', 'helper-hashes', 'source-hashes', 'proof-repo', 'artifact-directory', 'output'):
        parser.add_argument('--' + name, required=True)
    parser.add_argument('--baseline-repo', help='Read-only Git object store for the original baseline; defaults to proof-repo')
    parser.add_argument('--expected-run-id')
    parser.add_argument('--expected-artifact-id')
    parser.add_argument('--pull-request', type=int, default=23)
    parser.add_argument('--max-expanded-bytes', type=int, default=8 * 1024 ** 3)
    args = parser.parse_args()
    output = Path(args.output).resolve()
    require(not output.exists(), 'Refuse to replace an existing acceptance report')
    acceptor = Acceptor(args)
    try:
        result = acceptor.accept()
        code = 0
    except (Rejected, KeyError, ValueError, TypeError, OSError, zipfile.BadZipFile) as error:
        result = {'schema': SCHEMA, 'status': 'REJECTED', 'failedStage': acceptor.stage,
                  'reason': str(error), 'ownedChecksPerformed': acceptor.owned_checked,
                  'artifactDirectory': str(acceptor.directory), 'acceptorSha256': file_digest(__file__)}
        code = 1
    finally:
        acceptor.git.close()
        acceptor.baseline_git.close()
    output.parent.mkdir(parents=True, exist_ok=True)
    temp = output.with_name(output.name + '.tmp-' + str(os.getpid()))
    with temp.open('x') as stream:
        json.dump(result, stream, indent=2, sort_keys=True)
        stream.write('\n')
    os.replace(temp, output)
    print(json.dumps({'status': result['status'], 'output': str(output),
                      'validationCounts': result.get('validationCounts'),
                      'failedStage': result.get('failedStage'), 'reason': result.get('reason')}, sort_keys=True))
    return code


if __name__ == '__main__':
    raise SystemExit(main())
