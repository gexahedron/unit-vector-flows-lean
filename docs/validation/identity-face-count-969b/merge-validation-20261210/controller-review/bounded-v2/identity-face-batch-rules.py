#!/usr/bin/env python3
"""Pure, fail-closed data and export rules for the proposed bounded PR262 batch."""
from __future__ import annotations

import copy
import hashlib
import json
from pathlib import PurePosixPath
import re

OWNED_PREFIX = 'JainFirst.Unconditional.ContinuationIdentityFace.'
MODULE = re.compile(r'[A-Za-z_][A-Za-z0-9_\'.]*(?:\.[A-Za-z0-9_\']+)*')
SHA1 = re.compile(r'[0-9a-f]{40}')
SHA256 = re.compile(r'[0-9a-f]{64}')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def blob(b):
    return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()


def unique(pairs):
    obj = {}
    for k, v in pairs:
        require(k not in obj, 'Duplicate JSON key: ' + k)
        obj[k] = v
    return obj


def read_json(b):
    def reject(v):
        raise ValueError('Nonfinite JSON value: ' + v)
    return json.loads(b, object_pairs_hook=unique, parse_constant=reject)


def strip_comments(text):
    out, depth, i = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith('/-', i): depth += 1; i += 2
            elif text.startswith('-/', i): depth -= 1; i += 2
            else: out.append('\n' if text[i] == '\n' else ' '); i += 1
        elif text.startswith('/-', i): depth = 1; i += 2
        elif text.startswith('--', i):
            j = text.find('\n', i)
            if j < 0: break
            i = j
        else: out.append(text[i]); i += 1
    require(depth == 0, 'Unclosed Lean comment')
    return ''.join(out)


def imports(text):
    result = set()
    for m in re.finditer(r'^\s*(?:public\s+)?import\s+(?:all\s+)?([^\n]+)', strip_comments(text), re.M):
        names = m[1].split()
        require(all(MODULE.fullmatch(n) for n in names), 'Unsupported import syntax')
        result.update(names)
    return sorted(result)


def validate_policy(p):
    require(p['schema'] == 'pr262-batch-policy/v1', 'Wrong policy schema')
    require(p['repository'] == 'gexahedron/unit-vector-flows-lean' and
            p['controller_branch'] == 'codex/pr262-bounded-check-20261210-codex' and
            p['proof_branch'] == 'codex/pr262-merge-validation-20261210', 'Wrong repository/branches')
    require(type(p['max_rounds']) is int and p['max_rounds'] == 4, 'Exactly four maximum rounds')
    require(1 <= p['work_minutes'] <= 125 and 1 <= p['pack_minutes'] <= 18 and
            p['work_minutes'] + p['pack_minutes'] <= 143, 'Deadline exceeds job reserve')
    require(1 <= p['round_minutes'] <= 18 and 1 <= p['bootstrap_minutes'] <= 30 and
            1 <= p['wait_minutes'] <= 12 and 15 <= p['poll_seconds'] <= 60 and
            60 <= p['minimum_round_seconds'] <= p['round_minutes'] * 60, 'Unbounded timing policy')
    require(p['allowed_owned_import_additions'] == {
        OWNED_PREFIX + 'ExactConjugacy': [
            'JainFirst.Pairwise.CobordismFixedBoundaryRetraction',
            'Mathlib.Basic.Real.Basic',
            'Mathlib.Geometry.Manifold.IsManifold.Basic']}, 'Additional import policy changed')


def validate_control(initial, candidate, allowed_baseline_imports, extras):
    """Only proof SHA and12implementation records may change; Audit is frozen."""
    require(SHA1.fullmatch(candidate.get('source_commit', '')) is not None, 'Full immutable proof SHA required')
    require(set(candidate) == set(initial), 'Control key inventory changed')
    owners = initial['proof']['expected']['roots']
    audits = initial['proof']['expected']['audits']
    require(len(owners) == len(set(owners)) == 12 and audits == [OWNED_PREFIX + 'Audit'], 'Wrong fixed12+1scope')
    normalized = copy.deepcopy(candidate)
    normalized['source_commit'] = initial['source_commit']
    require(set(candidate['modules']) == set(initial['modules']), 'Module compilation allowlist changed')
    changed = []
    for owner in owners:
        record = candidate['modules'][owner]
        require(set(record) == {'git_blob', 'sha256', 'imports'}, 'Owned module record keys changed')
        require(SHA1.fullmatch(record.get('git_blob', '')) and SHA256.fullmatch(record.get('sha256', '')),
                'Malformed owned source digest')
        names = record['imports']
        require(isinstance(names, list) and names == sorted(set(names)) and len(names) <= 32
                and all(isinstance(n, str) and MODULE.fullmatch(n) for n in names), 'Unbounded/malformed owned imports')
        original = set(initial['modules'][owner]['imports'])
        additions = set(extras.get(owner, []))
        require(additions <= set(allowed_baseline_imports), 'Additional import absent from authenticated baseline closure')
        require(original <= set(names) <= original | additions,
                'Existing imports changed or addition escaped the three-name policy')
        if record != initial['modules'][owner]: changed.append(owner)
        normalized['modules'][owner] = initial['modules'][owner]
    require(normalized == initial, 'Donor/config/frontier/Audit/manifest/control policy changed')
    pending = set(owners)
    while pending:
        ready = {m for m in pending if not (set(candidate['modules'][m]['imports']) & pending)}
        require(ready, 'Owned import cycle')
        pending -= ready
    return changed


def validate_git_sources(initial, candidate, baseline_tree, candidate_tree, read, fixed_configs):
    owners = initial['proof']['expected']['roots']
    allowed_paths = {m.replace('.', '/') + '.lean' for m in owners}
    changed = {p for p in set(baseline_tree) | set(candidate_tree) if baseline_tree.get(p) != candidate_tree.get(p)}
    require(changed <= allowed_paths, 'A nonowned project Lean source changed')
    for module, record in candidate['modules'].items():
        path = module.replace('.', '/') + '.lean'
        data = read(path)
        require(blob(data) == record['git_blob'] and sha(data) == record['sha256'] and
                imports(data.decode()) == record['imports'], 'Candidate source/blob/import binding differs: ' + module)
    for path, digest in fixed_configs.items():
        require(sha(read(path)) == digest, 'Pinned configuration/controller changed: ' + path)
    manifest = candidate['proof']['contribution']
    data = read(manifest)
    require(blob(data) == initial['proof']['contribution_git_blob_sha'] and
            read_json(data) == initial['proof']['expected'], 'Contribution manifest changed')


def exportable(relative, owned_modules):
    """Export only evidence, never toolchain links, source aliases, or .lake."""
    p = PurePosixPath(relative)
    if p.is_absolute() or '..' in p.parts or '\\' in relative or p.as_posix() != relative:
        return False
    parts = p.parts
    if len(parts) == 1: return p.suffix in {'.json', '.log'}
    if len(parts) == 2 and parts[0] in {'plans', 'probes', 'logs'}:
        return p.suffix in {'.json', '.log'}
    if len(parts) == 2 and parts[0] == 'state': return p.suffix == '.json'
    if len(parts) >= 4 and parts[:2] == ('state', 'runs') and parts[2].isdigit():
        rest = PurePosixPath(*parts[3:])
        if len(rest.parts) == 1: return rest.suffix == '.json'
        if len(rest.parts) == 2 and rest.parts[0] == 'logs': return rest.suffix == '.log'
        if rest.parts[0] == 'strict':
            r = PurePosixPath(*rest.parts[1:])
            return any(r.parent == PurePosixPath(m.replace('.', '/')).parent and
                       r.name.startswith(PurePosixPath(m.replace('.', '/')).name + '.') for m in owned_modules)
    return False
