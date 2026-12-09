#!/usr/bin/env python3
"""Reproduce the consolidated source from immutable original Git blobs.

Run from any repository directory, for example:
  python docs/validation/continuation-coherent-class-9b02/consolidation-generator.py \
    --repo . --output-dir /tmp/jain-coherent-class-reproduction

The deleted modular worktree sources are never read. This generator performs
no Lean compilation and does not change the repository's implementation.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

DEFAULT_SOURCE_COMMIT = 'be2ed990cf696181e82e33eb872a8ad92a527c77'
PREFIX = 'JainFirst.Unconditional.ContinuationCoherentClass.'
SOURCE_RELATIVE = Path('JainFirst/Unconditional/ContinuationCoherentClass')
ORDER = [
    'Regional', 'Compact', 'CompactGeometry',
    'MovingNegativeDisplacement', 'MovingNegativeClocks', 'MovingNegativeClass',
    'MovingPositiveDisplacement', 'MovingPositiveClocks', 'MovingPositiveClass',
    'MovingRegional', 'MovingInstalled', 'MovingRetracts', 'MovingPreglue',
    'MovingApplication', 'Choices', 'Paper', 'MovingChoicesInstalled',
    'CommonNeck', 'NativeRecovery',
]
IMPORT = re.compile(r'^(public import|import all|import) (\S+)\s*$')
HEAD = re.compile(
    r'^(?:@\[[^\n]*\]\s*)?'
    r'(?:(?:local|private|protected|noncomputable|public)\s+)*'
    r'(def|abbrev|theorem|lemma|structure|inductive|class|axiom|instance)'
    r'\s+([A-Za-z_][A-Za-z0-9_\'.]*)?'
)


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def code_without_comments_or_strings(text: str) -> str:
    """Preserve line positions while removing Lean nested comments/string text."""
    out = list(text)
    i, depth = 0, 0
    in_string = False
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                out[i:i+2] = [' ', ' ']
                depth += 1
                i += 2
            elif text.startswith('-/', i):
                out[i:i+2] = [' ', ' ']
                depth -= 1
                i += 2
            else:
                if text[i] != '\n':
                    out[i] = ' '
                i += 1
        elif in_string:
            if text[i] == '\\':
                out[i] = ' '
                if i + 1 < len(text) and text[i + 1] != '\n':
                    out[i + 1] = ' '
                i += 2
            else:
                if text[i] == '"':
                    in_string = False
                if text[i] != '\n':
                    out[i] = ' '
                i += 1
        elif text.startswith('/-', i):
            out[i:i+2] = [' ', ' ']
            depth = 1
            i += 2
        elif text.startswith('--', i):
            while i < len(text) and text[i] != '\n':
                out[i] = ' '
                i += 1
        elif text[i] == '"':
            out[i] = ' '
            in_string = True
            i += 1
        else:
            i += 1
    assert depth == 0 and not in_string
    return ''.join(out)


def heads(text: str):
    named, anonymous = [], []
    raw_lines = text.splitlines()
    code_lines = code_without_comments_or_strings(text).splitlines()
    for line_number, (line, code) in enumerate(zip(raw_lines, code_lines, strict=True), 1):
        match = HEAD.match(code)
        if match is None:
            continue
        kind, name = match.groups()
        item = {'kind': kind, 'name': name, 'line': line, 'line_number': line_number}
        if name is None:
            assert kind == 'instance', line
            anonymous.append(item)
        else:
            item['namespace_qualified_authored_spelling'] = PREFIX + name
            named.append(item)
    return named, anonymous


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=Path('.'),
                        help='Any directory inside the repository (default: current directory)')
    parser.add_argument('--source-commit', default=DEFAULT_SOURCE_COMMIT,
                        help='Immutable modular-source checkpoint (default: be2ed990)')
    parser.add_argument('--output-dir', type=Path, required=True,
                        help='Directory for reproduced Implementation.lean and mapping.json')
    args = parser.parse_args()
    repo = Path(subprocess.check_output(
        ['git', '-C', str(args.repo), 'rev-parse', '--show-toplevel'], text=True).strip())
    source_commit = subprocess.check_output(
        ['git', 'rev-parse', '--verify', '--end-of-options', args.source_commit + '^{commit}'],
        cwd=repo, text=True).strip()
    assert re.fullmatch(r'[0-9a-f]{40}', source_commit), source_commit
    out = args.output_dir.resolve()
    assert out != (repo / SOURCE_RELATIVE).resolve(), 'Use a separate reproduction output directory'
    assert len(ORDER) == 19 and len(set(ORDER)) == 19
    tree_paths = subprocess.check_output(
        ['git', 'ls-tree', '-r', '--name-only', source_commit, '--', str(SOURCE_RELATIVE)],
        cwd=repo, text=True).splitlines()
    all_names = {Path(p).stem for p in tree_paths
                 if Path(p).suffix == '.lean' and Path(p).stem != 'Audit'}
    assert all_names == set(ORDER), (all_names - set(ORDER), set(ORDER) - all_names)
    imported, import_seen = [], set()
    modules = []
    done = set()
    original_heads = []
    original_anonymous = []
    for name in ORDER:
        relative = SOURCE_RELATIVE / (name + '.lean')
        source_object = source_commit + ':' + relative.as_posix()
        raw = subprocess.check_output(['git', 'show', source_object], cwd=repo)
        text = raw.decode('utf-8')
        lines = text.splitlines(keepends=True)
        assert lines[0].strip() == 'module'
        i = 1
        ext, own = [], []
        while i < len(lines):
            line = lines[i].strip()
            if line == '':
                i += 1
                continue
            match = IMPORT.fullmatch(line)
            if match is None:
                break
            mode, target = match.groups()
            if target.startswith(PREFIX):
                target_short = target[len(PREFIX):]
                assert target_short in done, (name, target_short)
                own.append({'mode': mode, 'module': target})
            else:
                item = (mode, target)
                ext.append({'mode': mode, 'module': target})
                if item not in import_seen:
                    import_seen.add(item)
                    imported.append(item)
            i += 1
        body = ''.join(lines[i:]).encode('utf-8')
        assert body.count(b'@[expose] public noncomputable section') == 1, name
        assert not re.search(rb'^\s*private\s+(def|theorem|lemma|abbrev)', body, re.M), name
        nheads, anonymous = heads(body.decode('utf-8'))
        for item in nheads:
            original_heads.append({**item, 'original_module': PREFIX + name})
        for item in anonymous:
            original_anonymous.append({**item, 'original_module': PREFIX + name})
        modules.append({
            'name': name, 'source_module': PREFIX + name,
            'source_git_object': source_object, 'source_relative_path': relative.as_posix(),
            'source_sha256': sha(raw), 'body_sha256': sha(body),
            'body_first_source_line': i + 1,
            'original_header_sha256': sha(''.join(lines[:i]).encode('utf-8')),
            'external_imports': ext, 'removed_owned_imports': own,
            'section': 'Original_' + name,
            'authored_named_heads': nheads, 'anonymous_local_instances': anonymous,
            '_body': body,
        })
        done.add(name)
    header = 'module\n\n' + ''.join(f'{mode} {target}\n' for mode, target in imported)
    header += '\n/-! One owned implementation; original proof bodies retain separate scopes. -/\n\n'
    result = bytearray(header.encode('utf-8'))
    for m in modules:
        prefix = (f"/- Original module: {m['source_module']}\n"
                  f"   Source SHA256: {m['source_sha256']} -/\n"
                  f"section {m['section']}\n\n").encode('utf-8')
        result.extend(prefix)
        m['candidate_body_start_byte'] = len(result)
        result.extend(m.pop('_body'))
        m['candidate_body_end_byte'] = len(result)
        suffix = (f"\nend -- original exposed noncomputable section of {m['name']}\n"
                  f"end {m['section']}\n\n").encode('utf-8')
        result.extend(suffix)
    result = bytes(result)
    named, anonymous = heads(result.decode('utf-8'))
    norm = lambda rows: [(r['kind'], r['name'], r['line']) for r in rows]
    assert norm(original_heads) == norm(named)
    assert norm(original_anonymous) == norm(anonymous)
    for m in modules:
        block = result[m['candidate_body_start_byte']:m['candidate_body_end_byte']]
        assert sha(block) == m['body_sha256']
    out.mkdir(parents=True, exist_ok=True)
    candidate = out / 'Implementation.lean'
    candidate.write_bytes(result)
    generator = Path(__file__).resolve()
    report = {
        'schema': 'jain-9b02-consolidated-owned-candidate/v1',
        'status': 'uncompiled reproduction from immutable Git blobs; repository implementation untouched',
        'source_commit': source_commit,
        'source_origin': 'git show of immutable source_commit; no modular worktree files read',
        'generator_path': str(generator.relative_to(repo)) if generator.is_relative_to(repo)
            else str(generator),
        'generator_sha256': sha(Path(__file__).read_bytes()),
        'candidate_path': str(candidate), 'candidate_sha256': sha(result),
        'candidate_bytes': len(result), 'candidate_lines': len(result.splitlines()),
        'module_count': len(modules), 'modules_in_topological_order': modules,
        'merged_imports_in_first_occurrence_order': [{'mode': a, 'module': b} for a,b in imported],
        'unique_external_import_modules': len({b for _,b in imported}),
        'static_named_authored_head_count': len(named),
        'static_anonymous_instance_count': len(anonymous),
        'static_named_authored_heads_equal': norm(original_heads) == norm(named),
        'static_anonymous_instance_syntax_equal': norm(original_anonymous) == norm(anonymous),
        'candidate_named_authored_heads': named,
        'original_named_authored_heads': original_heads,
        'body_byte_preservation_checked': True,
        'known_semantic_layout_differences': [
            'Each original file boundary becomes two explicit section closures.',
            'Union of external imports is globally visible from the first body.',
            'Explicitly named public declarations retain names; owner module changes.',
            'Anonymous/generated declaration names may change under the new module.',
            'Existing exhaustive audit owner map must change only upon adoption.',
        ],
        'acceptance': 'Static text provenance only; no Lean elaboration, type identity, axiom acceptance, or performance claim.',
    }
    (out / 'mapping.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({k:report[k] for k in ['candidate_path','candidate_sha256','candidate_lines','module_count','unique_external_import_modules','static_named_authored_head_count','static_anonymous_instance_count','static_named_authored_heads_equal','body_byte_preservation_checked']},indent=2))


if __name__ == '__main__':
    main()
