#!/usr/bin/env python3
"""Run the isolated pinned-standard-library codec diagnostic.

This never imports project mathematics and never grants proof acceptance.
The separate common strict project plan and complete Audit remain mandatory.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import resource
import shutil
import subprocess
import time

if not __debug__:
    raise RuntimeError('Diagnostic verification requires assertions')

AUDIT_SHA = '5168729ebc21dc6e8fc8e8ce9909b48a363814b5ce200902985a341c91d7054f'
COMPILER_SHA = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
SHARED_SHA = 'e2c403b411497bbc325d0a26bf57ba0132271750bf6d84e32cd61a9db4777252'
ARCHIVE_SHA = '2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb'
ARCHIVE_BYTES = 607649028
SCHEMA = 'relative-universal-kernel-expr-dag-metadata-free-v1'
SUMMARY_PREFIX = 'RELATIVE_UNIVERSAL_CODEC_CHECK_SUMMARY '
DOCS = Path('docs/validation/relative-universal-f0de/codec-check')
WORKFLOW = Path('.github/workflows/relative-universal-codec-check-f0de.yml')

def digest(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()

def strict_object(items):
    result = {}
    for key, value in items:
        if key in result:
            raise ValueError('Duplicate JSON object key: ' + key)
        result[key] = value
    return result

def parse_json(text):
    def reject_constant(value):
        raise ValueError('Non-finite JSON number: ' + value)
    return json.loads(text, object_pairs_hook=strict_object, parse_constant=reject_constant)

def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + '\n')

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--repo', type=Path, required=True)
    parser.add_argument('--toolchain', type=Path, required=True)
    parser.add_argument('--archive', type=Path, required=True)
    parser.add_argument('--state', type=Path, required=True)
    args = parser.parse_args()
    repo, toolchain, state = args.repo.resolve(), args.toolchain.resolve(), args.state.resolve()
    assert repo.is_dir() and toolchain.is_dir()
    evidence = state / 'evidence'
    evidence.mkdir(parents=True, exist_ok=False)
    source = repo / DOCS / 'CodecCheck.lean'
    original = repo / DOCS / 'FrozenAuditV1.lean'
    manifest_path = repo / DOCS / 'source-manifest.json'
    manifest = parse_json(manifest_path.read_text())
    assert manifest['proof_acceptance'] is False
    assert manifest['frozen_audit_sha256'] == AUDIT_SHA == digest(original)
    assert digest(source) == manifest['codec_source_sha256']
    raw = original.read_bytes()
    start = raw.index(b'open Lean Elab Command\n')
    end = raw.index(b'-- This preceding command', start)
    helper = raw[start:end]
    prelude = b'module\n\nimport Lean\n\n'
    assert source.read_bytes().startswith(prelude + helper)
    assert hashlib.sha256(helper).hexdigest() == manifest['helper_sha256']
    assert len(helper) == manifest['helper_bytes']
    imports = re.findall(r'^\s*(?:public\s+)?import\s+([^\n]+)', source.read_text(), re.M)
    assert imports == ['Lean'], imports
    assert (repo / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.36.0'
    assert args.archive.stat().st_size == ARCHIVE_BYTES
    assert digest(args.archive) == ARCHIVE_SHA
    compiler = toolchain / 'bin/lean'
    shared = toolchain / 'lib/lean/libleanshared.so'
    assert digest(compiler) == COMPILER_SHA
    assert digest(shared) == SHARED_SHA
    assert platform.system() == 'Linux' and platform.machine() == 'x86_64'
    head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=repo, text=True).strip()
    assert head == os.environ['GITHUB_SHA']
    tracked = [DOCS / name for name in ('CodecCheck.lean', 'FrozenAuditV1.lean',
                                      'source-manifest.json', 'verify_codec_diagnostic.py')]
    tracked += [WORKFLOW, Path('lean-toolchain')]
    before = {str(path): digest(repo / path) for path in tracked}
    for path in tracked:
        destination = evidence / 'source' / path
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(repo / path, destination)
    work = state / 'isolated-standard-library-check'
    work.mkdir(exist_ok=False)
    shutil.copyfile(source, work / 'CodecCheck.lean')
    env = os.environ.copy()
    for key in ('LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT', 'LEAN_TOOLCHAIN'):
        env.pop(key, None)
    env['LEAN_PATH'] = str(toolchain / 'lib/lean')
    env['PATH'] = str(toolchain / 'bin') + os.pathsep + env.get('PATH', '')
    prefix = subprocess.check_output([str(compiler), '--print-prefix'], env=env, text=True).strip()
    assert Path(prefix).resolve() == toolchain
    version = subprocess.check_output([str(compiler), '--version'], env=env, text=True).strip()
    command = [str(compiler), '-DwarningAsError=true', '-j1', '-M2000',
               '-o', str(evidence / 'CodecCheck.olean'), '-i', str(evidence / 'CodecCheck.ilean'),
               'CodecCheck.lean']
    log = evidence / 'codec-compiler.log'
    started = time.monotonic()
    timed_out = False
    with log.open('wb') as stream:
        process = subprocess.Popen(command, cwd=work, env=env, stdout=stream, stderr=subprocess.STDOUT)
        try:
            code = process.wait(timeout=360)
        except subprocess.TimeoutExpired:
            timed_out = True
            process.kill()
            code = process.wait(timeout=30)
    summaries = []
    with log.open(encoding='utf-8', errors='strict') as stream:
        for line in stream:
            if line.startswith(SUMMARY_PREFIX):
                summaries.append(parse_json(line[len(SUMMARY_PREFIX):]))
    unchanged = before == {str(path): digest(repo / path) for path in tracked}
    compiled_source_unchanged = digest(work / 'CodecCheck.lean') == manifest['codec_source_sha256']
    outputs_present = all((evidence / name).is_file() for name in ('CodecCheck.olean', 'CodecCheck.ilean'))
    valid_summary = len(summaries) == 1
    if valid_summary:
        summary = summaries[0]
        valid_summary = (summary.get('codec_check_passed') is True and
                         summary.get('proof_acceptance') is False and
                         summary.get('schema') == SCHEMA and
                         summary.get('successful_fixtures') == manifest['expected_successful_fixtures'] and
                         summary.get('rejected_fixtures') == manifest['expected_rejected_fixtures'])
    passed = (code == 0 and not timed_out and unchanged and compiled_source_unchanged
              and outputs_present and valid_summary)
    files = {}
    for path in sorted(evidence.rglob('*')):
        if path.is_file():
            files[str(path.relative_to(evidence))] = {'bytes': path.stat().st_size,
                                                     'sha256': digest(path)}
    report = {'schema': 'relative-universal-codec-diagnostic-v1', 'proof_acceptance': False,
              'scope': 'Pinned standard-library helper diagnostics only; no project/Floer imports or mathematical acceptance.',
              'codec_check_passed': passed, 'source_commit': head,
              'producer': {key: os.environ.get(key) for key in
                           ('GITHUB_REPOSITORY', 'GITHUB_RUN_ID', 'GITHUB_RUN_ATTEMPT',
                            'GITHUB_SHA', 'GITHUB_WORKFLOW_REF')},
              'command': command, 'compiler_version': version,
              'compiler_sha256': COMPILER_SHA, 'liblean_sha256': SHARED_SHA,
              'toolchain_archive_bytes': ARCHIVE_BYTES, 'toolchain_archive_sha256': ARCHIVE_SHA,
              'exit_code': code, 'timed_out': timed_out,
              'elapsed_seconds': time.monotonic() - started,
              'child_max_rss_kib': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
              'source_inputs_unchanged': unchanged, 'compiled_source_unchanged': compiled_source_unchanged,
              'mandatory_outputs_present': outputs_present, 'source_hashes': before,
              'terminal_summaries': summaries, 'valid_terminal_summary': valid_summary,
              'files': files}
    write(evidence / 'result.json', report)
    print(json.dumps({'codec_check_passed': passed, 'proof_acceptance': False,
                      'source_commit': head, 'exit_code': code,
                      'elapsed_seconds': report['elapsed_seconds'],
                      'child_max_rss_kib': report['child_max_rss_kib'],
                      'result_sha256': digest(evidence / 'result.json')}, sort_keys=True), flush=True)
    return 0 if passed else 1

if __name__ == '__main__':
    raise SystemExit(main())
