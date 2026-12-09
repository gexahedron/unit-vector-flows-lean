"""Preserve source, controls, raw receipts, logs, and owned outputs on any outcome.

This collector never invokes Lean and never upgrades a failed or partial run.
It also works after an early preparation/bootstrap failure, retaining the exact
helper and available diagnostic files without claiming complete validation.
"""
import json
import os
from pathlib import Path
import shutil

from ci_common import (BASE, BUILD, METADATA, REPO, SPEC, SOURCE_HEAD, BINARY_SHA,
                       SCRIPTS, WORKFLOW_PATH, EVIDENCE, guard, require, sha, write_json)

PARTS = ('.olean', '.olean.private', '.olean.server', '.ir', '.ilean', '.ir.sig')


def copy_file(source, destination):
    if not source.is_file():
        return False
    require(not source.is_symlink(), 'Refusing linked evidence: ' + str(source))
    destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, destination)
    require(sha(source) == sha(destination), 'Evidence changed while copying: ' + str(source))
    return True


def main():
    guard(prepared=False)
    require(not EVIDENCE.exists(), 'Refusing to overwrite an earlier evidence package')
    EVIDENCE.mkdir(parents=True)
    candidates = [
        'focused-acceptance-candidate.json', 'focused-status.json', 'audit-summary.json',
        'focused-prerequisites-before.json', 'focused-prerequisites-after.json',
        'current-closure.json', 'transitive-source-replay-policy.json',
        'ci-prepare.json', 'ci-cache-pin.json', 'ci-console.log', 'disk-preflight.json',
        'checkpoint-adoption.json', 'exact-import-closure.json', 'exact-import-parser.log',
    ]
    for name in candidates:
        copy_file(BUILD / name, EVIDENCE / name)
    for name in ['receipts', 'logs', 'ci-bootstrap']:
        source = BUILD / name
        if source.is_dir():
            for path in source.rglob('*'):
                if path.is_file():
                    copy_file(path, EVIDENCE / name / path.relative_to(source))
    if METADATA.is_dir():
        for path in METADATA.iterdir():
            # The original ZIP/tar are independently provider-pinned; retain
            # their inventories/provider identities, not another gigabyte copy.
            if path.suffix in {'.json', '.log'}:
                copy_file(path, EVIDENCE / 'original-checkpoint' / path.name)
    for path in SCRIPTS.iterdir():
        if path.is_file() and path.suffix in {'.py', '.json', '.txt', '.lean'}:
            copy_file(path, EVIDENCE / 'helpers' / path.name)
    workflow = SCRIPTS.parents[2] / WORKFLOW_PATH
    require(copy_file(workflow, EVIDENCE / 'helpers' / 'workflow.yml'),
            'Exact workflow source is unavailable')
    proof = REPO if REPO.is_dir() else Path(os.environ['GITHUB_WORKSPACE']) / 'proof'
    for relative in list(SPEC['files']) + list(SPEC['configuration_files']) + [SPEC['contribution_manifest']['path']]:
        copy_file(proof / relative, EVIDENCE / 'proof-source' / relative)
    targets = {}
    for module in SPEC['targets']:
        stem = REPO / '.lake/build/lib/lean' / Path(*module.split('.'))
        copied = []
        for suffix in PARTS:
            source = Path(str(stem) + suffix)
            target = EVIDENCE / 'target-artifacts' / Path(*module.split('.'))
            if copy_file(source, Path(str(target) + suffix)):
                copied.append(suffix)
        receipt = BUILD / 'receipts' / (module + '.json')
        row = {'parts_exported': copied, 'receipt_present': receipt.is_file()}
        if receipt.is_file():
            data = json.loads(receipt.read_text())
            row.update(exit_code=data.get('exit_code'), stable=data.get('stable'),
                       strict=data.get('warningAsError'), receipt_sha256=sha(receipt),
                       current_run=data.get('ciExecution', {}).get('GITHUB_RUN_ID') == os.environ['GITHUB_RUN_ID'],
                       current_attempt=data.get('ciExecution', {}).get('GITHUB_RUN_ATTEMPT') == os.environ['GITHUB_RUN_ATTEMPT'])
        targets[module] = row
    complete = (EVIDENCE / 'focused-acceptance-candidate.json').is_file()
    if complete:
        require(all(row.get('exit_code') == 0 and row.get('stable') is True
                    and row.get('strict') is True and row.get('current_run') is True
                    and row.get('current_attempt') is True and row['parts_exported'] == list(PARTS)
                    for row in targets.values()),
                'Acceptance candidate lacks complete fresh strict owned outputs/receipts')
    write_json(EVIDENCE / 'bounded-summary.json', {
        'schema': 'relative-readout-focused-summary/v1',
        'proof_source_commit': SOURCE_HEAD,
        'run_id': os.environ['GITHUB_RUN_ID'], 'run_attempt': os.environ['GITHUB_RUN_ATTEMPT'],
        'candidate_complete': complete, 'independent_review_required': True,
        'targets': targets, 'scope': 'Failed/partial outputs are diagnostic only. This collector does not execute or accept any proof.',
    })
    inventory = {str(path.relative_to(EVIDENCE)): {'bytes': path.stat().st_size, 'sha256': sha(path)}
                 for path in EVIDENCE.rglob('*') if path.is_file()}
    write_json(EVIDENCE / 'manifest.json', {
        'schema': 'relative-readout-focused-evidence/v1',
        'source_commit': SOURCE_HEAD, 'compiler_sha256': BINARY_SHA,
        'run_id': os.environ['GITHUB_RUN_ID'], 'run_attempt': os.environ['GITHUB_RUN_ATTEMPT'],
        'workflow_commit': os.environ['GITHUB_SHA'],
        'workflow_sha': os.environ['CONSERVATION_CI_WORKFLOW_SHA'],
        'candidate_complete': complete, 'files': inventory,
        'scope': 'Exact controls/proof bytes, original authenticated checkpoint metadata, all available raw receipts/logs, exhaustive audit log if reached, and all available owned output parts. A missing candidate or failed root has no proof-acceptance credit.',
    })
    print(json.dumps({'candidate_complete': complete, 'files': len(inventory),
                      'bytes': sum(row['bytes'] for row in inventory.values()), 'evidence': str(EVIDENCE)}, sort_keys=True))


if __name__ == '__main__':
    main()
