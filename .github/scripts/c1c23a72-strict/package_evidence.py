"""Preserve complete new-target evidence and inherited boundaries, including failures."""
import json
import os
import pathlib
import shutil

from ci_common import BASE, BUILD, SPEC, SOURCE_HEAD, BINARY_SHA, REPO, SCRIPTS, sha, write_json


def main():
    out = pathlib.Path(os.environ['GITHUB_WORKSPACE']) / 'strict-evidence'
    out.mkdir(exist_ok=True)
    for name in ('relative-homotopy-acceptance-candidate.json', 'current-closure.json',
                 'transitive-source-replay-policy.json', 'replay-status.json', 'ci-prepare.json',
                 'ci-cache-pin.json', 'ci-console.log', 'audit-summary.json', 'checkpoint-adoption.json',
                 'exact-import-closure.json', 'exact-import-parser.log', 'disk-preflight.json',
                 'primary-replay-status.json', 'independent-root-diagnostics.json'):
        path = BUILD / name
        if path.is_file():
            shutil.copyfile(path, out / name)
    for name in ('receipts', 'logs', 'ci-bootstrap'):
        path = BUILD / name
        if path.is_dir():
            shutil.copytree(path, out / name, dirs_exist_ok=True)
    if (BUILD / 'contract-probe').is_dir():
        shutil.copytree(BUILD / 'contract-probe', out / 'contract-probe', dirs_exist_ok=True)
    for module in SPEC['targets'] + SPEC['strict_dependencies']:
        for suffix in ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig'):
            relative = module.replace('.', '/') + suffix
            path = REPO / '.lake/build/lib/lean' / relative
            if path.is_file():
                target = out / 'fresh-artifacts' / relative
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, target)
    for path in SCRIPTS.iterdir():
        if path.is_file() and path.suffix in ('.py', '.json', '.txt', '.lean'):
            target = out / 'helpers' / path.name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, target)
    workflow = SCRIPTS.parents[1] / 'workflows/c1c23a72-strict-validation.yml'
    shutil.copyfile(workflow, out / 'helpers/workflow.yml')
    source = REPO if REPO.is_dir() else pathlib.Path(os.environ['GITHUB_WORKSPACE']) / 'proof'
    for relative in set(SPEC['files']) | set(SPEC['strict_dependency_sources']) | set(SPEC['configuration_files']):
        path = source / relative
        if path.is_file():
            target = out / 'proof-source' / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, target)
    root_candidate = (out / 'relative-homotopy-acceptance-candidate.json').is_file()
    probe_receipt = out / 'contract-probe/receipt.json'
    probe_passed = probe_receipt.is_file() and json.loads(probe_receipt.read_text()).get('passed') is True
    inventory = {str(p.relative_to(out)): {'bytes': p.stat().st_size, 'sha256': sha(p)}
                 for p in out.rglob('*') if p.is_file()}
    write_json(out / 'manifest.json', {
        'schema': 'jain-c1c23a72-strict-evidence/v1', 'source_commit': SOURCE_HEAD,
        'helper_head': os.environ['GITHUB_SHA'], 'compiler_sha256': BINARY_SHA,
        'run_id': os.environ['GITHUB_RUN_ID'], 'run_attempt': os.environ['GITHUB_RUN_ATTEMPT'],
        'candidate_complete': root_candidate and probe_passed,
        'owned_root_candidate_complete': root_candidate, 'consumer_probe_passed': probe_passed,
        'files': inventory,
        'scope': 'Exact new source/artifact/receipt/log evidence and inherited dependency receipts. '
                 'External caches remain an inherited foundation. Independent source/provider/receipt review is required.'})
    print(json.dumps({'evidence_files': len(inventory),
                      'candidate_complete': root_candidate and probe_passed, 'consumer_probe_passed': probe_passed}))


if __name__ == '__main__':
    main()
