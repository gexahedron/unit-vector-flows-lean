#!/usr/bin/env python3
"""Restore exact baseline inputs/recorded outputs; no builder, Lean or remote writes."""
import argparse
import ast
import datetime
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True
BASELINE = '69d9305aca0788b8f61db395d952da19be64a2b2'
HELPER_SHA = '6670b17032ef09585df9544265dee5b0713edca1dd70dd2aa9121ffddab6e044'
MAX_BLOB = 32 * 1024 * 1024
MAX_TOTAL = 512 * 1024 * 1024

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--repository', type=Path, required=True)
    parser.add_argument('--helper', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--source-objects', type=Path, required=True)
    parser.add_argument('--source-receipt', type=Path, required=True)
    parser.add_argument('--extra-source-objects', type=Path, required=True)
    args = parser.parse_args()
    repo, helper, out = args.repository.resolve(), args.helper.resolve(), args.output.resolve()
    assert not out.exists() and not out.is_relative_to(repo)
    assert hashlib.sha256(helper.read_bytes()).hexdigest() == HELPER_SHA
    assert args.source_objects.is_dir() and args.extra_source_objects.is_dir()
    source_receipt_sha = hashlib.sha256(args.source_receipt.read_bytes()).hexdigest()
    assert source_receipt_sha == '6c92b40a08213176a90558fc63a1f06c86126b91b049c36a403714ce4e546d03'
    os.environ['GIT_ALTERNATE_OBJECT_DIRECTORIES'] = os.pathsep.join([str(args.source_objects.resolve()), str(args.extra_source_objects.resolve())])
    os.environ['GIT_NO_LAZY_FETCH'] = '1'
    os.environ['GIT_NO_REPLACE_OBJECTS'] = '1'
    os.environ['GIT_OPTIONAL_LOCKS'] = '0'
    out.mkdir(parents=True)
    spec = importlib.util.spec_from_file_location('reviewed_baseline_helpers', helper)
    module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
    def current_contract():
        data = module.read_json(repo / "blueprint/milestones.json")
        nodes = {node["id"]: node for node in data["nodes"]}
        assert len(nodes) == len(data["nodes"]) == 733
        assert sum(len(n["needs"]) for n in nodes.values()) == 1875
        counts = dict(module.Counter(n["status"] for n in nodes.values()))
        assert counts == {"proved": 612, "open": 109, "conditional": 12}
        target = nodes[module.TARGET]
        assert target["status"] == "open" and target["needs"] == module.NEEDS
        assert module.action_digest(target) == module.TARGET_DIGEST
        peer_states = {"generic-topology--compact-path-arcs": "proved",
                       "continuation-analysis--identity-face-regularity": "conditional",
                       "continuation-maps--breaking-preglue-closeness": "conditional"}
        assert all(nodes[name]["status"] == status for name, status in peer_states.items())
        audit = module.read_json(repo / ("blueprint/" + data["meta"]["sourceAudit"]))
        assert set(audit["activeContracts"]) == set(nodes)
        assert audit["activeContracts"][module.TARGET]["nodeSha256"] == module.TARGET_DIGEST
        assert len(audit["sourceSha256"]) == 3240
        return {"nodes": 733, "edges": 1875, "status_counts": counts,
                "target": target, "target_source_review": audit["activeContracts"][module.TARGET],
                "source_audit_sources": len(audit["sourceSha256"]),
                "peer_statuses": peer_states}
    def git(*argv, data=None):
        return subprocess.check_output(['git', '-C', str(repo), *argv], input=data)
    assert git('cat-file', '-t', BASELINE).strip() == b'commit'
    git('config', 'core.sparseCheckout', 'true')
    git('config', 'core.sparseCheckoutCone', 'false')
    (repo / '.git/info/sparse-checkout').write_text('/AGENTS.md\n')
    with (out / 'checkout.log').open('wb') as log:
        subprocess.run(['git', '-C', str(repo), 'checkout', '--detach', BASELINE],
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    assert git('rev-parse', 'HEAD').decode().strip() == BASELINE
    tree = module.tracked_tree(repo)
    assert [name for name in tree if name == 'AGENTS.md' or name.endswith('/AGENTS.md')] == ['AGENTS.md']
    function = next(node for node in ast.parse(helper.read_text()).body
                    if isinstance(node, ast.FunctionDef) and node.name == 'input_names')
    static = next(node.value for node in function.body if isinstance(node, ast.Assign)
                  and any(isinstance(target, ast.Name) and target.id == 'static' for target in node.targets))
    initial = []
    for node in static.elts:
        if isinstance(node, ast.Constant):
            assert isinstance(node.value, str); initial.append(node.value)
        else:
            assert isinstance(node, ast.Starred) and isinstance(node.value, ast.Name) and node.value.id == 'OUTPUTS'
            initial.extend(module.OUTPUTS)
    fetched = []
    def materialize(names, stage):
        names = sorted(set(names))
        for name in names:
            module.canonical(name)
            assert tree[name]['type'] == 'blob' and tree[name]['mode'] in ('100644', '100755')
        listing = git('rev-list', '--objects', '--no-object-names', '--missing=print', BASELINE).decode().splitlines()
        missing = {line[1:] for line in listing if line.startswith('?')}
        wanted = sorted({tree[name]['git_blob'] for name in names} & missing)
        with (out / (stage + '-protocol2-fetch.log')).open('wb') as log:
            for start in range(0, len(wanted), 128):
                batch = wanted[start:start + 128]
                print(stage, 'prefetch batch', start, min(start + 128, len(wanted)), '/', len(wanted), flush=True)
                fetch_env = os.environ.copy()
                fetch_env.pop('GIT_NO_LAZY_FETCH', None)
                fetch_env.pop('GIT_ALTERNATE_OBJECT_DIRECTORIES', None)
                fetch_repo = args.extra_source_objects.resolve().parent.parent
                subprocess.run(['git', '-C', str(fetch_repo), '-c', 'protocol.version=2', 'fetch',
                                '--no-tags', '--no-write-fetch-head', '--filter=blob:none', '--stdin', 'origin'],
                               input=('\n'.join(batch) + '\n').encode(), stdout=log,
                               stderr=subprocess.STDOUT, env=fetch_env, check=True)
        fetched.extend(wanted)
        total = 0
        with (out / (stage + '-exact-extraction.log')).open('wb') as log:
            proc = subprocess.Popen(['git', '-C', str(repo), 'cat-file', '--batch'], stdin=subprocess.PIPE,
                                    stdout=subprocess.PIPE, stderr=log)
            assert proc.stdin is not None and proc.stdout is not None
            for name in names:
                item = tree[name]
                proc.stdin.write((item['git_blob'] + '\n').encode()); proc.stdin.flush()
                oid, kind, raw_size = proc.stdout.readline().decode().strip().split()
                assert oid == item['git_blob'] and kind == 'blob'
                size = int(raw_size); total += size
                assert 0 <= size <= MAX_BLOB and total <= MAX_TOTAL
                path = repo / name; path.parent.mkdir(parents=True, exist_ok=True)
                temporary = path.with_name(path.name + '.ea06-input-tmp')
                assert not temporary.exists()
                digest = hashlib.sha1(b'blob ' + str(size).encode() + b'\0')
                with temporary.open('xb') as stream:
                    left = size
                    while left:
                        chunk = proc.stdout.read(min(65536, left)); assert chunk
                        stream.write(chunk); digest.update(chunk); left -= len(chunk)
                assert proc.stdout.read(1) == b'\n' and digest.hexdigest() == oid
                temporary.chmod(0o755 if item['mode'] == '100755' else 0o644)
                temporary.replace(path)
            proc.stdin.close(); assert proc.wait() == 0
        print(stage, 'materialized and Git-hash-checked', len(names), 'files', total, 'bytes', flush=True)
    materialize(initial, 'metadata')
    audit_name = 'blueprint/' + module.read_json(repo / 'blueprint/milestones.json')['meta']['sourceAudit']
    materialize([audit_name], 'source-audit')
    names = module.input_names(repo)
    materialize(names, 'complete-inputs')
    (repo / '.git/info/sparse-checkout').write_text(''.join('/' + name + '\n' for name in names))
    git('update-index', '--no-skip-worktree', '--stdin', data=('\n'.join(names) + '\n').encode())
    assert not git('status', '--porcelain', '--untracked-files=all')
    before = module.inventory(repo, names, tree)
    contract = current_contract()
    assert module.file_sha(repo / 'blueprint/build.py') == module.BUILDER_SHA
    module.write_json(out / 'baseline-inputs.json', {'baseline_commit': BASELINE, 'rows': before,
                       'file_count': len(before), 'bytes': sum(row['bytes'] for row in before)})
    prior = Path(__file__).parent / "historical-evidence/baseline-render-report.json"
    assert module.file_sha(prior) == "535ed95b6327889ff86648d44309263e1801332bb72ecfb5db6bbe82967b84f4"
    historical = module.read_json(prior)
    assert historical["baseline_commit"] == BASELINE
    assert historical["original_contract"] == contract
    assert module.file_sha(out / "baseline-inputs.json") == historical["input_inventory_sha256"]
    assert len(before) == historical["input_files"]
    assert sum(row["bytes"] for row in before) == historical["input_bytes"]
    before_rows = {row["path"]: row for row in historical["outputs_before"]}
    after_rows = {row["path"]: row for row in historical["outputs_after"]}
    reconstructed = []
    for name in module.OUTPUTS:
        data = (repo / name).read_bytes()
        assert hashlib.sha256(data).hexdigest() == before_rows[name]["sha256"]
        if name == "blueprint/index.html":
            comparison = historical["complete_output_comparisons"][name]
            old = comparison["old_generated"].encode()
            new = comparison["new_generated"].encode()
            assert data.count(old) == 1
            data = data.replace(old, new)
            assert module.compare_pages((repo / name).read_bytes(), data) == comparison
        assert len(data) == after_rows[name]["bytes"]
        assert hashlib.sha256(data).hexdigest() == after_rows[name]["sha256"]
        assert hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == after_rows[name]["git_blob"]
        destination = out / "historical-outputs" / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(data)
        reconstructed.append(after_rows[name])
    assert not git("status", "--porcelain", "--untracked-files=all")
    receipt = {"schema": "ea06-current-baseline-input-restoration-v1", "acceptance": "none",
               "baseline_commit": BASELINE, "prior_actual_baseline_report_sha256": module.file_sha(prior),
               "exact_input_inventory_sha256": module.file_sha(out / "baseline-inputs.json"),
               "input_files": len(before), "input_bytes": sum(row["bytes"] for row in before),
               "outputs_reconstructed_from_immutable_committed_bytes_and_recorded_timestamp": reconstructed,
               "restoration_driver_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               "unchanged_helper_sha256": HELPER_SHA,
               "source_object_restoration_receipt_sha256": source_receipt_sha,
               "new_builder_execution": False, "lean_or_cache_execution": False,
               "candidate_metadata_applied": False, "remote_writes": False,
               "historical_acceptance_not_reexecuted_or_relabelled": True}
    module.write_json(out / "restoration-receipt.json", receipt)
    print(json.dumps({"result": "exact-prior-baseline-inputs-and-outputs-restored", "files": len(before),
                      "receipt_sha256": module.file_sha(out / "restoration-receipt.json")}), flush=True)

if __name__ == "__main__":
    main()
