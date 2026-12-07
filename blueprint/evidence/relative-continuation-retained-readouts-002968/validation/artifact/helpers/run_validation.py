"""Validate the entire inherited closure, then compile only the five owned roots.

The original builder's compiler/receipt/source-replay implementation is retained.
This focused driver has no dependency compiler fallback: all 2226 project
prerequisites and every external cache entry must validate before any owned
compiler starts. Independent owned roots may still report diagnostics after a
failure; failed or blocked roots never produce an acceptance candidate.
"""
import json
import os
from pathlib import Path
import sys
import time
import traceback

from ci_common import (BASE, BUILD, METADATA, REPO, SPEC, SOURCE_HEAD, BINARY_SHA,
                       canonical_sha, guard, require, sha, write_json)


def original_identity():
    pin = SPEC['original_provider']
    provider = json.loads((METADATA / 'provider.json').read_text())
    run = json.loads((METADATA / 'provider-run.json').read_text())
    inventory = json.loads((METADATA / 'inventory.json').read_text())
    archive = json.loads((METADATA / 'archive.json').read_text())
    require(sha(METADATA / 'inventory.json') == SPEC['checkpoint']['inventory_sha256'],
            'Authenticated original checkpoint inventory changed')
    require(provider['name'] == pin['artifact_name']
            and run['repository']['id'] == pin['repository_id']
            and run['repository']['full_name'] == pin['repository']
            and run['path'] == pin['workflow_path']
            and run['event'] == pin['event']
            and run['head_branch'] == pin['head_branch']
            and run['head_sha'] == pin['provider_head_sha']
            and run['run_attempt'] == pin['run_attempt'],
            'Original provider identity is inconsistent')
    producer = inventory['export']
    require(producer['run_id'] == str(pin['run_id'])
            and producer['run_attempt'] == str(pin['run_attempt'])
            and producer['head_sha'] == pin['provider_head_sha']
            and producer['workflow_commit'] == producer['workflow_sha'] == pin['workflow_sha']
            and inventory['repository'] == pin['repository']
            and inventory['logical_base'] == str(BASE)
            and inventory['producer_marker'] == archive['producer_marker'] == SPEC['restore_marker']
            and json.loads((BUILD / 'ci-cache-pin.json').read_text()) == SPEC['restore_marker'],
            'Original provider head, executed workflow, proof source, or raw receipt paths differ')
    return inventory


def topological_order(nodes):
    seen, active, order = set(), set(), []

    def visit(module):
        if module not in nodes or module in seen:
            return
        require(module not in active, 'Source import cycle: ' + module)
        active.add(module)
        for dependency in nodes[module]['imports']:
            visit(dependency)
        active.remove(module)
        seen.add(module)
        order.append(module)

    for module in nodes:
        visit(module)
    return order


def verified_prerequisites(builder, nodes, inventory, label):
    owned = set(SPEC['targets'])
    prerequisites = {m: n for m, n in nodes.items() if n['root'] == REPO and m not in owned}
    require(len(prerequisites) == SPEC['prerequisite_count'],
            'Unexpected number of project prerequisites')
    projection = {m: {'source_sha256': sha(n['source']),
                      'receipt_sha256': sha(builder.RECEIPTS / (m + '.json'))}
                  for m, n in prerequisites.items()}
    require(canonical_sha(projection) == SPEC['prerequisite_source_receipt_sha256'],
            'Current prerequisite source/raw-receipt set differs from authenticated PR77 evidence')
    verified, rows, external = set(), {}, {}
    for module in topological_order(nodes):
        if module in owned:
            continue
        node = nodes[module]
        require(all(d not in nodes or d in verified for d in node['imports']),
                'Prerequisite depends on an unverified or owned module: ' + module)
        if node['root'] != REPO:
            require(builder.pinned_external(module, node),
                    'Exact pinned external artifacts do not validate: ' + module)
            external[module] = {'source_sha256': sha(node['source']),
                                'artifacts': {str(p): sha(p) for p in builder.outputs(node['output'])}}
        else:
            require(builder.local_receipt_current(module, node, False),
                    'Authenticated prerequisite receipt is not current: ' + module)
            receipt = builder.RECEIPTS / (module + '.json')
            log = builder.LOGS / (module + '.log')
            raw = json.loads(receipt.read_text())
            require(raw['module'] == module and raw.get('all_six_artifacts') is True,
                    'Original prerequisite module or six-output receipt differs: ' + module)
            paths = [receipt, log, *builder.outputs(node['output'])]
            rows[module] = {'source_sha256': projection[module]['source_sha256'], 'files': {}}
            for path in paths:
                require(path.is_file() and not path.is_symlink(),
                        'Inherited evidence must remain an owned regular file: ' + str(path))
                relative = str(path.relative_to(BASE))
                observed = {'bytes': path.stat().st_size, 'sha256': sha(path)}
                require(inventory['files'].get(relative) == observed,
                        'Prerequisite evidence differs from the original authenticated archive: ' + relative)
                rows[module]['files'][relative] = observed
        verified.add(module)
    report = {
        'schema': 'relative-readout-focused-prerequisites/v1',
        'proof_source_commit': SOURCE_HEAD,
        'compiler_sha256': BINARY_SHA,
        'project_count': len(rows),
        'external_count': len(external),
        'project_source_receipt_sha256': canonical_sha(projection),
        'project_evidence': rows,
        'external_evidence': external,
        'scope': 'Every non-owned project module passed the unchanged recursive source/recipe/input/output/log receipt gates against the original authenticated checkpoint. External proofs remain the pinned official-cache foundation.',
    }
    write_json(BUILD / ('focused-prerequisites-' + label + '.json'), report)
    return canonical_sha(report)


def main():
    guard()
    started = time.time()
    status = {
        'schema': 'relative-readout-focused-status/v1',
        'source_commit': SOURCE_HEAD,
        'run_id': os.environ['GITHUB_RUN_ID'],
        'run_attempt': os.environ['GITHUB_RUN_ATTEMPT'],
        'workflow_commit': os.environ['GITHUB_SHA'],
        'workflow_sha': os.environ['CONSERVATION_CI_WORKFLOW_SHA'],
        'started_unix': started,
        'candidate_complete': False,
        'targets': {m: {'status': 'pending'} for m in SPEC['targets']},
    }
    write_json(BUILD / 'focused-status.json', status)
    try:
        inventory = original_identity()
        sys.path.insert(0, str(BUILD))
        import lean_build as B
        nodes = B.closure(SPEC['targets'])
        require(all(m in nodes and nodes[m]['root'] == REPO for m in SPEC['targets']),
                'Owned roots must all belong to the exact proof checkout')
        B.configure_source_replay(nodes)
        from verify_imports import verify_exact_imports
        verify_exact_imports(B, nodes)
        write_json(BUILD / 'current-closure.json', {
            m: {k: str(v) if isinstance(v, Path) else v for k, v in n.items()}
            for m, n in nodes.items()})
        # Delete every owned output and current receipt before any compiler call.
        # The authenticated archive is never allowed to discharge an owned root.
        for module in SPEC['targets']:
            B.archive_receipt(module)
            receipt = B.RECEIPTS / (module + '.json')
            if receipt.exists():
                receipt.unlink()
            for path in B.outputs(nodes[module]['output']):
                if path.exists() or path.is_symlink():
                    path.unlink()
        before = verified_prerequisites(B, nodes, inventory, 'before')
        status['prerequisites_verified_sha256'] = before
        write_json(BUILD / 'focused-status.json', status)
        owned = set(SPEC['targets'])
        successes = set()
        order = [m for m in topological_order(nodes) if m in owned]
        require(set(order) == owned and len(order) == 5,
                'Focused compiler queue differs from the five-root manifest')
        status['compile_order'] = order
        for module in order:
            guard()
            blocked = [d for d in nodes[module]['imports'] if d in owned and d not in successes]
            if blocked:
                status['targets'][module] = {'status': 'blocked', 'failed_or_blocked_dependencies': blocked}
                write_json(BUILD / 'focused-status.json', status)
                print('FOCUSED_BLOCKED ' + module + ': ' + ', '.join(blocked), flush=True)
                continue
            for dependency in nodes[module]['imports']:
                if dependency not in nodes:
                    continue
                node = nodes[dependency]
                valid = (B.pinned_external(dependency, node) if node['root'] != REPO
                         else B.local_receipt_current(dependency, node, dependency in owned))
                require(valid, 'Direct import became invalid before compiling ' + module + ': ' + dependency)
            require(B.memory_available_mib() >= B.module_memory_mib(module) + 2048,
                    'Insufficient memory for the unchanged isolated owned-root compiler recipe')
            status['targets'][module] = {'status': 'running', 'started_unix': time.time()}
            write_json(BUILD / 'focused-status.json', status)
            print('FOCUSED_STRICT_START ' + module, flush=True)
            # This is the only project-proof compiler call in this driver.
            # No scheduler is invoked and no prerequisite is offered for compilation.
            ok, diagnostic = B.build_one(module, nodes[module], True)
            receipt = B.RECEIPTS / (module + '.json')
            if ok:
                require(B.local_receipt_current(module, nodes[module], True),
                        'Owned strict receipt is not current: ' + module)
                data = json.loads(receipt.read_text())
                require(all(data['ciExecution'][k] == os.environ[k] for k in
                            ('GITHUB_RUN_ID', 'GITHUB_RUN_ATTEMPT', 'GITHUB_SHA', 'CONSERVATION_CI_WORKFLOW_SHA'))
                        and data['ciExecution']['started_unix_time'] >= started
                        and data['sourceReplay']['kind'] == 'fresh-compiler'
                        and data['sourceReplay']['strictInvocation'] is True,
                        'Owned receipt is not a fresh strict invocation in this exact run/attempt')
                successes.add(module)
            status['targets'][module].update(status='passed' if ok else 'failed', finished_unix=time.time())
            if receipt.is_file():
                status['targets'][module]['receipt_sha256'] = sha(receipt)
            write_json(BUILD / 'focused-status.json', status)
            print(('FOCUSED_STRICT_PASS ' if ok else 'FOCUSED_STRICT_FAIL ') + module, flush=True)
            if diagnostic:
                print(diagnostic, flush=True)
        after = verified_prerequisites(B, nodes, inventory, 'after')
        require(before == after, 'Inherited prerequisite evidence changed during owned-root validation')
        require(successes == owned, 'Some owned roots failed or were blocked; no acceptance candidate')
        replay = B.validate_source_replay_closure(nodes, owned)
        from audit_evidence import validate_log
        audits = []
        for audit_spec in SPEC['audits']:
            module = audit_spec['audit_module']
            log = B.LOGS / (module + '.log')
            receipt = json.loads((B.RECEIPTS / (module + '.json')).read_text())
            require(sha(log) == receipt['log_sha256'], 'Exhaustive audit log differs from its strict receipt')
            summary = validate_log(log.read_text(), audit_spec)
            summary['audit_module'] = module
            audits.append(summary)
        write_json(BUILD / 'audit-summary.json', audits)
        guard()
        candidate = {
            'schema': 'relative-readout-focused-candidate/v1',
            'status': 'strict-checks-complete-independent-review-required',
            'proof_source_commit': SOURCE_HEAD,
            'workflow_commit': os.environ['GITHUB_SHA'],
            'workflow_sha': os.environ['CONSERVATION_CI_WORKFLOW_SHA'],
            'run_id': os.environ['GITHUB_RUN_ID'],
            'run_attempt': os.environ['GITHUB_RUN_ATTEMPT'],
            'compiler_sha256': BINARY_SHA,
            'targets': SPEC['targets'],
            'owned_source_sha256': SPEC['files'],
            'original_provider': SPEC['original_provider'],
            'original_checkpoint': SPEC['checkpoint'],
            'prerequisite_report_sha256': sha(BUILD / 'focused-prerequisites-before.json'),
            'source_replay_validation': replay,
            'actual_origin_audit': audits,
            'audit_summary_sha256': sha(BUILD / 'audit-summary.json'),
            'target_receipts': {m: sha(B.RECEIPTS / (m + '.json')) for m in SPEC['targets']},
            'started_unix': started,
            'finished_unix': time.time(),
            'scope': 'All five manifest roots freshly strict; every prerequisite authenticated and recursively current; complete actual-origin audit, including private/generated declarations. Independent original-contract/evidence review remains mandatory; no blueprint status is changed.',
        }
        write_json(BUILD / 'focused-acceptance-candidate.json', candidate)
        status['candidate_complete'] = True
        return 0
    except Exception as error:
        status['error'] = str(error)
        traceback.print_exc()
        return 1
    finally:
        status['finished_unix'] = time.time()
        write_json(BUILD / 'focused-status.json', status)


if __name__ == '__main__':
    sys.exit(main())
