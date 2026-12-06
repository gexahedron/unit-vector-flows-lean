#!/usr/bin/env python3
"""One bounded isolated build. Complete CI evidence needs separate authenticated review."""
import json
import os
import re
import time

from ci_common import BASE, REPO, BUILD, SOURCE_HEAD, BINARY_SHA, SCRIPTS
from ci_common import guard, require, sha, write_json, check_sources, builder, source_dag, validate_ready


def audit_summary(path, targets):
    parsed = {'AXIOMS': [], 'ORIGIN': [], 'SUMMARY': []}
    for line in path.read_text().splitlines():
        m = re.search(r'NATIVE_BASE_ALL_STAGE_CONSERVATION_(AXIOMS|ORIGIN|SUMMARY) (\{.*\})', line)
        if m:
            parsed[m[1]].append(json.loads(m[2]))
    require(len(parsed['SUMMARY']) == 1, 'Missing or duplicate actual audit summary')
    summary, rows, origins = parsed['SUMMARY'][0], parsed['AXIOMS'], parsed['ORIGIN']
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    require(summary['origins'] == 10 and summary['required_public'] == 35, 'Wrong audit scope')
    require(len(origins) == 10 and {r['module'] for r in origins} == set(targets[:-1]), 'Wrong actual audit origins')
    require({r['module'] for r in rows} == set(targets[:-1]), 'Omitted actual declaration origin')
    require(len({r['name'] for r in rows}) == len(rows) == summary['declarations'], 'Duplicate or missing declarations')
    require(sum(r['private'] for r in rows) == summary['private'], 'Wrong private declaration count')
    require(sum(r['required_public'] for r in rows) == 35, 'Wrong required public-head count')
    require(set(summary['distinct_axioms']) == {a for r in rows for a in r['axioms']} <= allowed,
            'Unexpected recursive axioms')
    for origin in origins:
        belonging = [r for r in rows if r['module'] == origin['module']]
        require(len(belonging) == origin['declarations']
                and sum(r['private'] for r in belonging) == origin['private']
                and sum(r['required_public'] for r in belonging) == origin['required_public'], 'Origin count mismatch')
    return parsed


def main():
    guard()
    spec = check_sources()
    bootstrap = json.loads((BUILD / 'ci-bootstrap/provenance.json').read_text())
    require(bootstrap.get('status') == 'ready' and bootstrap.get('all_six_external_parts') is True,
            'Pinned external bootstrap incomplete')
    b = builder()
    targets = spec['targets']
    require(len(targets) == len(set(targets)) == 11, 'Expected eleven exact strict targets')
    nodes = b.closure(targets)
    affected = b.configure_source_replay(nodes)
    request = json.loads((SCRIPTS / 'export-request.json').read_text())
    require(affected == set(request['excluded_forced_local_modules']) and len(affected) == 14,
            'Unexpected forced source-replay closure')
    dag = source_dag(b, nodes)
    write_json(BUILD / 'full-source-dag-before.json', dag)
    pin = {'schema': 'base-conservation-exact-source-cache/v1', 'source_commit': SOURCE_HEAD,
           'compiler_sha256': BINARY_SHA, 'source_dag_sha256': sha(BUILD / 'full-source-dag-before.json')}
    cache_pin = BUILD / 'ci-cache-pin.json'
    if cache_pin.exists():
        require(json.loads(cache_pin.read_text()) == pin, 'Restored cache epoch differs; no broad fallback is permitted')
    else:
        require(not list(b.RECEIPTS.glob('*.json')) and not list(b.BUILDROOTS[0].rglob('*.olean')),
                'Restored project progress has no exact-source cache marker')
    # Neither --strict nor direct-input equality forces a new invocation by itself.
    # Clear own11 and all14 affected outputs/receipts before this sole run.
    forced = set(targets) | affected
    removed = []
    for name in sorted(forced):
        for p in [b.RECEIPTS / (name + '.json'), b.LOGS / (name + '.log'), *b.outputs(nodes[name]['output'])]:
            if p.exists() or p.is_symlink():
                require(p.is_relative_to(BASE), 'Refuse cleanup outside this owned CI base')
                p.unlink()
                removed.append(str(p))
    started = time.time()
    record = {'schema': 'base-conservation-ci-build/v1', 'status': 'running',
              'source_commit': SOURCE_HEAD, 'implementation_digest': spec['implementation_digest'],
              'workflow_commit': os.environ['GITHUB_SHA'], 'run_id': os.environ['GITHUB_RUN_ID'],
              'run_attempt': os.environ['GITHUB_RUN_ATTEMPT'], 'started_unix_time': started,
              'targets': targets, 'forced_fresh': sorted(forced), 'affected14': sorted(affected),
              'removed_cached_forced_paths': removed, 'jobs': 3,
              'local_acceptance': False, 'source_dag_before_sha256': pin['source_dag_sha256']}
    write_json(cache_pin, pin)
    write_json(BUILD / 'ci-run.json', record)
    code = 1
    try:
        code = b.run(targets, 3, set(targets))
        require(code == 0, 'One or more CI compiler invocations failed; see exact module logs')
        check_sources()
        after = source_dag(b, nodes)
        write_json(BUILD / 'full-source-dag-after.json', after)
        require(after == dag, 'Source/configuration DAG changed during compilation')
        done = validate_ready(b, nodes)
        require(set(nodes) <= done, 'Current complete closure validation failed')
        replay = b.validate_source_replay_closure(nodes, targets)
        for name in sorted(forced):
            q = json.loads((b.RECEIPTS / (name + '.json')).read_text())
            ci = q.get('ciExecution', {})
            require(ci.get('GITHUB_RUN_ID') == os.environ['GITHUB_RUN_ID']
                    and ci.get('GITHUB_RUN_ATTEMPT') == os.environ['GITHUB_RUN_ATTEMPT']
                    and ci.get('started_unix_time', 0) >= started,
                    'A required fresh CI result came from an older run: ' + name)
        audit = audit_summary(b.LOGS / (targets[-1] + '.log'), targets)
        write_json(BUILD / 'ci-audit.json', audit)
        write_json(BUILD / 'ci-source-replay.json', replay)
        record.update(status='ci-strict-complete', fresh_strict_targets=11,
                      audit_summary=audit['SUMMARY'][0], source_replay_count=14)
        code = 0
    except Exception as error:
        record.update(status='incomplete', error=str(error))
        print(str(error), flush=True)
        code = 1
    finally:
        record.update(exit_code=code, finished_unix_time=time.time())
        write_json(BUILD / 'ci-run.json', record)
    return code


if __name__ == '__main__':
    raise SystemExit(main())
