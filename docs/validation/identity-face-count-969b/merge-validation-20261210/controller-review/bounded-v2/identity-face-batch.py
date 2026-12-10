#!/usr/bin/env python3
"""DRAFT: bounded cache-preserving PR262 round preparation and supervision.

Run only on the disposable Ubuntu24 runner after separate controller review.
All executed code is from the initial event checkout. Remote updates are data.
No source/metadata status acceptance or remote mutation is implemented.
"""
from __future__ import annotations

import argparse
import base64
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import time
import uuid

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('fixed_batch_rules', HERE / 'identity-face-batch-rules.py')
R = importlib.util.module_from_spec(spec); spec.loader.exec_module(R)
TOKEN_KEY = 'JAIN_PR262_BATCH_CHILD'


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + '.tmp')
    temporary.write_bytes(encoded(value)); temporary.replace(path)


def git(repo, *args, env=None):
    return subprocess.check_output(['git', '--no-optional-locks', '-c', 'core.fsmonitor=false',
                                    '-C', str(repo), *args], env=env or git_read_env(), timeout=180)


def git_read_env():
    env = dict(os.environ)
    if env.get('GH_TOKEN'):
        auth = base64.b64encode(('x-access-token:' + env['GH_TOKEN']).encode()).decode()
        env.update(GIT_CONFIG_COUNT='1', GIT_CONFIG_KEY_0='http.https://github.com/.extraheader',
                   GIT_CONFIG_VALUE_0='AUTHORIZATION: basic ' + auth, GIT_TERMINAL_PROMPT='0')
    for k in ['GIT_TRACE', 'GIT_TRACE_CURL', 'GIT_CURL_VERBOSE']: env.pop(k, None)
    return env


def api(endpoint):
    # There is deliberately no method parameter; every provider call is GET.
    b = subprocess.check_output(['gh', 'api', '--method', 'GET', endpoint], timeout=60)
    R.require(len(b) <= 2 * 1024**2, 'Provider JSON response exceeds bounded metadata size')
    return R.read_json(b)


def content(repository, commit, path):
    R.require(R.SHA1.fullmatch(commit) is not None, 'Full commit required for provider content read')
    obj = api('repos/' + repository + '/contents/' + path + '?ref=' + commit)
    R.require(obj.get('type') == 'file' and obj.get('encoding') == 'base64'
              and 0 <= obj.get('size', -1) <= 128 * 1024, 'Invalid bounded provider file')
    b = base64.b64decode(obj['content'], validate=False)
    R.require(len(b) == obj['size'] and R.blob(b) == obj['sha'], 'Provider Git blob/size differs')
    return b, obj['sha']


class GitStore:
    def __init__(self, repo, commit):
        self.repo, self.commit = repo, commit
        data = git(repo, 'ls-tree', '-r', '-z', commit)
        R.require(len(data) <= 32 * 1024**2, 'Git tree inventory too large')
        self.tree = {}
        for row in data.split(b'\0'):
            if not row: continue
            header, path = row.split(b'\t', 1)
            mode, kind, oid = header.decode().split()
            self.tree[path.decode()] = (mode, kind, oid)
        self.process = subprocess.Popen(['git', '-C', str(repo), 'cat-file', '--batch'],
                                         stdin=subprocess.PIPE, stdout=subprocess.PIPE, env=git_read_env())

    def read(self, path):
        mode, kind, oid = self.tree[path]
        R.require(mode in {'100644', '100755'} and kind == 'blob', 'Nonregular guarded source: ' + path)
        self.process.stdin.write((oid + '\n').encode()); self.process.stdin.flush()
        head = self.process.stdout.readline().decode().split()
        R.require(len(head) == 3 and head[0] == oid and head[1] == 'blob', 'Unexpected Git object')
        size = int(head[2]); R.require(size <= 4 * 1024**2, 'Guarded source blob too large')
        b = self.process.stdout.read(size)
        R.require(self.process.stdout.read(1) == b'\n' and R.blob(b) == oid, 'Git object bytes differ')
        return b

    def project_tree(self):
        return {p: list(v) for p, v in self.tree.items() if p.endswith('.lean') and
                (p == 'JainFirst.lean' or p.startswith('JainFirst/'))}

    def close(self):
        self.process.stdin.close(); self.process.stdout.close(); self.process.wait(timeout=10)


def baseline_closure(store, roots):
    pending, records, fringe = list(roots), {}, set()
    while pending:
        module = pending.pop()
        if module in records: continue
        R.require(len(records) < 12000, 'Initial project closure exceeds bound')
        path = module.replace('.', '/') + '.lean'
        b = store.read(path); names = R.imports(b.decode())
        records[module] = {'git_blob': R.blob(b), 'sha256': R.sha(b), 'imports': names}
        pending.extend(n for n in names if n.startswith('JainFirst.') and n not in records)
        fringe.update(n for n in names if not n.startswith('JainFirst.'))
    return records, sorted(fringe)


def marked_processes(token, proc=Path('/proc')):
    """Use inherited per-invocation marker, including children that detached."""
    found = []
    needle = (TOKEN_KEY + '=' + token).encode()
    for p in proc.iterdir():
        if not p.name.isdigit(): continue
        try:
            if needle in (p / 'environ').read_bytes().split(b'\0'):
                found.append(int(p.name))
        except (FileNotFoundError, PermissionError, ProcessLookupError):
            continue
    return found


def signal_marked(token, sig):
    # Pin the process first, then recheck its marker. Enumeration alone races
    # with a PID exit/reuse before pidfd_open.
    for pid in marked_processes(token):
        try:
            fd = os.pidfd_open(pid)
            try:
                try:
                    current = (Path('/proc') / str(pid) / 'environ').read_bytes().split(b'\0')
                except (FileNotFoundError, PermissionError, ProcessLookupError):
                    continue
                if (TOKEN_KEY + '=' + token).encode() not in current:
                    continue
                signal.pidfd_send_signal(fd, sig)
            finally: os.close(fd)
        except ProcessLookupError:
            pass


def supervised(command, cwd, env, log, seconds, token):
    R.require(seconds > 0, 'No remaining operation budget')
    log.parent.mkdir(parents=True, exist_ok=True)
    started = time.time()
    child_env = dict(env, **{TOKEN_KEY: token})
    with log.open('xb') as stream:
        child = subprocess.Popen(command, cwd=cwd, env=child_env, stdout=stream,
                                 stderr=subprocess.STDOUT, start_new_session=True)
        timed_out = False
        try:
            code = child.wait(timeout=seconds)
        except subprocess.TimeoutExpired:
            timed_out = True; code = 124
        leftover = marked_processes(token)
        if leftover and not timed_out:
            code = 125
        if timed_out or leftover:
            signal_marked(token, signal.SIGINT)
            end = time.time() + 30
            while time.time() < end and marked_processes(token):
                time.sleep(0.25)
            signal_marked(token, signal.SIGKILL)
            child.wait(timeout=10)
            # Reaping the direct child and short grace account for process exit.
            for _ in range(20):
                if not marked_processes(token): break
                time.sleep(0.1)
        remaining = marked_processes(token)
    return {'command': command, 'exit_code': code, 'timeout': timed_out,
            'orphan_cleanup_required': bool(leftover), 'remaining_marked_pids': remaining,
            'started_unix': started, 'finished_unix': time.time(), 'log_sha256': R.sha(log.read_bytes())}


class Batch:
    def __init__(self):
        self.root = Path(os.environ['GITHUB_WORKSPACE']).resolve()
        self.helper, self.source = self.root / 'helper', self.root / 'source'
        self.private, self.export = self.root / 'batch-private', self.root / 'batch-evidence'
        self.state_path = self.private / 'batch-state.json'
        self.policy = R.read_json((self.helper / 'ci/cache-transport/identity-face-batch-policy.json').read_bytes())
        R.validate_policy(self.policy)
        self.state = R.read_json(self.state_path.read_bytes()) if self.state_path.exists() else None

    def save(self):
        write(self.state_path, self.state); write(self.export / 'batch-state.json', self.state)

    def output(self, **values):
        with open(os.environ['GITHUB_OUTPUT'], 'a') as f:
            for k, v in values.items(): f.write(k + '=' + str(v).lower() + '\n')

    def remaining(self):
        return max(0, self.state['work_deadline_unix'] - time.time())

    def fixed(self):
        R.require(git(self.helper, 'rev-parse', 'HEAD').decode().strip() == self.state['initial_event_commit'],
                  'Initial executed helper checkout HEAD changed')
        for p, record in self.state['fixed_code'].items():
            R.require(R.sha((self.helper / p).read_bytes()) == record['sha256'], 'Executed helper code changed: ' + p)

    def idle(self):
        for token in self.state['tokens']:
            R.require(not marked_processes(token), 'Prior round still has a worker; no source switch or pack permitted')

    def fetch(self, commit):
        R.require(R.SHA1.fullmatch(commit) is not None, 'Only immutable source fetch allowed')
        env = dict(os.environ)
        # Credentials stay in the child environment, never command arguments or disk.
        auth = base64.b64encode(('x-access-token:' + os.environ['GH_TOKEN']).encode()).decode()
        env.update(GIT_CONFIG_COUNT='1', GIT_CONFIG_KEY_0='http.https://github.com/.extraheader',
                   GIT_CONFIG_VALUE_0='AUTHORIZATION: basic ' + auth, GIT_TERMINAL_PROMPT='0')
        for k in ['GIT_TRACE', 'GIT_TRACE_CURL', 'GIT_CURL_VERBOSE']: env.pop(k, None)
        git(self.source, 'fetch', '--no-tags', '--no-recurse-submodules', '--filter=blob:none',
            '--depth=1', 'origin', commit, env=env)

    def initial(self):
        R.require(self.state is None, 'Batch already initialized')
        p = self.policy
        R.require(os.environ['GITHUB_REPOSITORY'] == p['repository'] and
                  os.environ['GITHUB_REF'] == 'refs/heads/' + p['controller_branch'], 'Wrong batch repository/ref')
        event = os.environ['GITHUB_SHA']
        R.require(git(self.helper, 'rev-parse', 'HEAD').decode().strip() == event, 'Helper not at immutable event commit')
        paths = [p[k] for k in ['fixed_check_script', 'fixed_restore_script', 'batch_script',
                                'rules_script', 'policy_path', 'workflow_path']]
        fixed = {}
        for path in paths:
            b = (self.helper / path).read_bytes()
            R.require(b == git(self.helper, 'show', event + ':' + path), 'Uncommitted helper input')
            fixed[path] = {'git_blob': R.blob(b), 'sha256': R.sha(b)}
        for path, digest in p['unchanged_original_scripts_sha256'].items():
            R.require(fixed[path]['sha256'] == digest, 'Original check/restore algorithm changed')
        control_bytes = (self.helper / p['control_path']).read_bytes()
        R.require(control_bytes == git(self.helper, 'show', event + ':' + p['control_path']), 'Initial control uncommitted')
        proof_head = api('repos/' + p['repository'] + '/git/ref/heads/' + p['proof_branch'])['object']['sha']
        R.require(R.read_json(control_bytes)['source_commit'] == proof_head,
                  'Initial control proof SHA must equal our published proof-branch tip')
        baseline_bytes, baseline_blob = content(p['repository'], p['authenticated_baseline_control_commit'], p['control_path'])
        R.require(baseline_blob == p['authenticated_baseline_control_git_blob'] and
                  R.sha(baseline_bytes) == p['authenticated_baseline_control_sha256'], 'Authenticated baseline control differs')
        now = time.time()
        self.state = {'schema': 'pr262-batch-state/v1', 'initial_event_commit': event,
                      'run_id': os.environ['GITHUB_RUN_ID'], 'attempt': os.environ['GITHUB_RUN_ATTEMPT'],
                      'started_unix': now, 'work_deadline_unix': now + p['work_minutes'] * 60,
                      'hard_deadline_unix': now + 150 * 60, 'policy_sha256': R.sha(encoded(p)),
                      'fixed_code': fixed, 'initial_control': R.read_json(control_bytes),
                      'initial_control_git_blob': R.blob(control_bytes),
                      'baseline_control': R.read_json(baseline_bytes), 'tokens': [], 'rounds': [],
                      'bootstrap_ready': False, 'stop_reason': None, 'compiler_success_round': None}
        write(self.export / 'initial-binding.json', self.state)
        self.save()
        self.output(source=self.state['initial_control']['source_commit'])

    def validate_source(self, candidate):
        baseline = self.state['baseline_control']
        changed = R.validate_control(baseline, candidate, self.state['baseline_allowed_imports'],
                                     self.policy['allowed_owned_import_additions'])
        store = GitStore(self.source, candidate['source_commit'])
        try:
            R.require(not any(p == '.lake' or p.startswith('.lake/') for p in store.tree), 'Source tracks .lake')
            R.validate_git_sources(baseline, candidate, self.state['baseline_project_tree'], store.project_tree(),
                                   store.read, baseline['configuration_sha256'])
        finally: store.close()
        return changed

    def bootstrap(self):
        self.fixed(); self.idle(); p = self.policy
        self.fetch(p['authenticated_baseline_source'])
        store = GitStore(self.source, p['authenticated_baseline_source'])
        try:
            roots = self.state['baseline_control']['proof']['expected']
            closure, fringe = baseline_closure(store, roots['roots'] + roots['audits'])
            self.state['baseline_project_tree'] = store.project_tree()
        finally: store.close()
        self.state['baseline_allowed_imports'] = sorted(set(closure) | set(fringe))
        extras = {n for names in p['allowed_owned_import_additions'].values() for n in names}
        R.require(extras <= set(self.state['baseline_allowed_imports']), 'Three fixed imports not in original authenticated closure')
        write(self.export / 'bootstrap' / 'baseline-import-closure.json', {'sources': closure, 'external_fringe': fringe})
        c = self.state['initial_control']; self.validate_source(c)
        R.require(git(self.source, 'rev-parse', 'HEAD').decode().strip() == c['source_commit'], 'Wrong initial source checkout')
        token = uuid.uuid4().hex; self.state['tokens'].append(token); self.save()
        result = supervised(['python3', str(self.helper / p['fixed_restore_script'])], self.root, os.environ,
                            self.export / 'bootstrap' / 'restore.log', min(p['bootstrap_minutes'] * 60, self.remaining()), token)
        write(self.export / 'bootstrap' / 'supervisor.json', result)
        R.require(result['exit_code'] == 0 and not result['remaining_marked_pids'], 'Bootstrap failed or worker remains')
        original = self.root / 'identity-face-969b'
        for name in ['donor.json', 'donor-checkpoint.json', 'donor-progress-validation.json',
                     'donor-progress-evidence.zip', 'donor-progress-status.zip', 'restore-ready.json']:
            shutil.copyfile(original / name, self.export / 'bootstrap' / name)
        inventory = {f.name: {'bytes': f.stat().st_size, 'sha256': R.sha(f.read_bytes())}
                     for f in (self.export / 'bootstrap').iterdir() if f.is_file()}
        write(self.export / 'bootstrap' / 'inventory.json', inventory)
        self.state['bootstrap_inventory_sha256'] = R.sha(encoded(inventory))
        self.state['bootstrap_ready'] = True
        self.prepare(1, c, (self.helper / p['control_path']).read_bytes(), self.state['initial_event_commit'],
                     self.state['initial_control_git_blob'])
        self.output(ready=True, prepared=True)

    def prepare(self, number, candidate, control_bytes, controller_commit, control_blob):
        self.fixed(); self.idle(); self.validate_source(candidate)
        R.require(R.blob(control_bytes) == control_blob and R.read_json(control_bytes) == candidate,
                  'Round control bytes/Git blob differ')
        R.require(self.remaining() >= self.policy['minimum_round_seconds'], 'Insufficient remaining round budget')
        git(self.source, 'checkout', '--detach', '--force', candidate['source_commit'])
        R.require(not git(self.source, 'status', '--porcelain', '--untracked-files=no').strip(), 'Source checkout not clean')
        view = self.private / ('round-%02d' % number); view.mkdir(parents=True, exist_ok=False)
        (view / 'source').symlink_to(self.source, target_is_directory=True)
        R.require((view / 'source').resolve() == self.source.resolve(), 'Wrong canonical source alias')
        control_path = view / 'helper' / self.policy['control_path']; control_path.parent.mkdir(parents=True)
        control_path.write_bytes(control_bytes)
        export = self.export / ('round-%02d' % number); export.mkdir(exist_ok=False)
        (export / 'control.json').write_bytes(control_bytes)
        store = GitStore(self.source, candidate['source_commit'])
        try:
            paths = [m.replace('.', '/') + '.lean' for m in candidate['modules']]
            paths += list(candidate['configuration_sha256']) + [candidate['proof']['contribution']]
            for path in sorted(set(paths)):
                dest = export / 'source-snapshots' / path; dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(store.read(path))
        finally: store.close()
        binding = {'schema': 'pr262-round-binding/v1', 'round': number, 'source_commit': candidate['source_commit'],
                   'source_branch': self.policy['proof_branch'], 'controller_branch': self.policy['controller_branch'],
                   'controller_data_commit': controller_commit, 'control_git_blob': control_blob,
                   'control_sha256': R.sha(control_bytes), 'initial_event_commit': self.state['initial_event_commit'],
                   'fixed_code': self.state['fixed_code'], 'policy_sha256': self.state['policy_sha256'],
                   'bootstrap_inventory_sha256': self.state['bootstrap_inventory_sha256'],
                   'canonical_source_checkout': str(self.source), 'execution_workspace': str(view),
                   'state_directory': str(view / 'identity-face-969b/proof-evidence/state'),
                   'native_cache': str(Path(os.environ['RUNNER_TEMP']) / 'identity-face-969b/cache'),
                   'prepared_unix': time.time(), 'previous_round_binding_sha256':
                       R.sha(encoded(self.state['rounds'][-1]['binding'])) if self.state['rounds'] else None,
                   'acceptance': 'none; fresh13roots/exhaustiveAudit/independentreview still required'}
        write(export / 'round-binding.json', binding)
        self.state['rounds'].append({'binding': binding, 'view': str(view), 'export': str(export), 'result': None})
        self.save()

    def run_round(self, number):
        self.fixed(); self.idle(); row = self.state['rounds'][-1]
        R.require(row['binding']['round'] == number and row['result'] is None, 'Round not freshly prepared')
        control_path = Path(row['view']) / 'helper' / self.policy['control_path']
        R.require(R.sha(control_path.read_bytes()) == row['binding']['control_sha256'] and
                  R.blob(control_path.read_bytes()) == row['binding']['control_git_blob'], 'Prepared control changed')
        token = uuid.uuid4().hex; self.state['tokens'].append(token); self.save()
        env = dict(os.environ, GITHUB_WORKSPACE=row['view'])
        result = supervised(['python3', str(self.helper / self.policy['fixed_check_script'])], self.source, env,
                            Path(row['export']) / 'supervisor.log',
                            min(self.policy['round_minutes'] * 60, self.remaining()), token)
        R.require(R.sha(control_path.read_bytes()) == row['binding']['control_sha256'], 'Round control changed during execution')
        evidence = Path(row['view']) / 'identity-face-969b/proof-evidence'
        roots = self.state['baseline_control']['proof']['expected']
        inventory = {}
        for path in sorted(evidence.rglob('*')) if evidence.exists() else []:
            relative = path.relative_to(evidence).as_posix()
            if not R.exportable(relative, roots['roots'] + roots['audits']): continue
            R.require(not path.is_symlink() and path.is_file(), 'Export member must be a regular evidence file')
            target = Path(row['export']) / 'proof-evidence' / relative; target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, target)
            inventory['proof-evidence/' + relative] = {'bytes': target.stat().st_size, 'sha256': R.sha(target.read_bytes())}
        write(Path(row['export']) / 'evidence-inventory.json', inventory)
        guard_path = evidence / 'guard.json'
        guard = R.read_json(guard_path.read_bytes()) if guard_path.exists() else {}
        success = (result['exit_code'] == 0 and not result['remaining_marked_pids'] and
                   guard.get('status') == 'guarded-checks-complete' and guard.get('exit_code') == 0 and
                   guard.get('runtime_consistency', {}).get('fresh_roots') == 13)
        result.update(compiler_success=success, guard_sha256=R.sha(guard_path.read_bytes()) if guard_path.exists() else None,
                      evidence_inventory_sha256=R.sha(encoded(inventory)))
        row['result'] = result; write(Path(row['export']) / 'round-result.json', result)
        if success: self.state['compiler_success_round'] = number
        if result['remaining_marked_pids']: self.state['stop_reason'] = 'worker-cleanup-failed'
        self.save(); return 0 if success else 1

    def next(self, number):
        self.fixed(); self.idle(); p = self.policy
        if (self.state['compiler_success_round'] or self.state['stop_reason'] or number > p['max_rounds']):
            self.output(prepared=False); return
        previous = self.state['rounds'][-1]
        R.require(previous['result'] is not None, 'Previous round never finished')
        deadline = min(time.time() + p['wait_minutes'] * 60,
                       self.state['work_deadline_unix'] - p['minimum_round_seconds'])
        seen, observations = set(), []
        while time.time() < deadline:
            self.fixed(); self.idle()
            head = api('repos/' + p['repository'] + '/git/ref/heads/' + p['controller_branch'])['object']['sha']
            if head not in seen:
                seen.add(head)
                try:
                    for path, digest in self.state['fixed_code'].items():
                        _, oid = content(p['repository'], head, path)
                        R.require(oid == digest['git_blob'], 'Remote controller code/policy changed during batch')
                    data, oid = content(p['repository'], head, p['control_path']); candidate = R.read_json(data)
                    R.validate_control(self.state['baseline_control'], candidate, self.state['baseline_allowed_imports'],
                                       p['allowed_owned_import_additions'])
                    if candidate['source_commit'] != previous['binding']['source_commit']:
                        proof_head = api('repos/' + p['repository'] + '/git/ref/heads/' + p['proof_branch'])['object']['sha']
                        R.require(candidate['source_commit'] == proof_head, 'Control proof SHA must equal our published proof-branch tip')
                        self.fetch(candidate['source_commit'])
                        self.prepare(number, candidate, data, head, oid)
                        write(self.export / ('wait-%02d.json' % number), observations)
                        self.output(prepared=True); return
                    observations.append({'head': head, 'time': time.time(), 'status': 'unchanged-source'})
                except (ValueError, KeyError, subprocess.SubprocessError) as error:
                    observations.append({'head': head, 'time': time.time(), 'status': 'rejected-data', 'error': str(error)})
            time.sleep(min(p['poll_seconds'], max(0, deadline - time.time())))
        self.state['stop_reason'] = 'no-eligible-update-before-wait-or-work-deadline'
        write(self.export / ('wait-%02d.json' % number), observations); self.save(); self.output(prepared=False)

    def pack(self):
        self.fixed(); self.idle()
        R.require(self.state['bootstrap_ready'] and not self.state.get('pack_attempted'), 'Pack requires restore and runs once')
        self.state['pack_attempted'] = True
        last = self.state['rounds'][-1]; token = uuid.uuid4().hex; self.state['tokens'].append(token); self.save()
        seconds = min(self.policy['pack_minutes'] * 60, max(0, self.state['hard_deadline_unix'] - time.time() - 360))
        result = supervised(['python3', str(self.helper / self.policy['fixed_check_script']), '--pack-only'], self.source,
                            dict(os.environ, GITHUB_WORKSPACE=last['view']), self.export / 'final-pack.log', seconds, token)
        write(self.export / 'final-pack-supervisor.json', result)
        evidence = Path(last['view']) / 'identity-face-969b/proof-evidence'
        for name in ['checkpoint-pack.json', 'checkpoint-pack.log', 'guard.json', 'pack-preflight-error.json']:
            if (evidence / name).is_file(): shutil.copyfile(evidence / name, self.export / ('final-' + name))
        self.state['pack_result'] = result; self.save()
        checkpoint = Path(last['view']) / 'identity-face-969b/checkpoint'
        self.output(checkpoint=str(checkpoint), packed=(checkpoint / 'checkpoint.sha256').is_file())

    def finish(self):
        self.fixed(); self.idle()
        self.state['finished_unix'] = time.time()
        self.state['status'] = 'compiler-success-review-required' if self.state['compiler_success_round'] else 'compiler-failed-or-expired'
        self.save()
        return 0 if self.state['compiler_success_round'] else 1


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('action', choices=['init', 'bootstrap', 'round', 'next', 'pack', 'finish'])
    p.add_argument('--number', type=int); args = p.parse_args(); batch = Batch()
    try:
        if args.action == 'init': batch.initial()
        elif args.action == 'bootstrap': batch.bootstrap()
        elif args.action == 'round': return batch.run_round(args.number)
        elif args.action == 'next': batch.next(args.number)
        elif args.action == 'pack': batch.pack()
        else: return batch.finish()
        return 0
    except Exception as error:
        if batch.state is not None:
            batch.state['stop_reason'] = 'controller-error: ' + str(error); batch.save()
        batch.output(prepared=False, ready=False)
        print(json.dumps({'status': 'controller-error', 'error': str(error)}), flush=True)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
