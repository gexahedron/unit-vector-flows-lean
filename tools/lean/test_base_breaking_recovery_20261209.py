"""Security-boundary fixtures for namespace/control/certificate/source admission."""
import argparse
import copy
import hashlib
import importlib.util
import json
import os
import signal
import sys
import time
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

helper_path=Path(__file__).with_name('base_breaking_recovery_20261209.py')
spec=importlib.util.spec_from_file_location('base_recovery_under_test',helper_path)
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)


class AdmissionTests(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory();self.root=Path(self.temp.name)
        self.repo=self.root/'controls';self.repo.mkdir()
        subprocess.run(['git','init','-q',self.repo],check=True)
        self.contribution='ci/lean/contributions/base.json'
        self.control_paths=('tools/lean/base_breaking_recovery_20261209.py',
            'tools/lean/base_breaking_recovery_pack_20261209.py','tools/lean/ci.py','tools/lean/lean_gate.py',
            '.github/workflows/base-breaking-recovery-20261209.yml',self.contribution)
        for path in self.control_paths:
            p=self.repo/path;p.parent.mkdir(parents=True,exist_ok=True);p.write_text('reviewed control '+path+'\n')
        (self.repo/self.contribution).write_text(json.dumps({'action':m.ACTION,
            'roots':[x for x in m.OWNERS if not x.endswith(('.Audit','.CompleteAudit'))],
            'audits':[m.PREFIX+'Audit',m.PREFIX+'CompleteAudit']}))
        subprocess.run(['git','add','.'],cwd=self.repo,check=True)
        subprocess.run(['git','-c','user.name=Fixture','-c','user.email=fixture@example.invalid','commit','-qm','fixture'],cwd=self.repo,check=True)
        self.source=subprocess.check_output(['git','rev-parse','HEAD'],cwd=self.repo,text=True).strip()
        self.binding=m.current_controls(self.repo,self.source,self.contribution)
        self.logical=self.root/'logical';self.library=self.logical/'.lake/build/lib/lean';self.namespace=self.library/'JainFirst'
        self.namespace.mkdir(parents=True)
        self.output=self.namespace/'Dependency.olean';self.output.write_bytes(b'checked kernel object')
        self.toolchain=self.root/'toolchain';(self.toolchain/'bin').mkdir(parents=True)
        (self.toolchain/'bin/lean').write_bytes(b'pinned compiler fixture')
        self.state=self.root/'state';q=self.state/'qualification';q.mkdir(parents=True)
        m.write(q/'current-controls.json',self.binding)
        m.write(q/'frozen-inputs.json',{str(self.output):m.sha(self.output)})
        m.write(q/'admission.json',{'project_namespace_files':[str(self.output)],
            'source_and_compiled_inputs_sha256':m.sha(q/'frozen-inputs.json')})
        self.constants=patch.multiple(m,LOGICAL_REPO=self.logical,TOOLCHAIN=self.toolchain,COMPILER=m.sha(self.toolchain/'bin/lean'))
        self.constants.start()
        self.args=argparse.Namespace(repo=str(self.repo),source=self.source,contribution=self.contribution)
        self.event=self.root/'event.json'
        self.pr={'pull_request':{'head':{'ref':m.BRANCH,'sha':self.source,
            'repo':{'full_name':m.REPOSITORY,'id':m.REPOSITORY_ID}},
            'base':{'ref':'main','repo':{'full_name':m.REPOSITORY,'id':m.REPOSITORY_ID}}}}
        self.event.write_text(json.dumps(self.pr))
        self.env={'GITHUB_ACTIONS':'true','RUNNER_ENVIRONMENT':'github-hosted',
            'GITHUB_REPOSITORY':m.REPOSITORY,'GITHUB_EVENT_NAME':'pull_request','GITHUB_EVENT_PATH':str(self.event)}

    def tearDown(self):
        self.constants.stop();self.temp.cleanup()

    def guard(self):
        with patch.dict(os.environ,self.env),patch.object(m.platform,'system',return_value='Linux'),patch.object(m.platform,'machine',return_value='x86_64'):
            return m.guard(self.args)

    def test_valid_fixture_boundaries(self):
        self.guard();m.verify_controls(self.binding);m.verify_frozen(self.state)

    def test_control_mutation_rejected(self):
        (self.repo/self.control_paths[0]).write_text('mutated executable\n')
        with self.assertRaises(ValueError):m.verify_controls(self.binding)

    def test_namespace_content_mutation_rejected(self):
        self.output.write_bytes(b'other kernel object')
        with self.assertRaises(ValueError):m.verify_frozen(self.state)

    def test_namespace_missing_output_rejected(self):
        self.output.unlink()
        with self.assertRaises(ValueError):m.verify_frozen(self.state)

    def test_namespace_extra_owned_output_rejected(self):
        (self.namespace/'CompleteAudit.olean').write_bytes(b'cached owned output')
        with self.assertRaises(ValueError):m.verify_frozen(self.state)

    def test_namespace_symlink_rejected_even_same_bytes(self):
        outside=self.root/'same-object';outside.write_bytes(self.output.read_bytes())
        self.output.unlink();self.output.symlink_to(outside)
        with self.assertRaises(ValueError):m.verify_frozen(self.state)

    def test_frozen_inventory_mutation_rejected(self):
        (self.state/'qualification/frozen-inputs.json').write_text('{}')
        with self.assertRaises(ValueError):m.verify_frozen(self.state)

    def test_fork_guard_rejected(self):
        self.pr['pull_request']['head']['repo']['full_name']='other/fork'
        self.event.write_text(json.dumps(self.pr))
        with self.assertRaises(ValueError):self.guard()

    def test_repository_id_guard_rejected(self):
        self.pr['pull_request']['head']['repo']['id']=1
        self.event.write_text(json.dumps(self.pr))
        with self.assertRaises(ValueError):self.guard()

    def test_source_guard_rejected(self):
        self.args.source='0'*40
        with self.assertRaises(ValueError):self.guard()

    def test_dispatch_wrong_branch_rejected(self):
        self.env.update(GITHUB_EVENT_NAME='workflow_dispatch',GITHUB_REF='refs/heads/other')
        with self.assertRaises(ValueError):self.guard()

    def test_dispatch_wrong_source_rejected(self):
        self.env.update(GITHUB_EVENT_NAME='workflow_dispatch',GITHUB_REF='refs/heads/'+m.BRANCH,GITHUB_SHA='0'*40)
        with self.assertRaises(ValueError):self.guard()

    def test_sigterm_stops_owned_child_group(self):
        pidfile=self.root/'child.pid'
        child="from pathlib import Path;import os,time;Path("+repr(str(pidfile))+").write_text(str(os.getpid()));time.sleep(60)"
        parent=("import importlib.util,signal,sys;spec=importlib.util.spec_from_file_location('fixture_helper',"+
                repr(str(helper_path))+");m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);"+
                "signal.signal(signal.SIGTERM,m.interrupted);m.run_process([sys.executable,'-c',"+repr(child)+"])")
        proc=subprocess.Popen([sys.executable,'-c',parent],start_new_session=True)
        try:
            end=time.monotonic()+8
            while not pidfile.exists() and time.monotonic()<end:time.sleep(0.02)
            self.assertTrue(pidfile.exists(),'Child readiness not observed')
            child_pid=int(pidfile.read_text())
            os.kill(proc.pid,signal.SIGTERM)
            self.assertEqual(proc.wait(timeout=8),128+signal.SIGTERM)
            with self.assertRaises(ProcessLookupError):os.kill(child_pid,0)
        finally:
            if proc.poll() is None:os.killpg(proc.pid,signal.SIGKILL);proc.wait()

    def test_recursive_certificate_mutation_rejected(self):
        dag={'A':{'source':'/logical/A.lean','source_sha256':'a'*64,'packageConfiguration':{},'packageOptions':[],'imports':['B']},
             'B':{'source':'/logical/B.lean','source_sha256':'b'*64,'packageConfiguration':{},'packageOptions':[],'imports':[]}}
        first=m.snapshot_certificates(dag,{})
        q={'warningAsError':True,'sourceReplay':{'kind':'fresh-compiler','strictInvocation':True,
            'before':first['A'],'after':first['A'],'started_unix_time':1,'finished_unix_time':2}}
        m.verify_source_replay(q,first['A'],[])
        changed=copy.deepcopy(dag);changed['B']['source_sha256']='c'*64
        second=m.snapshot_certificates(changed,{})
        self.assertNotEqual(first['A']['sha256'],second['A']['sha256'])
        with self.assertRaises(ValueError):m.verify_source_replay(q,second['A'],[])
        changed=copy.deepcopy(dag);changed['A']['source_sha256']='d'*64
        third=m.snapshot_certificates(changed,{})
        self.assertEqual(first['B'],third['B'])

    def test_unsafe_paths_and_duplicate_json_rejected(self):
        for path in ('../escape','/absolute','a/../b','a//b','a\\b'):
            with self.assertRaises(ValueError):m.canonical(path)
        with self.assertRaises(ValueError):m.loads('{"same":1,"same":2}')
        with self.assertRaises(ValueError):m.loads('{"bad":NaN}')


if __name__=='__main__':unittest.main()
