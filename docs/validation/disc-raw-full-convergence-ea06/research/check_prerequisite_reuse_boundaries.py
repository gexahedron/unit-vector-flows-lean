#!/usr/bin/env python3
"""Compiler-free boundary checks using the single authenticated failed packet."""
from pathlib import Path
import ast
import copy
import hashlib
import importlib.util
import json
import shutil
import sys
import tempfile
from unittest import mock

ROOT = Path(__file__).resolve().parent
PACKET = Path('/home/agent/jain-rawdisc-ea06/diagnostic-48540454678/attempt-1')


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    cache = load('test_ea06_cache', ROOT/'tools/lean/disc_raw_full_convergence_ea06_prerequisite_cache.py')
    base = load('test_ea06_base', ROOT/'tools/lean/disc_raw_full_convergence_ea06_hosted.py')
    staged = load('test_ea06_staged', ROOT/'tools/lean/disc_raw_full_convergence_ea06_staged.py')
    authority = json.loads((PACKET/'acquisition-authority.json').read_bytes())
    actual = PACKET/'raw'
    graph = json.loads((actual/'control/source-graph.json').read_bytes())
    inventory = json.loads((PACKET/'manifest.json').read_bytes())['files']
    rows = json.loads((actual/'control/prerequisite-results.json').read_bytes())['records']
    checks = []

    def passed(label):
        checks.append({'check':label, 'passed':True})

    def rejected(label, fn):
        try:
            fn()
        except (ValueError, KeyError):
            passed(label)
        else:
            raise AssertionError('Unexpected admission: '+label)

    cache.validate_authority(authority['run'], authority['artifact'])
    passed('exact live failed-run producer/artifact authority accepted for dependency scope only')
    bad = copy.deepcopy(authority['artifact']); bad['digest']='sha256:'+'0'*64
    rejected('changed artifact digest rejected', lambda:cache.validate_authority(authority['run'], bad))
    badrun = copy.deepcopy(authority['run']); badrun['run_attempt']=2
    rejected('different producer attempt rejected', lambda:cache.validate_authority(badrun, authority['artifact']))
    badrun = copy.deepcopy(authority['run']); badrun['head_sha']='0'*40
    rejected('different immutable producer rejected', lambda:cache.validate_authority(badrun, authority['artifact']))

    def args(row):
        module=row['module']; relative=module.replace('.','/')+'.lean'
        return (base,module,actual/'source'/relative,graph['modules'][module]['source_sha256'],
            Path(row['command'][5][:-len('.olean')]),row['imports_sha256'],row['command'],
            actual/'control/prerequisite-receipts'/(module+'.json'),inventory,base.COMPILER_SHA256)

    for row in rows:
        assert cache.validate_cached_receipt(*args(row))==row
    passed('all 84 real strict receipts match exact sources/compiler/recipe/imports/six destinations')
    first = list(args(rows[0]))
    changed = first.copy(); changed[5]={}
    rejected('missing current dependency map rejected',lambda:cache.validate_cached_receipt(*changed))
    changed = first.copy(); changed[5]=dict(first[5]); k=next(iter(changed[5])); changed[5][k]='0'*64
    rejected('changed imported facet rejected',lambda:cache.validate_cached_receipt(*changed))
    changed = first.copy(); changed[6]=list(first[6]); changed[6][1]='-DwarningAsError=false'
    rejected('changed strict compiler recipe rejected',lambda:cache.validate_cached_receipt(*changed))
    changed = first.copy(); changed[4]=Path('/wrong/output/Module')
    rejected('different output namespace rejected',lambda:cache.validate_cached_receipt(*changed))
    changed = first.copy(); changed[9]='0'*64
    rejected('different actual compiler rejected',lambda:cache.validate_cached_receipt(*changed))
    changed = first.copy(); changed[3]='0'*64
    rejected('changed current source identity rejected',lambda:cache.validate_cached_receipt(*changed))
    changed = first.copy(); changed[1]=base.OWNED[0]
    rejected('owned output cannot enter prerequisite admission',lambda:cache.validate_cached_receipt(*changed))

    with tempfile.TemporaryDirectory(prefix='ea06-cache-boundary-',dir=ROOT) as tmp:
        tmp=Path(tmp)
        mutated=tmp/'changed-receipt.json';mutated.write_bytes(first[7].read_bytes()+b'\n')
        changed=first.copy();changed[7]=mutated
        rejected('changed historical receipt bytes rejected',lambda:cache.validate_cached_receipt(*changed))
        # Exercise the real bounded ZIP/tar extractor with captured API objects
        # and the already downloaded ZIP. No network, compiler or workflow runs.
        class LocalPipe:
            def __init__(self, command, **kwargs):
                assert command==['gh','api',f'repos/{cache.REPOSITORY}/actions/artifacts/{cache.PRIOR_ARTIFACT}/zip']
                self.stdout=(PACKET/'artifact.zip').open('rb')
                self.returncode=0
            def poll(self):return self.returncode
            def wait(self):return self.returncode
            def kill(self):self.returncode=-9
        def local_api(repo, endpoint):
            if endpoint==f'actions/runs/{cache.PRIOR_RUN}/attempts/{cache.PRIOR_ATTEMPT}':return copy.deepcopy(authority['run'])
            if endpoint==f'actions/artifacts/{cache.PRIOR_ARTIFACT}':return copy.deepcopy(authority['artifact'])
            raise AssertionError(endpoint)
        private=tmp/'cache';private.mkdir()
        with mock.patch.object(cache,'api',local_api),mock.patch.object(cache.subprocess,'Popen',LocalPipe):
            cache.fetch_packet(tmp,private)
        assert sha(private/'manifest.json')==cache.MANIFEST_SHA
        assert len([p for p in (private/'original').rglob('*') if p.is_file()])==1074
        assert not (private/'artifact.zip').exists() and not (private/'evidence.tar.gz').exists()
        passed('exact authenticated ZIP restores all 1074 bounded regular evidence files privately')
        current=tmp/'current';current.mkdir()
        for name in ['runtime-qualification.json','identity.json','inherited-artifacts.json','external-library-artifacts.json']:
            shutil.copyfile(actual/'control'/name,current/name)
        newgraph=copy.deepcopy(graph);newgraph['proof_commit']=base.PROOF
        newgraph['modules'][base.OWNED[0]]['source_sha256']='0'*64
        (current/'source-graph.json').write_text(json.dumps(newgraph,sort_keys=True)+'\n')
        cache.qualify(staged,base,tmp,current,newgraph,private)
        qualification=json.loads((private/'qualification.json').read_bytes())
        assert qualification==cache.expected_qualification(base,current,private)
        assert qualification['owned_outputs_admitted']==[]
        passed('current non-owned closure and complete input identities qualify independently of owned repair bytes')
        changed=copy.deepcopy(newgraph);changed['modules'][base.EXTRA[0]]['source_sha256']='0'*64
        rejected('changed non-owned source prevents cache admission',lambda:cache.qualify(staged,base,tmp,current,changed,private))
        changed=copy.deepcopy(newgraph);changed['baseline_modules']=changed['baseline_modules'][1:]
        rejected('changed inherited graph partition prevents admission',lambda:cache.qualify(staged,base,tmp,current,changed,private))
        target=current/'runtime-qualification.json';target.write_bytes(target.read_bytes()+b'\n')
        rejected('changed current runtime identity prevents admission',lambda:cache.qualify(staged,base,tmp,current,newgraph,private))
    # All previous base functions remain exact, and the common strict command,
    # source/runtime postchecks and namespace checks retain the same AST.
    oldbase=ast.parse((ROOT/'tools/lean/disc_raw_full_convergence_ea06_hosted.py.previous').read_text())
    newbase=ast.parse((ROOT/'tools/lean/disc_raw_full_convergence_ea06_hosted.py').read_text())
    defs=lambda t:{n.name:ast.dump(n,include_attributes=False) for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    assert defs(oldbase)==defs(newbase)
    passed('every previous base function and class is AST identical')
    workflow=(ROOT/'.github/workflows/disc-raw-full-convergence-ea06.yml').read_text()
    first_chunk=workflow.split('      - name: Requalify cached prerequisites 1 through 12 of 84\n',1)[1].split('      - name: ',1)[0]
    assert '        env:\n          GH_TOKEN: ${{ github.token }}\n' in first_chunk
    assert all('GH_TOKEN' not in block.split('      - name: ',1)[0]
        for block in workflow.split('      - name: Requalify cached prerequisites ')[2:])
    assert 'contents: read' in workflow and 'actions: read' in workflow
    passed('read-only GitHub credential scoped to first cache-acquisition chunk only')
    paths=[ROOT/'tools/lean/disc_raw_full_convergence_ea06_hosted.py',ROOT/'tools/lean/disc_raw_full_convergence_ea06_staged.py',ROOT/'tools/lean/disc_raw_full_convergence_ea06_prerequisite_cache.py',ROOT/'tools/lean/disc_raw_full_convergence_ea06_native_retry.json',ROOT/'.github/workflows/disc-raw-full-convergence-ea06.yml']
    report={'schema':'ea06-prerequisite-reuse-boundary-checks/v1','proof':base.PROOF,
        'source_sha256':{str(p.relative_to(ROOT)):sha(p) for p in paths},
        'harness_sha256':sha(Path(__file__)), 'artifact_id':cache.PRIOR_ARTIFACT,
        'artifact_sha256':cache.ZIP_SHA,'checks':checks,'count':len(checks),
        'network_calls':0,'compiler_invocations':0,'proof_acceptance':False,
        'scope':'actual historical receipt/transport boundaries with deliberately changed caller inputs'}
    destination=ROOT/'prerequisite-reuse-boundary-checks.json'
    destination.write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')
    print(json.dumps({'checks':len(checks),'passed':True,'receipt':str(destination),'sha256':sha(destination)}))


if __name__=='__main__':main()
