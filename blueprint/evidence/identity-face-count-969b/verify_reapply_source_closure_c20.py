#!/usr/bin/env python3
"""Read-only original identity-root input compatibility; no proof acceptance."""
import hashlib
import importlib.util
import json
import os
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True
REPO = Path('/Users/n.ulyanov/devel/backlog/graph-book/stuff/more_stuff/snarks/jain1')
BASE = 'a5952af033c52fe3c1ee22340d8687e33e4eea23'
CURRENT = 'c20e46f64a5e43459fbe78bf68847610b2a07e14'
PREFIX = 'docs/validation/identity-face-count-969b/merge-validation-20261210/'
CLOSURE_PATH = PREFIX+'contract-referee/integration-complete-project-closure-parity.json'
BINDINGS_PATH = PREFIX+'contract-referee/integration-mathematical-acceptance-bindings.json'
MECHANICAL_PATH = PREFIX+'evidence-referee/final-integration/final-integration-acceptance.json'
ACCEPTANCE_PATH = PREFIX+'acceptance.json'
PARSER_PATH = PREFIX+'evidence-referee/verify_compact_success.py'
FOUR = {'JainFirst/Unconditional/ContinuationLevelClass/'+name+'.lean' for name in (
    'InteriorActualForestSphericalLeaf','InteriorFixedSphericalLeaf',
    'InteriorLeafActualSurgery','InteriorLeafHomotopy')}
REPORT = Path('/private/tmp/identity-closure-compatibility-c20.json')


def sha(b): return hashlib.sha256(b).hexdigest()
def need(condition,message):
    if not condition: raise AssertionError(message)
def git(*args):
    return subprocess.check_output(['git','--no-optional-locks','-c','core.fsmonitor=false',
                                   '-C',str(REPO),*args],env=dict(os.environ,GIT_OPTIONAL_LOCKS='0'))
def tree(ref):
    result = {}
    for row in git('ls-tree','-r','-z',ref).split(b'\0'):
        if not row:continue
        header,path=row.split(b'\t',1);mode,kind,oid=header.decode().split()
        result[path.decode()]={'mode':mode,'kind':kind,'git_blob':oid}
    return result


class Objects:
    def __init__(self):
        self.proc=subprocess.Popen(['git','--no-optional-locks','-C',str(REPO),'cat-file','--batch'],
                                   stdin=subprocess.PIPE,stdout=subprocess.PIPE)
        self.cache={}
    def blob(self,oid):
        if oid not in self.cache:
            self.proc.stdin.write((oid+'\n').encode());self.proc.stdin.flush()
            header=self.proc.stdout.readline().decode().split()
            need(len(header)==3 and header[:2]==[oid,'blob'],'Missing regular Git blob '+oid)
            raw=self.proc.stdout.read(int(header[2]));need(self.proc.stdout.read(1)==b'\n','Batch framing')
            need(hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==oid,'Git blob digest')
            self.cache[oid]=raw
        return self.cache[oid]
    def close(self):
        self.proc.stdin.close();self.proc.stdout.close();need(self.proc.wait(timeout=10)==0,'Git reader')


def main():
    need(git('rev-parse','HEAD').decode().strip()==CURRENT,'Actual HEAD is not pinned c20')
    paths=[CLOSURE_PATH,BINDINGS_PATH,MECHANICAL_PATH,ACCEPTANCE_PATH,PARSER_PATH]
    evidence={}
    for path in paths:
        before=git('show',BASE+':'+path);after=git('show',CURRENT+':'+path)
        need(before==after==(REPO/path).read_bytes(),'Original evidence changed '+path)
        evidence[path]=sha(after)
    closure=json.loads((REPO/CLOSURE_PATH).read_text())
    bindings=json.loads((REPO/BINDINGS_PATH).read_text())
    mechanical=json.loads((REPO/MECHANICAL_PATH).read_text())
    acceptance=json.loads((REPO/ACCEPTANCE_PATH).read_text())
    need(evidence[CLOSURE_PATH]==bindings['closure_record_sha256'],'Closure binding mismatch')
    need(evidence[PARSER_PATH]==mechanical['parser_reuse']['sha256'],'Reviewed lexical parser mismatch')
    roots=set(acceptance['owned_sources']);need(len(roots)==13,'Owned identity-root count')
    records=closure['identical_module_records'];need(len(records)==2984,'Bound closure cardinality')
    spec=importlib.util.spec_from_file_location('preserved_original_identity_import_lexer',REPO/PARSER_PATH)
    lexer=importlib.util.module_from_spec(spec);spec.loader.exec_module(lexer)
    trees={ref:tree(ref) for ref in (BASE,CURRENT)};objects=Objects()
    checked={};fringe=set();pending=list(roots)
    try:
        while pending:
            module=pending.pop()
            if module in checked:continue
            path=module.replace('.','/')+'.lean';need(module in records,'Unrecorded project import '+module)
            rec=records[module];need(rec['path']==path,'Manifest module/path disagreement')
            old,new=trees[BASE][path],trees[CURRENT][path]
            need(old==new and new['git_blob']==rec['git_blob'],'Project closure Git input changed '+module)
            need(new['kind']=='blob' and new['mode'] in ('100644','100755'),'Nonregular closure input')
            raw=objects.blob(new['git_blob'])
            need(sha(raw)==rec['sha256'] and (REPO/path).read_bytes()==raw,'Closure byte fingerprint '+module)
            imports=lexer.imports(raw.decode());need(imports==rec['imports'],'Actual import list changed '+module)
            checked[module]={'path':path,'git_blob':new['git_blob'],'sha256':sha(raw),'imports':imports}
            for dep in imports:
                if dep.startswith('JainFirst.'):
                    pending.append(dep)
                else:
                    fringe.add(dep)
        need(set(checked)==set(records),'Recorded closure has unreachable/missing modules')
        need(sorted(fringe)==closure['external_import_fringe'] and len(fringe)==1080,'Original external fringe changed')
        configs={}
        for path,rec in mechanical['configuration'].items():
            before,after=trees[BASE][path],trees[CURRENT][path]
            need(before==after and after['git_blob']==rec['git_blob'],'Configuration Git input changed '+path)
            raw=objects.blob(after['git_blob'])
            need(sha(raw)==rec['sha256'] and (REPO/path).read_bytes()==raw,'Configuration bytes changed '+path)
            configs[path]=rec
    finally:objects.close()
    contribution='ci/lean/contributions/identity-face-count-20261210-969b.json'
    need(git('show',BASE+':'+contribution)==git('show',CURRENT+':'+contribution)==(REPO/contribution).read_bytes(),
         'Original contribution manifest changed')
    modified=git('diff','--name-only','--no-renames','--diff-filter=MDT',BASE,CURRENT,'--','JainFirst/**/*.lean').decode().splitlines()
    need(set(modified)==FOUR,'An unexpected existing project Lean file changed')
    closure_paths={r['path'] for r in checked.values()}
    need(not closure_paths.intersection(FOUR),'PR245 changed an original identity input')
    need(not git('diff','--name-only','HEAD','--','JainFirst/**/*.lean',*configs),'Tracked live source inputs differ from HEAD')
    need(git('rev-parse','HEAD').decode().strip()==CURRENT,'HEAD moved during verification')
    report={'schema':'identity-original-closure-compatibility/v1','verdict':'UNCHANGED ORIGINAL ACCEPTED INPUTS',
        'base':BASE,'current':CURRENT,'accepted_compiler_source':acceptance['compiled_source'],
        'owned_root_count':13,'project_closure_count':2984,'nonowned_project_closure_count':2971,
        'external_import_fringe_count':1080,'all_actual_import_lists_match_bound_manifest':True,
        'all_project_blob_ids_sha256_and_live_bytes_unchanged':True,'all_six_original_configurations_unchanged':True,
        'source_review_evidence_sha256':evidence,'configurations':configs,
        'contribution_manifest':{'path':contribution,'sha256':sha((REPO/contribution).read_bytes())},
        'roots':sorted(roots),'project_inputs':checked,'external_fringe':sorted(fringe),
        'changed_existing_project_inputs_outside_closure':[{'path':p,'module':p[:-5].replace('/','.'),
            'in_original_closure':False,'before_blob':trees[BASE][p]['git_blob'],'current_blob':trees[CURRENT][p]['git_blob']}
            for p in sorted(FOUR)],
        'read_only':True,'compiler_or_Lean_executed':False,'new_proof_acceptance':False,
        'scope':'Only input compatibility for the previously accepted 13 identity roots. No acceptance or correctness claim about PR245 or current whole-main compilation.',
        'safe_supplement':'Permit only the four listed existing-file changes because they are excluded by reconstructed original transitive closure; require every bound closure input, original config, contribution and review-evidence hash exact.',
        'script_sha256':sha(Path(__file__).read_bytes())}
    REPORT.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:report[k] for k in ('verdict','owned_root_count','project_closure_count','external_import_fringe_count',
                                           'changed_existing_project_inputs_outside_closure','new_proof_acceptance')},indent=2))
    print('Report:',REPORT,'SHA256',sha(REPORT.read_bytes()))


if __name__=='__main__':main()
