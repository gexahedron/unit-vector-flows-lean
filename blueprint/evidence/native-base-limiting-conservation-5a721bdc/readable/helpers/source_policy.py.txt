"""Force changed-source descendants from both baseline and restored producer."""
import hashlib, json, pathlib, subprocess
from ci_common import BASELINE, BUILD, REPO, SPEC, guard, write_json

def changed_against(commit):
    subprocess.run(['git','-C',str(REPO),'fetch','--depth=1','--no-tags','origin',commit],check=True)
    tree={}
    data=subprocess.check_output(['git','-C',str(REPO),'ls-tree','-rz','--full-tree',commit])
    for row in data.split(b'\0'):
        if not row:continue
        header,path=row.split(b'\t',1);mode,kind,blob=header.split()
        if kind==b'blob':tree[path.decode()]=blob.decode()
    changed=[]
    for path in REPO.glob('JainFirst/**/*.lean'):
        rel=str(path.relative_to(REPO));b=path.read_bytes()
        blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
        if tree.get(rel)!=blob:changed.append(rel[:-5].replace('/','.'))
    return sorted(changed)

def main():
    guard()
    producer=SPEC['restore_marker']['source_commit']
    original=SPEC['original_pr42_foundation']['restore_marker']['source_commit']
    baseline_changed=changed_against(BASELINE)
    original_changed=changed_against(original)
    producer_changed=changed_against(producer)
    seeds=sorted(set(baseline_changed)|set(original_changed)|set(producer_changed)|
                 set(SPEC['targets'])|set(SPEC['mandatory_source_replay']))
    write_json(BUILD/'transitive-source-replay-policy.json',{
      'schema':'forced-transitive-source-replay-v1','seeds':seeds,
      'baseline_immutable_source':BASELINE,'changed_project_sources':baseline_changed,
      'checkpoint_immutable_source':producer,'changed_from_checkpoint_sources':producer_changed,
      'original_foundation_source':original,'changed_from_original_foundation':original_changed,
      'explicit_mandatory_source_replay':sorted(SPEC['mandatory_source_replay']),
      'scope':'Every source changed from the baseline OR original4f foundation OR latest restored producer, plus all frozen41 mandatory seeds and every descendant, requires a fresh recursive source certificate even if intermediate compiled artifact bytes match. All13 owned targets are forced fresh.'})

if __name__=='__main__':main()
