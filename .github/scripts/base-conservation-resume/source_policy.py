"""Force fresh replay for every changed-source descendant, irrespective of artifacts."""
import hashlib, json, pathlib, subprocess
from ci_common import BASELINE, BUILD, REPO, SPEC, guard, write_json

def main():
    guard()
    subprocess.run(['git','-C',str(REPO),'fetch','--depth=1','--no-tags','origin',BASELINE],check=True)
    tree={}
    data=subprocess.check_output(['git','-C',str(REPO),'ls-tree','-rz','--full-tree',BASELINE])
    for row in data.split(b'\0'):
        if not row:continue
        header,path=row.split(b'\t',1);mode,kind,blob=header.split()
        if kind==b'blob':tree[path.decode()]=blob.decode()
    changed=[]
    for path in REPO.glob('JainFirst/**/*.lean'):
        rel=str(path.relative_to(REPO));b=path.read_bytes()
        blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
        if tree.get(rel)!=blob:changed.append(rel[:-5].replace('/','.'))
    seeds=sorted(set(changed)|set(SPEC['targets'])|set(SPEC['source_epoch_replays']))
    write_json(BUILD/'transitive-source-replay-policy.json',{
      'schema':'forced-transitive-source-replay-v1','seeds':seeds,
      'baseline_immutable_source':BASELINE,'changed_project_sources':changed,
      'scope':'Every changed-source descendant requires a fresh recursive source certificate, even if an intermediate compiled artifact has the same bytes. All owned targets are forced fresh.'})

if __name__=='__main__':main()

