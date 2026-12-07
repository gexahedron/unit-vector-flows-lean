#!/usr/bin/env python3
"""Bounded published-output fixtures. Never materializes a real baseline."""
from pathlib import Path
import hashlib, json, shutil, subprocess, tempfile
from payload_bytes import decode_verified_payload
from published_outputs import seed_unchanged_output

HERE=Path(__file__).parent
PIN='1'*40
NAME='blueprint/index.html'
PUBLISHED=b'<html>published timestamp\r\n\xce\xb4</html>\n'
GENERATED=b'<html>later generated timestamp\r\n\xce\xb4</html>\n'
SENTINEL=b'preserve destination\x00\xff\r\n'
sha=lambda b:hashlib.sha256(b).hexdigest()

def git_blob(data):
    return subprocess.run(['git','hash-object','--stdin'],input=data,
                          stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                          check=True).stdout.decode().strip()

def dump(path,value):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(value,indent=2,sort_keys=True)+'\n')

def fixture(root):
    old=root/'old';meta=old/'snapshot-provenance'
    (old/NAME).parent.mkdir(parents=True);(old/NAME).write_bytes(GENERATED)
    saved=meta/'published'/NAME;saved.parent.mkdir(parents=True);saved.write_bytes(PUBLISHED)
    manifest={'baseCommit':PIN,'files':{NAME:{'bytes':len(PUBLISHED),'sha256':sha(PUBLISHED),'gitBlobSha':git_blob(PUBLISHED),'savedPath':str(saved)}}}
    dump(meta/'published/manifest.json',manifest)
    receipt={'baseCommit':PIN,'exitCode':0,'publishedManifestSha256':sha((meta/'published/manifest.json').read_bytes())}
    dump(meta/'baseline-verification.json',receipt)
    dest=root/'new'/NAME;dest.parent.mkdir(parents=True);dest.write_bytes(SENTINEL)
    return old,meta,saved,manifest,receipt,dest

def rebind_manifest(meta,manifest,receipt):
    dump(meta/'published/manifest.json',manifest)
    receipt['publishedManifestSha256']=sha((meta/'published/manifest.json').read_bytes())
    dump(meta/'baseline-verification.json',receipt)

def main():
    protected=[Path('/tmp/trine_binary_materializer_6e3577')/n for n in ['refresh_baseline.py','payload_bytes.py']]
    protected += [Path('/tmp/trine_publication_mechanics_6e3577')/n for n in ['promote_one.py','actions.json']]
    protected += [Path('/tmp/trine_blueprint_17d2dba_6e3577/snapshot-provenance')/n for n in ['baseline-verification.json','binary-integration-verification.json','published/manifest.json']]
    protected += [Path('/tmp/trine_blueprint_e097fe1_6e3577/snapshot-provenance')/n for n in ['baseline-verification.json','published/manifest.json']]
    protected += [Path('/workspace/scratch/6e35771f3037/reviews/selection_review/publication-required-sources.json')]
    before={str(p):sha(p.read_bytes()) for p in protected};cases=[]
    with tempfile.TemporaryDirectory(prefix='trine-published-seed-fixtures-',dir='/tmp') as tmp:
        base=Path(tmp)
        old,meta,saved,manifest,receipt,dest=fixture(base/'unchanged')
        oid=git_blob(PUBLISHED)
        assert git_blob(GENERATED)!=oid
        assert seed_unchanged_output(old,dest,NAME,oid,oid,PIN) is True
        assert dest.read_bytes()==PUBLISHED and git_blob(dest.read_bytes())==oid
        assert (old/NAME).read_bytes()==GENERATED and saved.read_bytes()==PUBLISHED
        assert dest.stat().st_ino!=saved.stat().st_ino
        cases.append({'case':'unchanged-index-uses-exact-published-bytes','result':'PASS','targetGitBlobSha':oid})
        old,meta,saved,manifest,receipt,dest=fixture(base/'changed')
        incoming=b'<html>new committed target\r\n</html>\n';new_oid=git_blob(incoming)
        saved.unlink()  # A changed output must not consult its old published copy.
        seeded=seed_unchanged_output(old,dest,NAME,oid,new_oid,PIN)
        assert seeded is False and dest.read_bytes()==SENTINEL
        if not seeded:shutil.copyfile(old/NAME,dest)
        row={'path':NAME,'encoding':'utf-8','content':incoming.decode('utf-8')}
        dest.write_bytes(decode_verified_payload(row,new_oid))
        assert dest.read_bytes()==incoming and git_blob(dest.read_bytes())==new_oid
        cases.append({'case':'changed-output-authenticated-payload-precedence','result':'PASS','targetGitBlobSha':new_oid})
        for kind in ['manifest-hash-bad','manifest-hash-missing','published-sha-bad','published-sha-missing','published-file-missing','published-git-binding-bad']:
            old,meta,saved,manifest,receipt,dest=fixture(base/kind)
            if kind=='manifest-hash-bad':
                receipt['publishedManifestSha256']='0'*64;dump(meta/'baseline-verification.json',receipt)
            elif kind=='manifest-hash-missing':
                del receipt['publishedManifestSha256'];dump(meta/'baseline-verification.json',receipt)
            elif kind=='published-sha-bad':
                manifest['files'][NAME]['sha256']='0'*64;rebind_manifest(meta,manifest,receipt)
            elif kind=='published-sha-missing':
                del manifest['files'][NAME]['sha256'];rebind_manifest(meta,manifest,receipt)
            elif kind=='published-git-binding-bad':
                manifest['files'][NAME]['gitBlobSha']='0'*40;rebind_manifest(meta,manifest,receipt)
            else:saved.unlink()
            refused=False
            try:seed_unchanged_output(old,dest,NAME,oid,oid,PIN)
            except (ValueError,FileNotFoundError):refused=True
            assert refused and dest.read_bytes()==SENTINEL and (old/NAME).read_bytes()==GENERATED
            cases.append({'case':kind,'result':'PASS','destinationUnchanged':True})
    after={str(p):sha(p.read_bytes()) for p in protected};assert after==before
    result={'schema':'trine-published-output-fixtures/v1','scope':'Temporary published-output seeding and refusal fixtures only; no real baseline build, status edit or proof acceptance.','passed':len(cases),'cases':cases,'protectedActualFilesUnchanged':after,'sourceSha256':{n:sha((HERE/n).read_bytes()) for n in ['refresh_baseline.py','payload_bytes.py','published_outputs.py','test_published_outputs.py']}}
    out=HERE/'fixture-verification.json';dump(out,result)
    print(json.dumps({'receipt':str(out),'sha256':sha(out.read_bytes()),'passed':len(cases),'sourceSha256':result['sourceSha256']},indent=2))

if __name__=='__main__':main()
