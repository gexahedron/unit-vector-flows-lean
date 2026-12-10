import hashlib, importlib.util, json, os, stat, zipfile
from pathlib import Path
ROOT = Path(os.environ["F15F_REVIEW_ROOT"])
SOURCE = os.environ["F15F_PROVIDER_SOURCE"]
RUN = os.environ["F15F_PROVIDER_RUN"]
EXPECTED = {
 ".homotopy-blueprint-f15f/render-packet.json.gz",
 ".homotopy-blueprint-f15f/render-index.json",
 ".homotopy-blueprint-f15f/render-receipt.json",
 ".homotopy-render-blobs/blob-transport.json",
 ".homotopy-atomic-publication-f15f/publication-result.json"}
def fp(data):
 return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),
 "git_blob_sha1":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}
artifact, = json.loads((ROOT/"provider-artifacts.json").read_bytes())["artifacts"]
raw = (ROOT/"provider-artifact.zip").read_bytes()
assert len(raw)==artifact["size_in_bytes"] and "sha256:"+hashlib.sha256(raw).hexdigest()==artifact["digest"]
with zipfile.ZipFile(ROOT/"provider-artifact.zip") as z:
 infos=z.infolist()
 assert len(infos)==len(EXPECTED) and {i.filename for i in infos}==EXPECTED
 assert sum(i.file_size for i in infos)<=96*1024*1024
 for info in infos:
  assert not info.is_dir() and not stat.S_ISLNK(info.external_attr>>16)
  dest=ROOT/info.filename
  dest.parent.mkdir(parents=True,exist_ok=True)
  dest.write_bytes(z.read(info))
uploader=ROOT/"uploader.py"
assert hashlib.sha256(uploader.read_bytes()).hexdigest()=="9612f84af2dba5184b1ba320bc5f826671aa0214817534bc662128af24b3b6bf"
spec=importlib.util.spec_from_file_location("f15f_exact_uploader",uploader)
module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
os.environ["GITHUB_RUN_ID"]=RUN;os.environ["GITHUB_RUN_ATTEMPT"]="1"
files=module.prepare_render(ROOT/".homotopy-blueprint-f15f",SOURCE)
assert len(files)==17
mapping=json.loads((ROOT/"expected-object-map.json").read_bytes())
assert mapping["files"]=={p:fp(b) for p,b in sorted(files.items())}
transport_raw=(ROOT/".homotopy-render-blobs/blob-transport.json").read_bytes()
assert fp(transport_raw)==mapping["receipt"]
transport=json.loads(transport_raw)
assert transport["files"]==mapping["files"] and not transport["check_only"]
for path,data in files.items():
 dest=ROOT/"outputs"/path
 dest.parent.mkdir(parents=True,exist_ok=True)
 dest.write_bytes(data)
print(json.dumps({"zip_members":len(EXPECTED),"validated_objects":len(files),"output_bytes":sum(map(len,files.values())),
 "publication_result":json.loads((ROOT/".homotopy-atomic-publication-f15f/publication-result.json").read_bytes())},sort_keys=True))
