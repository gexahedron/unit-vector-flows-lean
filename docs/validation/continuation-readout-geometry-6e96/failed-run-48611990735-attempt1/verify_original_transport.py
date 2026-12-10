"""Verify the complete original artifact and literal job without writing output."""
import base64, hashlib, io, json, pathlib, zipfile

ROOT = pathlib.Path(__file__).resolve().parent
def digest(data):
    return hashlib.sha256(data).hexdigest()
def original_parts(rel, encoded=False):
    manifest = json.loads((ROOT / rel / "manifest.json").read_text())
    parts = []
    for record in manifest["parts"]:
        data = (ROOT / record["path"]).read_bytes()
        assert len(data) == record["bytes"] and digest(data) == record["sha256"]
        parts.append(data)
    joined = b"".join(parts)
    data = base64.b64decode(b"".join(joined.split()), validate=True) if encoded else joined
    assert len(data) == manifest["bytes"] and digest(data) == manifest["sha256"]
    return data
archive = original_parts("original-zip", True)
job = original_parts("full-job-log")
with zipfile.ZipFile(io.BytesIO(archive)) as z:
    names = z.namelist()
    assert len(names) == 19 and len(set(names)) == 19
    for name in names:
        assert not pathlib.PurePosixPath(name).is_absolute()
        assert ".." not in pathlib.PurePosixPath(name).parts
        assert z.read(name) == (ROOT / "readable" / name).read_bytes()
print(json.dumps({"original_zip_bytes":len(archive),"original_zip_sha256":digest(archive),
    "all_original_members_exact":19,"original_job_bytes":len(job),
    "original_job_sha256":digest(job),"acceptance":"none; failed before fresh gate"}))
