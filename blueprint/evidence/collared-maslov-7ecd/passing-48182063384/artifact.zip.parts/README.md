# Original GitHub artifact, preserved in raw parts

These five files are ordered byte slices of the original GitHub artifact ZIP for run 48182063384, attempt 1, artifact 16229160114. The first four parts are exactly 1 MiB (1,048,576 bytes); the last is 616,755 bytes. They are neither encoded nor recompressed.

The reconstructed ZIP must be 4,811,059 bytes with SHA256 `2b3967a5723fef6a37bf13e8ec5c302f406f662714aba1a190644eba693413ed`. `index.json` records each part's order, offset, size, SHA256, and the producer's source identities.

Run this from this directory to verify every part and reconstruct the exact ZIP outside the checkout:

```sh
python3 - /tmp/collared-maslov-48182063384-artifact.zip <<'PYCODE'
import hashlib, json, pathlib, sys
index = json.loads(pathlib.Path("index.json").read_text())
output = pathlib.Path(sys.argv[1])
whole = hashlib.sha256()
size = 0
with output.open("xb") as stream:
    for number, part in enumerate(index["parts"], 1):
        assert part["index"] == number and part["offset"] == size
        data = pathlib.Path(part["path"]).read_bytes()
        assert len(data) == part["bytes"]
        assert hashlib.sha256(data).hexdigest() == part["sha256"]
        stream.write(data)
        whole.update(data)
        size += len(data)
assert size == index["artifact"]["zip_bytes"]
assert whole.hexdigest() == index["artifact"]["zip_sha256"]
print(output, size, whole.hexdigest())
PYCODE
```

The original ZIP contains `evidence.tar.gz`, its checksum, and the producer manifest. The archive preserves all 78 inventoried files, including 48 compiled output bodies and `run/strict-inherited.json`. Those larger payloads are preserved here only inside these raw ZIP parts. The nearby readable receipts and raw logs are exact copies for convenient review.

This is the original compiler packet. Independent source, audit, and original-contract acceptance is recorded separately; reconstructing or hashing this packet alone does not grant mathematical acceptance.
