# First repair: authenticated hosted compiler failure

Source: `903467a79ea351582e81f20a6133d4963e01e969`.
Run: [48413017478, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48413017478).
Job: `148693446736`.

The hosted worker restored the compatible cache saved by the preceding run;
the pinned-main fallback was skipped. Package restoration and swap setup
succeeded. The incremental build reached the complete owned Implementation
source and failed after 549.6489 seconds. It did not reach either fresh owned
check. There are no accepted Implementation or Audit output facets.

The full compiler diagnostics are retained in `incremental.log`. The first
remaining error is the missing equality witness for the installed moving
coefficient cast at source line 1333. Later errors concern the retained
vertex parametrization, actual moving-jet properness instances, and native
recovery syntax and data inference. A downstream declaration also reports
an inserted-sorry warning after failed elaboration. This entire run is failed
evidence; none of these outputs is used for mathematical acceptance.

The independent check verifies the provider run, attempt and source binding;
the ZIP size and digest; all 20 ZIP members and 19 manifest payloads; every
frozen source file against its immutable Git object; and the pinned compiler
identity. The small packet was captured immediately, while the runner was
still saving the large cache/checkpoint. `independent-review.json` records
the exact checks and their limits.

Afterward, the job completed with the expected failed conclusion, while all
evidence, cache and portable-checkpoint preservation steps succeeded. The
final provider records and complete job log are also retained here. The new
compatible cache key ends in
`coherent9b02-903467a79ea351582e81f20a6133d4963e01e969-1`.
Portable checkpoint artifact `16341627023` contains 3,600,259,179 bytes; its
ZIP SHA256 is
`7a5611e911a7c09dbfa1e23b085cd0d6e2c9ea8be505ff357ddbf9bd7da733c4`.
This large checkpoint was not downloaded again locally.

## Complete packet preserved in Git

The exact 61,206-byte provider ZIP is preserved as base64 text in
`provider-artifact-16341176178.zip.base64`. Its decoded SHA256 is:

```
16c31efb8ed8d3aa7765bd5906864bf2a2c208a50459ab64b702ca47de404a3d
```

To reconstruct it from this directory:

```bash
python3 - <<'PY'
import base64, hashlib
from pathlib import Path
data = base64.decodebytes(Path('provider-artifact-16341176178.zip.base64').read_bytes())
assert len(data) == 61206
assert hashlib.sha256(data).hexdigest() == '16c31efb8ed8d3aa7765bd5906864bf2a2c208a50459ab64b702ca47de404a3d'
Path('provider-artifact-16341176178.zip').write_bytes(data)
PY
```

This complete packet survives provider artifact expiration and workspace
replacement once this directory is committed. It concerns the current
61 KB hosted failure packet; it does not reconstruct the earlier unpublished
38 MB local evidence archive lost during the workspace restart.
