# Preserve the accepted original evidence archive

This push-only, separately scoped workflow preserves one original GitHub Actions ZIP on the owned reviews branch. The concrete manifest binds the independently accepted six-origin proof at 576933834715f3dc39a792706dbe82c019bd8ff1, successful run 48505660148 attempt 1, artifact 16384824343, its exact size and SHA256, and review-branch parent 0fd33147b4c0060eb796b1dbf5f6c143a1916873.

The accepted_readback_sha256 is the combined independent six-origin acceptance report (521f7fb4c1e90a840dce2577c96641b997b3be8595e06742eeca20f3aaa1b03b). The narrower original byte/output readback has SHA256 09129c7df5a1a08df8d6d1be887a59bf6d4486c7571cddb8465475fd6cc7c57c; the independent complete DAG readback has SHA256 47189d5ce64e68b8dafbd0851047f372cf75b13f0c692a3df4eefe38509b9b26. These reviews predate publication; the publisher does not perform or grant mathematical acceptance.

The script authenticates provider provenance, verifies the whole original ZIP and CRCs, checks the remote blob byte-for-byte, and verifies that the resulting tree adds exactly the new owned ZIP path. The only permitted ref update is a non-forced child of the exact reviewed reviews-branch parent. A race, existing destination, mismatch or failed API operation stops publication without retry. The proof branch and main are untouched. The workflow runs no Lean process and changes no proof or blueprint status.

The seven-origin consumer remains separately under validation. This six-origin preservation does not imply acceptance of that consumer or its 24+1+1 Audit. A later accepted archive requires a new concrete manifest and independently reviewed parent/artifact bindings, using the unchanged publisher source.
