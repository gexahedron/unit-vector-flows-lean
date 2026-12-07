# Equation-passage source-execution archive

This directory preserves the exact GitHub Actions evidence ZIP for source commit `e0c3591d69ed3b004d06b60526d035153b4f7655`, using the repository's existing ordered binary-parts format. The original ZIP is **7,014,421 bytes** with SHA256 `60777d0dc86b43152459c857f9cd73e7b52215af8244e666cea69ea6efb62708`.

The ZIP is physically stored as 27 files in `evidence.zip.parts/`. There is no directly stored `evidence.zip` at the logical archive path. The parts manifest has SHA256 `a7d7d380ebfac7d82b0a150fdaeea04192098251fe149dbc8bb60e0ef2b2cc2d`.

## Reconstruct the original bytes

From the repository root, use a new output path under an existing directory:

```bash
out=$(mktemp -d)
python3 blueprint/evidence/trine-validation-6e3577/archives/reconstruct_evidence_file.py \
  --manifest blueprint/evidence/trine-validation-6e3577/archives/equation/evidence.zip.parts/manifest.json \
  --manifest-sha256 a7d7d380ebfac7d82b0a150fdaeea04192098251fe149dbc8bb60e0ef2b2cc2d \
  --output "$out/evidence.zip"
```

The helper verifies the exact parts inventory, order, offsets, individual sizes and hashes, then the complete reconstructed size and hash. It refuses an existing output. The helper is an unchanged copy of `blueprint/evidence/cylindrical-isolated-index/multipart/tools/reconstruct_cylindrical_file.py` at commit `e4cfc4eccfd9864045137615463a9e8683d8e4fe`, with SHA256 `94ab482cb2c36d98e3f99fb553f3bc7bfc67b9a05873099d0357f710733a51e9`. Local reconstruction has already reproduced the original archive byte for byte.

## Producer and acceptance status

The producer is [run 47903016041](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47903016041), attempt 1, successful equation-passage job `146920592195`, artifact `16107101846`. GitHub's artifact digest equals the original ZIP SHA256 above. The original provider artifact expires on 2027-01-06; these committed parts preserve its bytes independently of that expiry.

The unchanged [source-provenance.json](source-provenance.json) records the authenticated producer identities, successful job, reconstruction, and the pre-publication observation. Its `PREPARED_LOCALLY_NOT_PUBLISHED` field is historical: the enclosing archive commit publishes the prepared files. At preparation of this archive commit, the overall producer run was still in progress while the selection job compiled.

**Archival publication is not proof acceptance.** The fresh equation job and exhaustive audit passed, but the completed-overall-run gate, full independent artifact review, current-main compatibility review, and fresh publication CI still govern acceptance. This archival commit changes no mathematical source, action contract, action status, or active workflow. Use the frozen checker described in the parent README with independently authenticated completed-run context.
