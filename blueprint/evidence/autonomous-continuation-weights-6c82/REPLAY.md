# Replay the autonomous coefficient evidence

The exact proof source is `64249185c6924e54ab153103e1688ec4a5a0ea0d`. Its Audit change removes formatting indentation while retaining the complete elaborated Expr representation. All seven mathematical implementation files are unchanged from `3f924377866a9811ab9d4de8891e681ade14f1e9`.

The actual controller is `744c6536cb06e1efc184e710bc6bf053339de66e`, run `48219482730`, attempt 1, job `148015680289`. A preparation packet has pending entries for the final primary records, original provider ZIP and verification report. Preparation never establishes proof acceptance.

## Requirements and source checkout

Replay uses Python 3.11 or newer, Git, and the relevant source objects. It does not require a local Lean installation, package checkout or compiled cache. Historical absolute paths inside the original receipts are provenance strings; replay does not read those paths.

The checkout must contain the new proof, original query proof `3f924377866a9811ab9d4de8891e681ade14f1e9`, and adopted-source base `c952a73b297e3bfbe27fb8a72f28eb74abba758b`. The bundled sparse patterns select exactly 1802 Lean sources and nine additional required files.

Set `EVIDENCE` to this directory's absolute path and choose an unused `PROOF_CHECKOUT`:

```sh
git clone --filter=blob:none --depth=1 --no-checkout \
  https://github.com/gexahedron/unit-vector-flows-lean.git "$PROOF_CHECKOUT"
git -C "$PROOF_CHECKOUT" fetch --filter=blob:none --depth=1 origin \
  64249185c6924e54ab153103e1688ec4a5a0ea0d \
  3f924377866a9811ab9d4de8891e681ade14f1e9 \
  c952a73b297e3bfbe27fb8a72f28eb74abba758b
git -C "$PROOF_CHECKOUT" sparse-checkout set --no-cone --stdin \
  < "$EVIDENCE/source-sparse-patterns.txt"
git -C "$PROOF_CHECKOUT" checkout --detach \
  64249185c6924e54ab153103e1688ec4a5a0ea0d
```

A partial clone may fetch missing historical blobs when Git reads them. For offline replay, populate the two differing historical blobs first:

```sh
git -C "$PROOF_CHECKOUT" show \
  3f924377866a9811ab9d4de8891e681ade14f1e9:JainFirst/Unconditional/AutonomousContinuationWeights/Audit.lean > /dev/null
git -C "$PROOF_CHECKOUT" show \
  c952a73b297e3bfbe27fb8a72f28eb74abba758b:blueprint/milestones.json > /dev/null
```

## Replay

Choose unused `REPLAY_OUTPUT` and `REPLAY_REPORT` paths outside both this bundle and the source checkout:

```sh
python3 "$EVIDENCE/replay.py" --repo "$PROOF_CHECKOUT" \
  --output "$REPLAY_OUTPUT" --report "$REPLAY_REPORT"
```

The launcher verifies and materializes exact original bytes in an external temporary directory, then invokes the pinned verifier with every filesystem argument explicit. Each stored file is at most 191 KiB. A provider ZIP larger than that is transported in ordered 128 KiB parts. Larger JSON inputs use a single bounded gzip file. Stored hashes, decoded sizes, complete decoded hashes, ZIP part order and exact boundaries are checked before the verifier runs. `packet-inventory.json` is itself bounded to 191 KiB; oversized packets fail closed.

Add `--preflight` for source-only review; its result remains `accepted: false`. Add `--show-command` to preview arguments without invoking the reviewer. `--work-dir` selects an external temporary parent. Allow space for the reconstructed inputs plus the verifier's outer-member extraction, measured 2 GiB inner-checkpoint limit and a reserve. No replay path depends on the historical scratch directories.

The verifier authenticates actual provider/producer identities, all eight fresh compiler records, all 48 output companions, stable native imports, all actual originating declarations including private/generated ones, and all 21 complete public type representations. Its accepted status is `full-autonomous-coefficient-theorem-evidence-accepted`. Transport inventories do not confer that status; a stored `verification.json` is a prior result that replay independently checks again.

The original source-preservation, 1799-module closure and three-query receipt retain their original bytes and source identities. The query receipt remains attributed to proof `3f924…`. Import-name expectations transfer to the new Audit only after the verifier checks its unchanged complete module/import header and exact reviewed old/new bytes. The new producer still performs native source qualification on all 1802 current sources.

The failed exact-cache warm attempt and the earlier giant-log measurement are retained only as small diagnostic records. Neither failed evidence nor the old 518 MB provider ZIP is needed for this replay. The checked proof retains the original Open blueprint action; any later dependency-graph revision is separate from the theorem and compiler evidence verified here.

`reviewers/public-provenance-reconstruction.json` records the exact source-preservation payload's independent reconstruction from public Git objects and public Actions metadata. The original gzip payload was subsequently approved for publication without changing its bytes. The packet scripts perform no remote writes.

## Measured resource amendment

The actual original provider artifact is 83,185,535 bytes (SHA256 `54f569988f549bc5b6eb2c0ebc75a81b75bb5806f94103251315cecdf36a6fa9`). Its exact 63 inner members total 1,666,634,952 bytes. The three complete audit-bearing logs are retained unchanged; the strict Audit log alone is 549,853,028 bytes. The verifier therefore changes only `MAX_INNER` from 512 MiB to 2 GiB. Every verification function and the complete base reviewer remain unchanged. The original 512 MiB reviewer, actual streamed inventory and resource amendment review are retained under `reviewers/`. Run only one full replay parser at a time and provide memory for the unchanged full-log parser; a roughly 10 GiB host with about 7 GiB available before extraction was the measured environment. This resource amendment is not proof acceptance.
