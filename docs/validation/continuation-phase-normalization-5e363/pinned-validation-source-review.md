# Independent review of deterministic phase validation transport

Reviewer: `/root/claims_audit`, 2026-12-10. This review covers the cache bootstrap,
dedicated validation workflow, and evidence extraction changes. The reviewer did
not author those files. Result: **PASS for execution and evidence transport**.
It is not a mathematical acceptance record or a claim that the pending full
build has succeeded.

## Exact reviewed sources

| File | Git blob | SHA256 |
| --- | --- | --- |
| `tools/lean/continuation_phase_bootstrap_5e363.py` | `28b1c1fa453523713887812f2f90bd99c8320bc2` | `98d63926ae44c8e899b7fdec17351f087b92bbe12ccedf9cb60248a59065e077` |
| `.github/workflows/continuation-phase-validate-5e363.yml` | `c474a94f821ede398aa75c4015a89da8a3dd6e86` | `2dd3e76472b281b188138c092bc4a174ae1951e2d98541eb4202f52c3ae02f4f` |
| `tools/lean/continuation_phase_extract_5e363.py` | `55a2d6065821cc46b07903b166f74c5ad54c8e68` | `c1363c09f81e49ac7d0b46b1be7c66dbd6570e67812f3bc4fad7152752a05739` |

The final workflow adds exactly two `include-hidden-files: true` settings to the
previously reviewed blob `63e7fc40b707da53ca326585434f3628d3b5030e`; removing those
two lines reproduces that blob byte for byte. This preserves the nested
`sources/.github` producer-workflow snapshot and the seed evidence directory.

The common controllers are unchanged: `ci.py` SHA256
`8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be`
and `lean_gate.py` SHA256
`83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e`.
Their Git blobs and the exact nine-root contribution manifest are checked by
the bootstrap guard on every invocation.

## Producer and cache binding

Independent GitHub reads confirmed that donor run `48465693178`, attempt 1,
is a completed failed run of `.github/workflows/lean-ci.yml`, triggered by
`pull_request` on the same repository and our exact branch. Its immutable head
is `8d9a6d47b5401eefe9695b69b33f4f15268f6c2b`. The previously captured complete
job log binds its executed merge to
`53ce857c729f12e2e349065034b47130d76cd1e5` and reports the same TAR digest, byte
count and 83,024-file inventory pinned by the helper.

Independent artifact metadata agrees with artifact `16364115607`, named
`lean-checkpoint-1`, size 2,793,855,239 bytes, ZIP SHA256
`bb773381d47eae2a995b8be901ff215e2e5272cc3ce4de95a8420b9eac79bf8d`.
The helper verifies the downloaded ZIP, its exact two-member inventory, the
checksum declaration, and the 2,793,854,881-byte TAR with SHA256
`ccb49cba9c88a1313be281ef92136bac1be8625f56df653fe1f1c77444a0673b`.
It checks the marker's executed source, complete producer tuple, compiler hash
and ABI `46bc52e7df9951794fac271d46a5013a` before calling unchanged
`ci.py restore --sha256`.

The unchanged restore implementation validates the complete member inventory
and each checksum, requires exact current compiler/configuration identity,
rejects traversal, duplicate, symlink and nonregular members, and authenticates
the entire archive before moving any staged file into the cache. Restoration
starts with an empty private cache destination. The authenticated outer ZIP is
deleted before restoration; the temporary TAR is deleted afterward. Failed
donor status is explicitly recorded as dependency progress, never proof credit.

## Fresh validation and byte-preserving evidence

The job runs only for PR 216, the exact same-repository head branch, and the
same-repository base. It uses read-only contents/actions permissions, disables
checkout credential persistence, does not cancel other jobs, and changes no
peer source or shared controller. Its original contribution manifest determines
exactly Core, SequenceRoots, PhaseReturn, Domain, ReferenceDerivative,
ReferenceIntegral, Native, Audit and AuditScan. The scope guard checks the
action, source commit, all nine source hashes, roots and audits.

The compiler invocation remains unchanged `ci.py build --fresh --jobs 1`.
The common fresh gate excludes owned cached outputs, freshly elaborates all
nine roots with warnings treated as errors, and records stable source,
dependency, output and log hashes. Neither successful restoration nor an
incremental cache receipt can satisfy that gate.

The inline packet is generated only after successful build and checkpoint
steps. It reuses the previously reviewed archive inspection and strict-record
validation: every archived member is authenticated, selected run files are
saved as exact bytes, all nine fresh receipts must pass, source/configuration
hashes are checked, and unreceipted owned outputs are rejected. The selected
producer workflow is now a mandatory pin constrained to the two explicitly
reviewed paths; its exact executed source and the dedicated helper sources
are included. Seed provenance is also uploaded separately because common
checkpoint packing retains only the latest compiler run.

The inline producer is still running at packet creation. The report states
this explicitly and grants only evidence transport. Final acceptance must
independently bind the completed successful GitHub run/attempt, executed
source, uploaded artifact digest and complete exported audit records. The
report's file inventory covers the payload before the report itself; the
final artifact digest must bind the complete packet. No new proof-acceptance
shortcut was found.
