# Immutable v6 diagnostic feedback

This packet records incremental compiler feedback for proof source
`193c60d08219743fc2ba860c5f354a3ea880b15f`. It does not accept the blueprint action,
the later adopted source, or the consolidated fifteen-origin contribution.

The verification-only helper was commit
`676a443ffa956315c089ea9ee7aa2ce52ee5dba7`, run
[48464064591](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48464064591),
attempt 1, job `148871442058`. The completed job concluded `failure` after it
preserved both diagnostics and a common native checkpoint. Its read-only helper
PR is [#206](https://github.com/gexahedron/unit-vector-flows-lean/pull/206) and must
not be merged.

## Observed compiler result

All three explicitly guarded dependency stages passed: five readout/radius
parents, sixteen moving/gauge parents, and eight relative-section parents. Their
outside import boundaries passed native `--no-build` checks before the unchanged
common wrapper was allowed to build exactly the listed roots. These are
incremental results; no fresh contribution run was performed.

| Owned roots | Result |
| --- | --- |
| `IdentityNative`, `ReferenceGauge`, `ReferenceReadout`, `ReferenceRadius`, `SameTube` | Incremental common-wrapper checks passed |
| `CertifiedTransfer`, `MovingIdentity`, `ReferenceMoving` | Compiler failures on the retained route; raw logs preserved |
| `IdentityCoefficientFeatures`, `IdentityNormalization` | Compiler failures in the superseded research route |
| Nine remaining roots in the old nineteen-root manifest | Blocked at direct import guards; their compilers were not started |

The complete non-owned boundary did not pass. The nineteen-root fresh gate was
therefore not entered, and `Audit` was not accepted. The guard records stable
source inputs and the official Lean 4.36.0 Linux compiler identity, with compiler
SHA256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00` and
ABI key `46bc52e7df9951794fac271d46a5013a`.

## Diagnostic authentication and selective retrieval

The small checkpoint-status artifact `16364361517` was fully downloaded and its
11,129 bytes verified against GitHub SHA256
`d2e9c352e49241a539d34e483f9ff125ca5e0005bf3fe1ab747791140e8e90b5`.
The exact ZIP is retained as `checkpoint-status.zip`; it contains the full
`guard.json`, checkpoint pack status, and pack log.

The large bounded-evidence artifact `16364148010` is 946,488,609 bytes, with
GitHub-reported SHA256
`08191f7cee3c50efc3165542eeaf63efbfcd328e6d69933e9fc55be5008e9ef6`.
The entire ZIP was **not** downloaded or locally SHA256-verified. Its size was
caused by uploading the common driver's toolchain overlay. Public Azure HTTP
Range reads retrieved only 4,867,361 compressed archive bytes and retained 105
diagnostic members totaling 217,973 bytes, skipping 3,443,955,627 logical
toolchain bytes. No native cache or compiler installation is included here.

Every selected member passed ZIP CRC and size checks. The copied guard, all
thirteen build logs and corresponding plans, and all native probe logs also
matched the SHA256 values in the independently downloaded, fully authenticated
status guard. Thus the retained compiler-failure text is bound directly to that
authenticated guard. Other selected diagnostic members have CRC/size and
retrieval provenance, without a claim that the entire large ZIP digest was
locally verified. `selected-receipt.json` marks this distinction per member and
records exact range hashes. It contains no signed download URL.

Artifact-relative diagnostic paths are preserved under `selected/`. The three
retained-route failure logs are:

- `selected/proof-evidence/logs/owned-01-CertifiedTransfer-build.log`
- `selected/proof-evidence/logs/owned-11-MovingIdentity-build.log`
- `selected/proof-evidence/logs/owned-12-ReferenceMoving-build.log`

## Dependency-progress checkpoint

The unchanged common checkpoint writer completed successfully after the failed
diagnostic checks. Native checkpoint artifact `16364940064` has 3,607,579,943 ZIP
bytes and GitHub SHA256
`ad3eb1cb812755e7649541979d64c5239bae600a32b7092849ccebedd3ee7bb3`.
The fully authenticated small status packet reports an inner
`checkpoint.tar.gz` of 3,607,579,585 bytes with SHA256
`1a76ea1f1d73b6a5bfbc4da70dd49f69fe4c9ba6a0c5ed038fe8c7bd3aff0251`.

That large checkpoint has not been locally downloaded or admitted by this
packet. A subsequent hosted receiver must authenticate its exact producer,
outer and inner digests, source marker, compiler/configuration identity, complete
member hashes, and then pass native dependency guards before using it. The
expected producer is this helper's completed failed run at helper commit
`676a443f`, while the checkpoint's proof `source_commit` is `193c60d0`.
This deliberately permits preserved dependency progress from a failed proof
diagnostic job without treating that job as theorem acceptance.

The earlier authenticated donor used by v6 was successful main run
`48169698680`, artifact `16223281123`, source
`8dff0128950400292d98f16e584be93e058ac31e`; its ZIP has 3,599,096,777 bytes and
SHA256 `c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f`.
The selected `donor.json` and `restore-ready.json` preserve the v6 restorer's
reported upstream identity. Independent receipt review and the original
mathematical contract review remain separate gates.
