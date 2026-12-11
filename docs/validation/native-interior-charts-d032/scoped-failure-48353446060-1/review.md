# Independent review of the first scoped hosted failure

## Finding

Run `48353446060`, attempt 1, failed while building `AuditD032` in the ordinary
incremental phase. The exact diagnostic is:

> Required native-interior-stratum head has the wrong declaration kind:
> JainFirst.Unconditional.NativeInteriorCharts.baseLocalFullnessManifold

The audit incorrectly expected a definition for a proposition-valued local
instance. The pinned Lean elaborator emits a theorem declaration for such an
instance. This is a mistake in the audit inventory, not a reported failure of
the mathematical implementation. The log records successful incremental builds
of all 18 implementation modules before the audit failed.

The dedicated fresh phase never started. There are **zero fresh owned-root
receipts** in this artifact, no strict inherited inventory, and no fresh owned
outputs. Six complete ConsumerD032 public type rows were emitted before the
audit stopped. There are zero contract-body rows, zero recursive-axiom rows,
zero origin summaries, and no total summary. This is failed evidence and does
not complete the original action or its exhaustive audit.

## Authentication

The reviewer fetched the provider run, artifact record and complete job log
independently, then downloaded and authenticated artifact `16316276638`.

| Object | Bytes | SHA256 |
| --- | ---: | --- |
| Provider ZIP | 73,594 | `76a6795b13b5dd63e78211e1895acc5e2b6b66cd408fd7ac02daec983420ed2d` |
| Inner evidence tar | 64,089 | `a91a96f83aa0f2764a9202e6489672924c727f57e26e4a9943cced64ae89a607` |

All 33 regular archive members were checked for unique safe paths. The 32
listed payloads contain 277,286 bytes and match every manifest length and
SHA256. The outer and inner manifests agree, as does the archive checksum file.
All 26 pinned source/control files and all 19 planned root source hashes match
the actual archived bytes. The plan and summary agree with the manifest's
compiler identity, source commit, roots, audit root and failed status.

The checked integration commit is
`822f84f668cd26027829b4ab3c98b9b072c6219b`. Its independently fetched Git commit
record has parents `b93f2127ba0af9d8d678be5d6c0066e0428a0a08` and
`a63c37152bf9c3b401297d71cbd686c0feeeb43b`, matching the checked base and fixed
PR head. The evidence includes the donor receipt for the pinned full checkpoint.
Packaging and incremental-cache preservation succeeded after the build failed.

`review.json` preserves the full six actual public types, implementation build
names, exact failure, source identities and hashes of the provider/origin/log
files. The original source and control bytes remain in `evidence.tar.gz`.

## Source correction reviewed independently

The corrected audit at SHA256
`38b7b4db406f3338ebd52d1f125eeb5c645f7f5f427445cc71aa8c0a73d6aa2e`
retains the same 18 origins, 48 public names and owners, and all 18 expanded-body
members in the same order. Only the expected kernel kinds of the three named
proposition instances change. The census is 31 theorems, 15 definitions, one
inductive declaration and one constructor. All 15 definition bodies and the
three named instance proof bodies remain mandatory.

The reviewer compared the fix directly with the authenticated old audit.
Theorem-body access is restricted to exactly the three named instances;
all other contract bodies must be definitions. Closed-expression checks, full
type/body printing and truncation rejection remain. The exhaustive scan of
actual origins, private/generated declarations and recursive Std3 axioms is
byte-identical. All 18 mathematical implementation files are unchanged.

The source correction is approved for fresh execution. This review does not
claim that the corrected audit has run successfully. The action remains Open.

## Second queued run

The separate compact record in `../scoped-failure-48367592712-1/` confirms the
same audit error and exit 1 for the later queued run at head
`0c892da4af8261fda356206fa5a5e40a8273ff11`. Its provider identity, artifact metadata
and exact job-log diagnostic were read independently. Its archive was not
downloaded or replayed a second time; no additional fresh success is inferred.

## Narrowed job-log publication

Automatic publication review rejected the complete hosted job log because it
contains operational runner and environment metadata beyond the compiler
evidence. The unchanged original is retained locally with SHA256
`94c1662a94cb4b4f18a729a33221081886791a6adbf49726bab9b20937407b16`; it is not included in this repository checkpoint or its published ancestry.
`provider-job-diagnostic.json` preserves the exact compiler failure, public
producer identifiers and exit status. The authenticated evidence archive and
its incremental compiler log remain unchanged. This publication narrowing
does not alter the failure finding, source correction or acceptance limits.
