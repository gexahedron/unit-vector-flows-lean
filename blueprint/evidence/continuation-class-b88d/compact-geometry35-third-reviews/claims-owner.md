# Geometry second-run repair: compact mixed root and parent certificate

Status: source-only compiler repair candidates. The executed source failed before strict validation. These replacements require independent review and a new run; this note makes no compilation or action-completion claim.

## Exact evidence

Repository: gexahedron/unit-vector-flows-lean.
Executed source: 035be677e113bfc8c5a4f16e5f58c9438787feaa.
Run/job: 48763347533 / 149908658688.
Complete primary diagnostic packet: 3d68cf987d88e9dbf2df7a99b56e4e503c3c9d1e.
Raw SHA256: 54519c41c33be76cf251ee1602211ba678c27fa0c568c2a066b9efafdefd151d.
Exact source/hash/change-region checks: 4b2aad0a82aa5003d1e34505846a4626df77631f.

## CompactOriginalMixedRootJunction

Path: JainFirst/Unconditional/ContinuationLevelClass/CompactOriginalMixedRootJunction.lean.
Old blob: 9621e5a3281bef03cbee6c4db7a24d01dc3bf460.
Replacement: 6f469465d9c7e2360185c35932e9f51d79932b44.

The actual line 114 error leaves the applied Function.Embedding structure in the hypothesis, with pivot + signed offset, while the target has signed offset + pivot. The sole proof-region replacement copies hSigned z to hz, exposes that exact application with a typed change, and uses add_comm to identify the same complex sum. The pivot remains the original conditional +I/-I; no point, finite set, selector, or convergence target changes.

Primary defining source was fetched at the executed commit: CompactBubbleBoundaryRootMixedCleanBranches.lean, blob 69af2af6216881181da22e9a2f8f74ddf3508251, lines 49–51. Its exposed compactMixedBoundaryOffsetEmbedding is literally fun z => pivot + compactBoundaryPhysicalOffset top z. Thus the change is a definitional readback, followed only by commutativity. No new import is required.

## CompactOriginalParentJunctionCertificate

Path: JainFirst/Unconditional/ContinuationLevelClass/CompactOriginalParentJunctionCertificate.lean.
Old blob: 5a2370e616d37422f05a5ddbec9be929d261cd4e.
Replacement: bde6faa225dce3fcef67d0ce5a16b45c68352f23.

The complete line 83 diagnostic reports hOutside : Nat -> Complex where the all-child exterior proposition is required. ParentExteriorJunctions already has a let physical between the slow-width hypothesis and that exterior hypothesis. The only edit inserts _physical before hOutside in the proof's intro sequence, naming the existing let. The subsequent application of h at the same composed clock is unchanged. This adds no quantifier or premise.

## Preservation and verification

Both complete original files and both complete emitted diagnostic blocks were read. Each change is unique, and exact full-file forward and reverse substitution equality was checked. Both saved replacement blobs were fetched back and matched the prepared source.

All three complete public source headers are byte-identical: two theorems and the ParentExteriorJunctions abbreviation. Its entire material declaration remains byte-identical, SHA256 280b2dde9c075613abfaa3919790180734b5f38ed5e7885dea0e6a1cc94c457a. Imports, options, axiom prints, guard text and every other source byte are unchanged. Existing guards remain required; the executed sorryAx messages are dependency/proof-failure cascades, not accepted results.

No ref, workflow, control, public-contract, material-body, or status mutation was performed. No expanded inventory was published.
