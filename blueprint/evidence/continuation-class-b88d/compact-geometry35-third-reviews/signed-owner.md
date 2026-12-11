# Geometry035be signed-probe compiler repairs

These are two bounded proof-only candidates for the actual failed geometry run48763347533/job149908658688, executed source035be677e113bfc8c5a4f16e5f58c9438787feaa. Complete diagnostic packet3d68cf987d88e9dbf2df7a99b56e4e503c3c9d1e binds raw SHA25654519c41c33be76cf251ee1602211ba678c27fa0c568c2a066b9efafdefd151d. The run did not enter the strict phase.

| Owner | Executed source | Repaired candidate |
| --- | --- | --- |
| CompactOriginalInternalSignedProbeLimit | fcd9c3e0a5df0d023982079b8a15f6119cfb3a25 | aa3acaba5f2672bda78dfa5d293cb81bc3cd8f11 |
| CompactOriginalSignedRootProbeLimit | eb3e82ab5850e9aee5af51a8a5ad385cfa76eaf6 | f2c689407405e143420e50194c3a80e1b411aebc |

## Exact failure and correction

I read both complete sources and both complete owned diagnostic blocks. At lines141 and129 respectively, the previous simp expression leaves
`points k j = some (compactBoundaryPhysicalOffset top (compactBoundaryPhysicalOffset top v))`
where `points k j = some v` is required. The only later owned errors are the corresponding guard cascades.

Each file receives the same single replacement:

```lean
      have hj' : points k j = some v := by
        exact hj.trans (congrArg (fun w : ℂ ↦ some w)
          (compact_boundary_physical_offset_involutive top v))
```

This replaces only the previous one-line `simpa only [z,compact_boundary_physical_offset_involutive top] using hj`. The local `z` is definitionally the signed offset of `v`. The applied involution yields the exact equality from the twice-offset value to `v`; congrArg lifts it through Option.some, and trans composes with the already-proved actual source membership. No simplifier recognition of the Function.Involutive wrapper is needed.

## Primary-source binding

At the executed commit I fetched and read:
- CompactBubbleOriginalRootOccupiedSignedFences, blob38191c084e5fcbd6809b91d756c075ff7f1112c1: `compact_boundary_physical_offset_involutive (top : Bool) : Function.Involutive (compactBoundaryPhysicalOffset top)`.
- CompactBubbleComparableBoundaryActualSmallerProbe, blob4daa7456e893bfa2d6ce2e44b41fa3c586465506: the offset is literally `if top then -z else z`.

The existing proof immediately above the repaired region already applies this same involution explicitly at `v`. The new argument uses that exact public API and keeps the original source point, packet, finite excluded set, readout, strict clock and all-root/all-direct-child comparison family.

## Preservation and limits

Exact reverse substitution reproduces each entire executed file byte-for-byte. Both complete public theorem headers, section binders, imports, options, namespace declarations and guard/axiom-print tails are unchanged. No declarations or material definitions are added; both files contain only their existing public theorem. Neither the analytic hypotheses nor the conclusions change.

Machine change/hash record: 164f6ad4f9607c017b64ca2594c4abbbb678b6dd. It includes both source SHA256 values, UTF8 byte counts, UTF16 metadata lengths, exact old/new edit text, header digests and guard-tail digests.

The candidates are saved immutable blobs only. No Lean build, branch/workflow/control mutation, acceptance claim, weakened guard, or admitted proof is included. Independent review and an actual rerun remain required.
