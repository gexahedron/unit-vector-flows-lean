# Independent review: geometry035be signed-probe repairs

Result: PASS for the bounded source repairs. No correction requested. This is an independent source/diagnostic review; the replacements remain subject to a new compiler and strict-audit run.

## Evidence and candidates

Executed commit: 035be677e113bfc8c5a4f16e5f58c9438787feaa.
Run/job: 48763347533 / 149908658688.
Complete diagnostic packet: 3d68cf987d88e9dbf2df7a99b56e4e503c3c9d1e.
Raw SHA256: 54519c41c33be76cf251ee1602211ba678c27fa0c568c2a066b9efafdefd151d.
Owner receipt/machine: 26d086eb0fa6f843efd800fe3a4cc45503305743 / 164f6ad4f9607c017b64ca2594c4abbbb678b6dd.
Independent exact checks: 69d3ca46328b21c9c835e2cfa18eb354a7822e98.

| Source | Executed blob | Replacement |
| --- | --- | --- |
| CompactOriginalInternalSignedProbeLimit | fcd9c3e0a5df0d023982079b8a15f6119cfb3a25 | aa3acaba5f2672bda78dfa5d293cb81bc3cd8f11 |
| CompactOriginalSignedRootProbeLimit | eb3e82ab5850e9aee5af51a8a5ad385cfa76eaf6 | f2c689407405e143420e50194c3a80e1b411aebc |

## Independent review

I fetched all four complete source blobs, read both full candidate files and both complete owned diagnostic blocks, and verified exact reversible equality at one proof expression per file. The complete source headers were compared through the actual outer proof delimiter, including their target let-bound selectors and readout. Both headers are unchanged, as are all imports, section binders, options, guards, axiom-print tails and other proof bytes.

Both actual diagnostics retain points k j = some(offset top(offset top v)) where points k j = some v is required. In each source, z is definitionally offset top v. The new proof applies the existing involution at the explicit v, lifts that equality through Option.some with congrArg, and composes it with the same hj using Eq.trans. The equality direction is correct. It neither changes the recorded old-chart point nor replaces the finite exceptional set.

I independently fetched the two defining primaries at the executed source. CompactBubbleOriginalRootOccupiedSignedFences.lean, blob38191c084e5fcbd6809b91d756c075ff7f1112c1, defines compact_boundary_physical_offset_involutive(top) as Function.Involutive of the same offset. CompactBubbleComparableBoundaryActualSmallerProbe.lean, blob4daa7456e893bfa2d6ce2e44b41fa3c586465506, defines that offset as if top then -z else z. The surrounding unchanged proof already uses the same explicit involution at v.

The internal theorem still compares every direct child at the same recorded parent site; the root theorem still compares every original root. Original packet, widths, supplied readout, strict clocks, physical map values and convergence targets remain exact. No material definitions or new declarations are introduced.

The independent machine reports both header-hash conventions precisely: inventory headers omit the outer assignment token, while the owner's header digest includes the trailing space and :=. Both complete forms match; there is no target-let truncation or source discrepancy.

The failed run never entered strict validation. No compilation, acceptance, branch/workflow/control mutation, or action-status closure is claimed by this review.
