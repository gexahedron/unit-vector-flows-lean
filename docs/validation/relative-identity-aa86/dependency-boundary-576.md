# Next bounded dependency boundary

Status: **source plan only; no cache or compiler admission**.

This report reads implementation source at `576335567cfbab6c7ae0edb553759626f8b4b704` and compares it with helper v6 at `676a443ffa956315c089ea9ee7aa2ce52ee5dba7`. The current helper/run remains unchanged and pinned to `193c60d08219743fc2ba860c5f354a3ea880b15f`. No Lean/Lake command or cache write was performed.

The complete Git blobs, SHA256 hashes, import clauses and boundary classifications are in `dependency-boundary-576.json`.

## Existing bounded stages

All source blobs and direct import lists in the existing **5 / 16 / 8** warmup stages are unchanged at 57633556. All nineteen original identity implementation sources are also unchanged between the v6 proof pin and that source. The only changed member of the v6 control's 49 source records is Audit, whose scope was enlarged by adoption and is now being consolidated to 15/89/13.

The accepted moving-section supplier adds nine unmodified implementation dependencies. They are separate from the two modified moving-attachment modules, which remain owned fresh roots.

## Additional nine-module stage

The following order is topological; all names have prefix `JainFirst.Pairwise.`:

1. `NativeRelativeContinuationSectionJointReadout`
2. `NativeRelativeContinuationSectionMovingNormalize`
3. `NativeRelativeContinuationSectionMovingCoefficients`
4. `NativeRelativeContinuationSectionMovingZero`
5. `NativeRelativeContinuationSectionMovingReferenceGeometry`
6. `NativeRelativeContinuationSectionMovingReference`
7. `NativeRelativeContinuationSectionMovingReferenceTransport`
8. `NativeRelativeContinuationSectionMovingEndJets`
9. `NativeRelativeContinuationSectionMovingReferenceSelected`

The proposed stage has exactly nine allowed module targets. It has no owned identity module among its internal or direct stage parents. It belongs after the existing bounded stages and before the active owned-root build.

## External cache boundary

These nine modules have sixteen distinct direct parents outside the stage. Five are targets in the existing 5/16/8 stages. Five more were already direct external parents of the v6 control. The remaining six newly exposed direct external parents are:

- `JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation`
- `JainFirst.Native.SpatialRelativeWeakEquation`
- `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout`
- `JainFirst.Pairwise.NativeSelectedContinuationSectionMovingFrame`
- `JainFirst.Pairwise.NativeSelectedContinuationSectionSelectedEndJets`
- `JainFirst.Pairwise.NativeSelectedContinuationSectionTangents`

Their exact source records and their own direct import lists are included in the JSON. Their appearance here does **not** assert that they are uncached, cached, compiler-accepted at the current inputs, or admissible for cold rebuilding. Every external parent and its imported facets must first have qualified source/ABI-compatible cached outputs. If a no-build check exposes another missing module, the bounded stage must stop and report it. These six are not silently included in a cold-build allowlist.

## Future helper shape

After root commits the reviewed consolidation, a future helper can be repinned to that actual source with:

- the original 29 bounded warmup modules;
- these nine additional accepted-supplier targets;
- fifteen owned implementation roots and one exhaustive Audit;
- **54 exact source/control records** in total;
- a **16-root fresh proof scope**, with 89 required public heads and 13 expanded bodies.

The old nine unused owned modules are removed from the active control map. The five newly owned adoption/attachment modules are added. Audit and manifest bindings must be regenerated from the actual consolidation commit; the JSON identifies the local candidate Audit hash without presenting it as a committed proof pin.

The current v6 control files and run are not expanded. Reusable successful progress still requires source/input verification. The future build must use the unchanged common strict checker and retain independent artifact, full-origin audit and mathematical contract review.
