# Owner repair receipt: boundary representation fixes following 501164

Path: `JainFirst/Unconditional/ContinuationLevelClass/OriginalBoundaryAttachmentFill.lean`.
Old blob: `d013f28e451ec0ac63e9460bdbb5d91bfe55969e`.
Replacement blob: `cb99eff24539accaa1dc3c7ec58b88d37d02c1f8` (678 lines).

Observed source checkpoint: `5011644525f14ad218cbef34bb10669500c19b29`. Hosted run 48567191944 / job 149225103840. Complete raw job log: `08703e90bb4bc25e673d602f8b0e908e346c9ff5` (224,756 characters), fetched and inspected. It confirms the three remaining body errors at old lines 398, 460, and 497, the two deprecated membership names, and the cascading guards. This receipt does not claim that the replacement has compiled.

## Exact changes

- Add `import all JainFirst.StripCompactnessRescaling`, the exact defining module for `complexStrip`. This makes its actual definition available for the existing membership simplification without changing that definition, its theorem statement, or any guard.
- Replace the two deprecated `Set.mem_setOf_eq` names by `Set.mem_ofPred_eq`.
- At the real-part anchor limit, add `shift` to the explicit simplification list, opening the existing local shift alias.
- In the original-map readback proof, derive the literal pointwise coordinate equality `hReal : L (shift n : ℂ) = (shift n,0)` from `Complex.equivRealProdCLM_apply` and the real-cast coordinate projections. Apply that equality in the existing linear-equivalence readback simplification.

These are five source locations, corresponding to the remaining three body errors and two deprecated-name sites reported by the compiler. All seven theorem statements—four private helpers and three public results—were mechanically extracted and checked byte-identical with the old file. The same original maps, clock, signed center and scale, boundary trace, density, and conclusions are retained.

No hypothesis, public theorem, axiom guard, strict linter, or exhaustive inventory is changed. The import-all is limited to the owning module of the concrete definition that the old proof already used.

Independent source review is saved as `0d3b2c4e6a9c263971f0326ca7aa3f82823357e0`. It confirms the exact delta, unchanged statements, pinned membership API, and original defining module.

This final diagnostic binding supersedes live/source-bound owner receipt `ad50c7e17328552bc900570889f26ae16b000c8c`; the replacement source itself is unchanged. Fresh compilation and exhaustive acceptance of the replacement remain pending.
