# Independent original internal occupied-limit compiler delta

File: JainFirst/Unconditional/ContinuationLevelClass/OriginalInternalDiscOccupiedLimit.lean.
Before: 76a48e387635135e39b02d2c3e8bc1a90fc215e9.
Final after: 86e83af56590f09d565d5e7119a5c06d868451d2.
The intermediate e763c7fb6e792bc7e054fb119013150567aa73df is superseded.

I fetched both complete sources and mechanically checked the exact full-file transformation. There are exactly two logical changes.

First, the raw probe convergence proof explicitly unfolds Function.comp_def in the composed signed-coordinate convergence, then uses Tendsto.congr with compact_boundary_physical_offset_involutive at the literal raw expression
((x n - P.center inner (C.select (tau n))) / (C.width i.1 (tau n) : Complex)).
The existing public theorem says the same signed-coordinate map composed with itself is the identity. Its exact source signature was read in CompactBubbleOriginalRootOccupiedSignedFences.lean. Thus the convergence function changes by pointwise equality only; its limit, original coordinates, positive width and clock stay unchanged. Naming the raw expression explicitly also uses the lambda index syntactically.

Second, an unused public universal binder Rmark is renamed _Rmark. Its full readout type, universal quantifier and following body are unchanged, and the proof still introduces and uses its local Rmark. This is alpha-renaming, not removal of a readout premise or a choice of a new readout.

All public propositions are unchanged up to that binder's alpha-renaming, and all guards are unchanged. The two repairs address the reported 07ff run48616290822/job149401978279 composition-normalization error and strict unusedVariables warning. The mathematical/source delta passes. No successful compiler run, fresh phase, or exhaustive acceptance is asserted here.
