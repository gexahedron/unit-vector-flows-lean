# Independent boundary chart inverse-readback compiler delta

File: JainFirst/Unconditional/ContinuationLevelClass/OriginalNativeBoundaryNeckWholeMark.lean.
Before: 8c8a770cc6dac5a75e461c2478db6cebb093e7c0.
After: 8cbc968f07f53bb5a435de523a9105ee14ef1cfa.

I fetched the complete replacement and mechanically verified that the entire file differs only by replacing the explicit change plus rewriting block with:
exact (congrArg (fun y : M ↦ y ∈ Vmark) (ψ.left_inv (hSource hz))).mp hh

The same source certificate proves u z belongs to the chart source. The existing chart left-inverse equality therefore identifies ψ.symm (ψ (u z)) with u z. Applying membership in Vmark to that equality gives an equality of propositions. Equality.mp transports the already proved hh in the correct direction to the original value's membership. The pinned PartialHomeomorph/PartialEquiv left_inv signatures were checked directly in the local mathlib sources.

This removes tactic pattern matching across partial-equivalence coercions; it does not change the chart, target neighborhood, localization outputs, map, domain, source certificate, or theorem proposition. Every public statement and guard remains byte-identical. The delta is faithful to the reported 07ff run48616290822/job149401978279 compiler goal. This is independent source review, not a successful compiler or exhaustive fresh audit claim.
