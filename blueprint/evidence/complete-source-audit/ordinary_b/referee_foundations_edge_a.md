# Foundations and edge-a referee

Accept the proposed scope, citation and pruning repairs with the modifications in `referee_foundations_edge_a.json`.

The required remaining correction is `cylindrical-test-curves--common-spectral-weight`: keep this application **Open**. The family theorem at `NativeCylindricalEndsSpectral.lean:140` chooses a new height at155–156. Its fixed-datum helper at74 accepts one P for all ends, whereas the retained aligned references have distinct Pᵢ. The finite-family argument at168–195 can be reused, but no exact exported/checked theorem presently applies it to the already retained Pᵢ. The proposed update preserves a, references, original chords and chosen downstream δ/gaps. It also corrects the quantifier from every possible realized gap to one chosen realized gap family.

Two adjacent evidence bindings should be precise. End nondegeneracy follows by `nondegeneratePair_chordFlow` applied pointwise to each retained Pᵢ/hEnd i, as shown at162–166. Compact-end chord finiteness is the direct projection at `NativeCylindricalEndsAlignedReferences.lean:63–64`. Neither requires selecting a new height; both retain proved status.

The foundations correction from a weighted-state reader to a bounded-value reader is sound. The source small-state theorem requires Fredholmness of its exact S. In its application, take S/background/U once from `TrineSpatialSectionHasIndex:68–84` and apply reader/recovery directly to that S. Do not equate this existential S with the independent existential tube of `exists_trineSpatial_jointCoefficientDomain:114`. A precise witness clarification is provided. Do not add a common-domain dependency on height Fredholm: that would cycle through spatial-sections.

I checked the corrected general graph chart-existence theorem, generic parameter selection, trine relative-section hypotheses, generic fibre Sobolev/compact-multiplier bindings, sphere flow direction and scale conditions, trace character, transversality source hypotheses, exterior barriers, collar bounds and global trace atlas sources. The proposed deletion of `stationary-regularity` and `lifted-collar-family` is justified after their false/unused consumer edges are removed. Applying both proposal files in memory to the base graph leaves no missing dependency IDs or cycles, and neither removed node has a remaining consumer.

No canonical files were edited and no builds or Lean compilation were run. This referees the proposed repairs; it is not a fresh claim to have re-audited every untouched node in those partitions.
