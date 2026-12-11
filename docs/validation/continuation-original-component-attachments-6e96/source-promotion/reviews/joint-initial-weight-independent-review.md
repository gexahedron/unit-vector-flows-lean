# Independent review: joint initial weight selection

Source/API/math PASS; compiler acceptance pending. Reviewer: /root, independently of author, 2026-12-10.

Candidate: 4b4eae62404d01f8d6033a27dbf38b6c3a45648d. Owner: NativeCylindricalBaseModelJointSelection.lean. Complete source read: 4621 bytes; SHA256 500bbe869412e3299ebebf5f7b0297c0f56b981cfe97e78defd54637f78b3799; Git blob fb2e75030ccf8b2b31458e6abfc48c121c7a7f7e.

At historical base 5cdc32f0f225d0a49e8c075f48a25482bbd55143, I read both complete direct inputs: NativeCylindricalCommonWeightPicker (11824 bytes; SHA256 47f24fc935199a9b0659336044bf0963e40009ee26669e8e7e32ceaa2962775a) and NativeBaseStageRetainedInverseWeight (7634 bytes; SHA256 9ae91f2f89da331b45c716987b862e9b45d2ff0953fe57eb8ea9f1855c9afb4f). Separately checked the selector declaration/proof and packet context in NativeBaseStageOriginalPacket (5764 bytes; SHA256 674fe0ad85658ab8b12b67d7693b9e03aed41072aada08c3867ae1c08f5c4247).

## Proof and quantifier check

The complete cylindrical cap returns beta>0 before quantifying over every positive delta<beta and every F,aL. BaseModelWeightCap likewise supplies baseCap>0 before F,aL,axes or the ordinary family are selected. Its complete contract supplies each original empty-stage chord's normalized neck model, invertible for every real weight with absolute value below the cap. Spectral admissibility alone is not substituted for that operator statement.

The minimum of these two positive caps is positive. The candidate invokes originalLocalPacket_selector exactly once below that minimum. Its strict bound gives delta<beta and delta<baseCap. Applying the already fixed cylindrical cap to the identical delta,F,aL produces the full cylindrical certificate. The final conjunction retains the entire hPacket, the full cylindrical predicate, the original BaseModelWeightCap and the strict base bound. Delta remains positive, permitting abs_of_pos in later base-model applications.

This is a stronger initial existence theorem. It cannot enrich an arbitrary previously selected weaker packet or identify independent Classical.choose witnesses. A caller needing both certificates must select through this theorem before fixing charts, recovery maps, preglue frames or physical phases. No later change of weight is justified.

## Scope and validation boundary

The cylindrical family Q,hQ,height R,collar and test window W are retained inputs. The ordinary axes remain independent of the cylindrical axes. There is no new inverse, regularity, commutator, phase or finite-carrier premise. The single public theorem and two local instance commands do not predict generated declaration names/counts; the complete actual-origin audit remains required.

The precise candidate is suitable for the prospective three-owner/four-root package on the stated historical base. The native host was offline: this review performed no Lean invocation, native Python AST execution, cache restoration, archive extraction or acceptance-wrapper execution. The original warning-as-error compilation, all four fresh roots, and exhaustive ownership/visibility/body/safety/axiom checks remain mandatory.

The result provides the initial hBase certificate used by the original all-stage directional route. It does not attach every nonordinary endpoint, normalize a phase, prove carrier finiteness, or prove the full breaking sliced inverse. Action continuation-maps--breaking-sliced-inverse remains Open.
