module

public import JainFirst.Unconditional.ContinuationBreakingTraces.Core
public import JainFirst.Unconditional.ContinuationBreakingTraces.Interfaces
public import JainFirst.Unconditional.ContinuationBreakingTraces.Fixed
public import JainFirst.Unconditional.ContinuationBreakingTraces.Compact
public import JainFirst.Unconditional.ContinuationBreakingTraces.Moving
public import JainFirst.Unconditional.ContinuationBreakingTraces.Paper

/-! # Axiom checks for the lane `continuation_breaking_traces`

Blueprint action `continuation-maps--breaking-boundary-traces`: the final theorem is
`paperBoundaryTraces` (Paper.lean), with the retained choice `retainedPaperBoundaryTraces`. Every
public declaration registered by the modules `Core`, `Interfaces`, `Fixed`, `Compact`, `Moving` and `Paper` of
`JainFirst.Unconditional.ContinuationBreakingTraces` depends at most on `propext`,
`Classical.choice` and `Quot.sound`. Each guard records the exact message. Compiler-generated
equation and matcher declarations (`eq_`, `match_`) and private or internal declarations are
not listed; the exhaustive scan in `AuditScan` covers every constant of these modules. -/

/-! ### `JainFirst.Unconditional.ContinuationBreakingTraces.Core` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.exists_readout_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.exists_readout_bounds

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.exists_uniform_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.exists_uniform_join

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.exists_uniform_traceRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.exists_uniform_traceRadius

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.subset_image_plane_of_isPreconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.subset_image_plane_of_isPreconnected

/-! ### `JainFirst.Unconditional.ContinuationBreakingTraces.Interfaces` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.ctorIdx

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.lower_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.lower_iff

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.lower_iff_brane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.lower_iff_brane

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.lower_mem_planes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.lower_mem_planes

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.mk.inj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.mk.injEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.mk.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.mono

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.noConfusionType

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.ofFamilyMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.ofFamilyMono

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.radius

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.radius_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.radius_le

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.radius_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.radius_pos

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.start

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.start_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.start_le

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.upper_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.upper_iff

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.upper_iff_brane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.upper_iff_brane

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.upper_mem_planes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.BreakingBoundaryTraces.upper_mem_planes

/-! ### `JainFirst.Unconditional.ContinuationBreakingTraces.Fixed` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.chordParameter_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.chordParameter_one_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.chordParameter_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.chordParameter_zero_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.fibre_contMDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.fibre_contMDiffOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.fibre_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.fibre_injOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.fibre_mfderiv_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.fibre_mfderiv_injective

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.fibre_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.fibre_readout

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.finrank_planes_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.finrank_planes_false

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.finrank_planes_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.finrank_planes_true

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.nonempty_boundaryTraces_of_fixedBranes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.nonempty_boundaryTraces_of_fixedBranes

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.stripMap_map_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.stripMap_map_zero

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.tube_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.tube_zero

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.tube_zero_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.tube_zero_lower

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.tube_zero_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.tube_zero_upper

/-! ### `JainFirst.Unconditional.ContinuationBreakingTraces.Compact` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.negative_boundaryCompacts_of_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.negative_boundaryCompacts_of_at

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.negative_compactImage_of_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.negative_compactImage_of_at

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.nonempty_negativeBoundaryTraces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.nonempty_negativeBoundaryTraces

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.nonempty_positiveBoundaryTraces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.nonempty_positiveBoundaryTraces

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.positive_boundaryCompacts_of_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.positive_boundaryCompacts_of_at

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.positive_compactImage_of_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.positive_compactImage_of_at

/-! ### `JainFirst.Unconditional.ContinuationBreakingTraces.Moving` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.gauged_side_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.gauged_side_iff

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.mem_movingEndBrane_support_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.mem_movingEndBrane_support_iff

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.movingEndBrane_embedding_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.movingEndBrane_embedding_injective

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.movingEndBrane_mfderiv_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.movingEndBrane_mfderiv_injective

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.nonempty_boundaryTraces_of_movingBranes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.nonempty_boundaryTraces_of_movingBranes

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.nonempty_negativeMovingBoundaryTraces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.nonempty_negativeMovingBoundaryTraces

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.nonempty_positiveMovingBoundaryTraces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.nonempty_positiveMovingBoundaryTraces

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.planarGaugeAmbientMotion_neg_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.planarGaugeAmbientMotion_neg_cancel

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.planarGaugeDiffeomorph_mfderiv_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.planarGaugeDiffeomorph_mfderiv_injective

/-! ### `JainFirst.Unconditional.ContinuationBreakingTraces.Paper` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.CompactBoundaryTracesOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.CompactBoundaryTracesOf

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.MovingBoundaryTracesOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.MovingBoundaryTracesOf

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.PaperBoundaryTraces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.PaperBoundaryTraces

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.ctorIdx

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.mk.inj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.mk.injEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.mk.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.negative

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.negative_lower_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.negative_lower_iff

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.negative_upper_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.negative_upper_iff

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.noConfusionType

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.positive

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.positive_lower_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.positive_lower_iff

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.positive_upper_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.positive_upper_iff

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedCompactBoundaryTraces.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.ctorIdx

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.mk.inj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.mk.injEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.mk.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.negative

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.negative_lower_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.negative_lower_iff

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.negative_upper_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.negative_upper_iff

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.noConfusionType

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.positive

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.positive_lower_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.positive_lower_iff

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.positive_upper_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.positive_upper_iff

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedMovingBoundaryTraces.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.RetainedPaperBoundaryTraces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.RetainedPaperBoundaryTraces

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.compactBoundaryTracesOf_of_branes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.compactBoundaryTracesOf_of_branes

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.compactBoundaryTracesOf_of_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.compactBoundaryTracesOf_of_end

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.movingBoundaryTracesOf_of_embeddings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.movingBoundaryTracesOf_of_embeddings

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.paperBoundaryTraces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.paperBoundaryTraces

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.retainedCompactBoundaryTraces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.retainedCompactBoundaryTraces

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.retainedMovingBoundaryTraces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.retainedMovingBoundaryTraces

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.retainedPaperBoundaryTraces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.retainedPaperBoundaryTraces

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.retainedPaperBoundaryTraces_proof_irrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.retainedPaperBoundaryTraces_proof_irrel

/-- info: 'JainFirst.Unconditional.ContinuationBreakingTraces.tracesCompactJetProper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingTraces.tracesCompactJetProper
