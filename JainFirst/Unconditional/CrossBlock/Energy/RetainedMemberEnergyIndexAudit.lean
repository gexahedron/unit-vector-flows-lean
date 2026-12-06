module

public import JainFirst.Unconditional.CrossBlock.Energy.RetainedMemberEnergyIndexSelected

/-!
# Axiom audit of the chain energy–index identity on the retained cylindrical members

Action `cross-block-bubbles--relative-chain-energy-index` on the retained members `retainedData hQ W p s b`
(agent `cbei`). Every public theorem of `RetainedMemberEnergyIndexCore`, `RetainedMemberEnergyIndex` and
`RetainedMemberEnergyIndexSelected` depends only on the three standard axioms (enforced by `#guard_msgs`).

The examples check that the outgoing and incoming identities are proved, with no hypothesis besides the data of
the retained member, in exactly the shape of the hypothesis `hEI` of
`retainedData_outgoing_indexOneQuotient_finite` and `retainedData_incoming_indexOneQuotient_finite`
(`JainFirst.Pairwise.NativeCylindricalRigidAligned`; the binders below are copied from that file), both as a
term of that type and as an argument of a consumer of that type; and that on the selected members the identity
holds for every selection window, stage and parameter.
-/

/--
info: 'JainFirst.Unconditional.CrossBlock.relativeChainEnergyIndex_of_range_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.relativeChainEnergyIndex_of_range_eq

/--
info: 'JainFirst.Unconditional.CrossBlock.levelIndex_eq_weightedIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.levelIndex_eq_weightedIndex

/--
info: 'JainFirst.Unconditional.CrossBlock.relativeChainEnergyIndex_weightedIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.relativeChainEnergyIndex_weightedIndex

/--
info: 'JainFirst.Unconditional.CrossBlock.RetainedMember.movedLowerEmbedding_isLagrangianMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.RetainedMember.movedLowerEmbedding_isLagrangianMap

/--
info: 'JainFirst.Unconditional.CrossBlock.RetainedMember.remainingEmbedding_isLagrangianMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.RetainedMember.remainingEmbedding_isLagrangianMap

/--
info: 'JainFirst.Unconditional.CrossBlock.RetainedMember.retainedData_relativeChainEnergyIndex_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.RetainedMember.retainedData_relativeChainEnergyIndex_of_profile

/--
info: 'JainFirst.Unconditional.CrossBlock.RetainedMember.retainedData_outgoing_relativeChainEnergyIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.RetainedMember.retainedData_outgoing_relativeChainEnergyIndex

/--
info: 'JainFirst.Unconditional.CrossBlock.RetainedMember.retainedData_incoming_relativeChainEnergyIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.RetainedMember.retainedData_incoming_relativeChainEnergyIndex

/--
info: 'JainFirst.Unconditional.CrossBlock.RetainedMember.selectedStageEnergyIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.RetainedMember.selectedStageEnergyIndex

/--
info: 'JainFirst.Unconditional.CrossBlock.RetainedMember.select_originalPacket_regularCylindricalMembers_energyIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.RetainedMember.select_originalPacket_regularCylindricalMembers_energyIndex

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

namespace JainFirst.Unconditional.CrossBlock.RetainedMember.Audit

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  JainFirst.NativeInterface.V2 JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.RetainedMember

section Generic

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "RD" => RemainingDart edge
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "P" => originalHeightData hRef upper hUpper a
local notation "A" => retainedData hQ W p s b

local instance retainedMemberAuditExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
noncomputable local instance retainedMemberAuditTraceChart : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance retainedMemberAuditTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The outgoing `hEI` of `retainedData_outgoing_indexOneQuotient_finite`, for every selection, with no further
hypothesis (term of that type). -/
example {r η : ℝ}
    (selection : MixedStageCobordismRelativeUniformFamilySelection RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) A r η) :
    RelativeChainEnergyIndex RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) selection :=
  retainedData_outgoing_relativeChainEnergyIndex hQ W s p b selection

/-- The incoming `hEI` of `retainedData_incoming_indexOneQuotient_finite`, for every stage with `edge ∉ s` and
every selection, with no further hypothesis (term of that type). -/
example (he : edge ∉ s) {r η : ℝ}
    (selection : MixedStageCobordismRelativeUniformFamilySelection RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) A r η) :
    RelativeChainEnergyIndex RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) selection :=
  retainedData_incoming_relativeChainEnergyIndex hQ W s p b he selection

/-- The outgoing identity passed as the argument `hEI` of a consumer with exactly that hypothesis type. -/
example {r η : ℝ}
    (selection : MixedStageCobordismRelativeUniformFamilySelection RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) A r η)
    {X : Prop}
    (consumer : RelativeChainEnergyIndex RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) selection → X) : X :=
  consumer (retainedData_outgoing_relativeChainEnergyIndex hQ W s p b selection)

/-- The incoming identity passed as the argument `hEI` of a consumer with exactly that hypothesis type. -/
example (he : edge ∉ s) {r η : ℝ}
    (selection : MixedStageCobordismRelativeUniformFamilySelection RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) A r η)
    {X : Prop}
    (consumer : RelativeChainEnergyIndex RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) selection → X) : X :=
  consumer (retainedData_incoming_relativeChainEnergyIndex hQ W s p b he selection)

end Generic

section Selected

open JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Unconditional.CylindricalEndData.Boundary

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (T : NativeCylindricalTestWindow hR)

/-- On the members selected for all-strip regularity: the identity on both profiles for every retained selection
window, every stage and every parameter, with no further hypothesis. -/
example {p : HilbertParameters} {δ : ℝ} (S : RetainedSelectionWindows hQ T p δ) (s : Finset E)
    (b : HilbertParameters) : SelectedStageEnergyIndex hQ T S s b :=
  selectedStageEnergyIndex hQ T S s b

end Selected

end JainFirst.Unconditional.CrossBlock.RetainedMember.Audit
