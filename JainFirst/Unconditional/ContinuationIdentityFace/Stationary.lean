module

public import JainFirst.Unconditional.CrossBlock.Energy.PairReduction
public import JainFirst.Unconditional.CylindricalAlignedMembers.FredholmStatements
public import JainFirst.Unconditional.CylindricalAlignedMembers.Readback
public import JainFirst.Pairwise.CylindricalGraphFredholmTransversality

/-!
# The stationary index on the original cylindrical members

The existing closed-class index theorem identifies the index of a stationary
strip with zero, for every selection of the original strip sections. Here
its geometric inputs are discharged on the literal retained cylindrical
members and both original test profiles. The selected member, section
selection, full endpoint paths and index are unchanged.

The attachment of this index to the state derivative of the relative
continuation section at the identity face is separate: these theorems do
not identify that derivative by definition.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationIdentityFace

open JainFirst.Analysis Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  NativeInterface.V2 JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CrossBlock

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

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
local notation "IV" => nativeVertexModel V
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "IA" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel RD))
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "P" => originalHeightData hRef upper hUpper a
local notation "A" => retainedData hQ W p s b
local notation "Moved" => compactSupport edge (originalMovedLower G hRef upper hUpper a)
local notation "High" => cobordismFixedBoundaryUpper hR (remainingStage edge s)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The stationary index is zero on the same retained member and every
original section selection. Only the actual test-profile transversality
remains in this intermediate form. -/
theorem retainedData_stationary_levelIndex_zero_of_profile
    {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (hTrans : ∀ (x : ℝ × (V → TrineLevel))
      (y : cylindricalTrace hR × NativeStageCarrier (remainingActive edge s)),
      lowerEmbedding G φ edge (P (∅, false)) hprofile x = upperEmbedding edge hR s y →
      IsCompl (mfderiv (𝓘(ℝ).prod IV) IA
        (lowerEmbedding G φ edge (P (∅, false)) hprofile) x).range
        (mfderiv ((IT).prod (nativeStageModel (remainingActive edge s))) IA
          (upperEmbedding edge hR s) y).range)
    {r η : ℝ}
    (selection : MixedStageCobordismRelativeUniformFamilySelection RD
      (lowerEmbedding G φ edge (P (∅, false)) hprofile) (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false)) hprofile)
      (upperEmbedding_range edge hR s) A r η)
    {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile Moved) High}
    (u : Strip A input output) (hu : ¬ u.Nonstationary) :
    levelIndex RD
      (lowerEmbedding G φ edge (P (∅, false)) hprofile) (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false)) hprofile)
      (upperEmbedding_range edge hR s) selection u = 0 := by
  have hLower : range (movedLowerEmbedding G φ edge (P (∅, false))) = Moved := by
    have he : (movedLowerEmbedding G φ edge (P (∅, false)) :
        (V → TrineLevel) → (UnitSphere × UnitSphere) × (RD → UnitSphere)) =
        movedLowerParam G φ edge (P (∅, false)) :=
      funext (movedLowerEmbedding_apply G φ edge (P (∅, false)))
    rw [he]
    exact movedLowerParam_range G φ edge (P (∅, false))
  have hUpper' : range (remainingEmbedding edge s) = remainingStage edge s := by
    have he : (remainingEmbedding edge s :
        NativeStageCarrier (remainingActive edge s) → RD → UnitSphere) =
        remainingParam edge s := funext (remainingEmbedding_apply edge s)
    rw [he]
    exact remainingParam_range edge s
  have hNative := exists_nativeSections G φ edge hR (P (∅, false)) hprofile s
  rw [hLower, hUpper'] at hNative
  obtain ⟨C, hC₀, hC₁⟩ := hNative
  exact levelIndex_eq_zero_of_stationary RD
    (lowerEmbedding G φ edge (P (∅, false)) hprofile) (upperEmbedding edge hR s)
    hR profile Moved (remainingStage edge s)
    (lowerEmbedding_range G φ edge (P (∅, false)) hprofile)
    (upperEmbedding_range edge hR s) C hC₀ hC₁
    (retainedData_hamiltonian_zero hQ W s p b)
    (lowerEmbedding_isLagrangian G φ edge (P (∅, false)) hprofile)
    (upperEmbedding_isLagrangian edge hR s)
    (fun _ x y hx hy ↦ hTrans x y (hx.trans hy.symm)) selection u hu

/-- Every stationary strip on the literal outgoing test graph has index
zero for the original retained section selection. No weight is reselected. -/
theorem retainedData_outgoing_stationary_levelIndex_zero {r η : ℝ}
    (selection : MixedStageCobordismRelativeUniformFamilySelection RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) A r η)
    {input output : HamiltonianChord A (cobordismFixedBoundaryLower (WB).outgoingProfile Moved) High}
    (u : Strip A input output) (hu : ¬ u.Nonstationary) :
    levelIndex RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) selection u = 0 :=
  retainedData_stationary_levelIndex_zero_of_profile hQ W s p b
    (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1))
    (fun x y hxy ↦ retained_outgoing_tangent_isCompl G φ edge hR WB hRef upper hUpper a
      (retained_seed_endpoints hQ) s x y hxy) selection u hu

/-- The same zero-index conclusion on the literal incoming graph covers
every proper stage, including the empty stage, at the same selection. -/
theorem retainedData_incoming_stationary_levelIndex_zero (he : edge ∉ s) {r η : ℝ}
    (selection : MixedStageCobordismRelativeUniformFamilySelection RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) A r η)
    {input output : HamiltonianChord A (cobordismFixedBoundaryLower (WB).incomingProfile Moved) High}
    (u : Strip A input output) (hu : ¬ u.Nonstationary) :
    levelIndex RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) selection u = 0 :=
  retainedData_stationary_levelIndex_zero_of_profile hQ W s p b
    (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2))
    (fun x y hxy ↦ retained_incoming_tangent_isCompl G φ edge hR WB hRef upper hUpper a
      (retained_seed_endpoints hQ) s he x y hxy) selection u hu

end JainFirst.Unconditional.ContinuationIdentityFace

/-- info: 'JainFirst.Unconditional.ContinuationIdentityFace.retainedData_stationary_levelIndex_zero_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationIdentityFace.retainedData_stationary_levelIndex_zero_of_profile

/-- info: 'JainFirst.Unconditional.ContinuationIdentityFace.retainedData_outgoing_stationary_levelIndex_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationIdentityFace.retainedData_outgoing_stationary_levelIndex_zero

/-- info: 'JainFirst.Unconditional.ContinuationIdentityFace.retainedData_incoming_stationary_levelIndex_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationIdentityFace.retainedData_incoming_stationary_levelIndex_zero
