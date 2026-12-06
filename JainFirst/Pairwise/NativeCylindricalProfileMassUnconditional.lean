module

public import JainFirst.Pairwise.NativeCylindricalProfileMass
public import JainFirst.Unconditional.CrossBlock.Energy.RetainedMemberEnergyIndex
public import JainFirst.Unconditional.CrossBlock.TotalIndex

/-!
# Unconditional retained profile mass and residual chain index

The actual retained-member energy–index identity discharges the last input
of the profile/bubble mass construction. Both original profiles retain one
strict subsequence and one finite matched chain of actual native profiles,
with the original full exterior and intermediate chords, compact-window
convergence and original-density mass readback stored in `RetainedProfileChain`.

The SAME retained chain has total full physical index at most zero: apply
the actual energy–index identity to its `2π` budget and the first original
full-index-two strip. There is no second chain choice, regularity premise,
index-budget hypothesis, source-class conservation or no-neck equality.
Incoming is required exactly when `edge ∉ s`, including the empty stage.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalProfileMassUnconditional

open JainFirst.Analysis Floer Floer.V4 GraphTrace NativeInterface.V2
  NativeCylindricalGraph NativeCylindricalReindex NativeCylindricalOriginalEnds
  CylindricalGraphBraneAttachment
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "P" => originalHeightData hRef upper hUpper a
local notation "Lower" => compactSupport edge (originalMovedLower G hRef upper hUpper a)
local notation "A" => retainedData hQ W p s b
local notation "L₁" => cobordismFixedBoundaryUpper hR (remainingStage edge s)

local instance unconditionalProfileMassExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance unconditionalProfileMassTraceChart : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance unconditionalProfileMassTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

section Outgoing

local notation "L₀" => cobordismFixedBoundaryLower
  (NativeCylindricalTestWindow.outgoingProfile WB) Lower
local notation "hprofile" => contDiff_cylindricalTestProfile
  (NativeCylindricalTestWindow.H WB) (NativeCylindricalTestWindow.C WB + 1)
local notation "j₀" => lowerEmbedding G φ edge (P (∅, false)) hprofile
local notation "j₁" => upperEmbedding edge hR s
local notation "hRange₀" => lowerEmbedding_range G φ edge (P (∅, false)) hprofile
local notation "hRange₁" => upperEmbedding_range edge hR s

variable {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection (RemainingDart edge)
    (lowerEmbedding G φ edge (originalHeightData hRef upper hUpper a (∅, false))
      (contDiff_cylindricalTestProfile
        (NativeCylindricalTestWindow.H (NativeCylindricalAdmissible.bufferedWindow W))
        (NativeCylindricalTestWindow.C (NativeCylindricalAdmissible.bufferedWindow W) + 1)))
    (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge (originalHeightData hRef upper hUpper a (∅, false))
      (contDiff_cylindricalTestProfile
        (NativeCylindricalTestWindow.H (NativeCylindricalAdmissible.bufferedWindow W))
        (NativeCylindricalTestWindow.C (NativeCylindricalAdmissible.bufferedWindow W) + 1)))
    (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)

/-- The original outgoing concentrating sequence has an actual retained
profile chain and its `2π` energy budget. The energy–index identity is the
proved one for this very member and selection, not an extra premise. -/
theorem retainedData_outgoing_retainedChain
    {input output : HamiltonianChord A L₀ L₁}
    (u : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex RD j₀ j₁ hRange₀ hRange₁ selection (u n) = 2)
    (hConc : Concentrates RD u) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ c : RetainedProfileChain (fun n ↦ u (ψ n)),
      c.toMatchedChain.energy + 2 * Real.pi ≤ (u 0).energy :=
  NativeCylindricalProfileMass.retainedData_outgoing_retainedChain
    hQ W s p b selection
    (RetainedMember.retainedData_outgoing_relativeChainEnergyIndex
      hQ W s p b selection) u hTwo hConc

/-- The original outgoing `ProfileBubbleMass` consumer, with every
geometric and energy–index input discharged on the same retained member. -/
theorem retainedData_outgoing_profileBubbleMass :
    ProfileBubbleMass RD j₀ j₁ hRange₀ hRange₁ selection :=
  NativeCylindricalProfileMass.retainedData_outgoing_profileBubbleMass
    hQ W s p b selection
    (RetainedMember.retainedData_outgoing_relativeChainEnergyIndex
      hQ W s p b selection)

/-- The SAME actual retained outgoing chain has total full physical
index at most zero. Its strict subsequence, all original native profiles
and the `2π` original-energy budget remain part of the conclusion. -/
theorem retainedData_outgoing_retainedChain_indexNonpos
    {input output : HamiltonianChord A L₀ L₁}
    (u : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex RD j₀ j₁ hRange₀ hRange₁ selection (u n) = 2)
    (hConc : Concentrates RD u) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ c : RetainedProfileChain (fun n ↦ u (ψ n)),
      c.toMatchedChain.energy + 2 * Real.pi ≤ (u 0).energy ∧
      chainIndex RD j₀ j₁ hRange₀ hRange₁ selection c.toMatchedChain ≤ 0 := by
  obtain ⟨ψ, hψ, c, hBudget⟩ :=
    retainedData_outgoing_retainedChain hQ W s p b selection u hTwo hConc
  refine ⟨ψ, hψ, c, hBudget, ?_⟩
  exact chainIndex_nonpos_of_budget RD j₀ j₁ hRange₀ hRange₁ selection
    (RetainedMember.retainedData_outgoing_relativeChainEnergyIndex
      hQ W s p b selection) (u 0) (hTwo 0) c.toMatchedChain hBudget

end Outgoing

section Incoming

local notation "L₀" => cobordismFixedBoundaryLower
  (NativeCylindricalTestWindow.incomingProfile WB) Lower
local notation "hprofile" => contDiff_cylindricalTestProfile
  (NativeCylindricalTestWindow.H WB) (-(NativeCylindricalTestWindow.C WB) - 2)
local notation "j₀" => lowerEmbedding G φ edge (P (∅, false)) hprofile
local notation "j₁" => upperEmbedding edge hR s
local notation "hRange₀" => lowerEmbedding_range G φ edge (P (∅, false)) hprofile
local notation "hRange₁" => upperEmbedding_range edge hR s

variable {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection (RemainingDart edge)
    (lowerEmbedding G φ edge (originalHeightData hRef upper hUpper a (∅, false))
      (contDiff_cylindricalTestProfile
        (NativeCylindricalTestWindow.H (NativeCylindricalAdmissible.bufferedWindow W))
        (-(NativeCylindricalTestWindow.C (NativeCylindricalAdmissible.bufferedWindow W)) - 2)))
    (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge (originalHeightData hRef upper hUpper a (∅, false))
      (contDiff_cylindricalTestProfile
        (NativeCylindricalTestWindow.H (NativeCylindricalAdmissible.bufferedWindow W))
        (-(NativeCylindricalTestWindow.C (NativeCylindricalAdmissible.bufferedWindow W)) - 2)))
    (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)

/-- The original incoming concentrating sequence has an actual retained
profile chain and its `2π` energy budget. The energy–index identity is the
proved one for this very member and selection, not an extra premise. -/
theorem retainedData_incoming_retainedChain (he : edge ∉ s)
    {input output : HamiltonianChord A L₀ L₁}
    (u : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex RD j₀ j₁ hRange₀ hRange₁ selection (u n) = 2)
    (hConc : Concentrates RD u) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ c : RetainedProfileChain (fun n ↦ u (ψ n)),
      c.toMatchedChain.energy + 2 * Real.pi ≤ (u 0).energy :=
  NativeCylindricalProfileMass.retainedData_incoming_retainedChain
    hQ W s p b selection he
    (RetainedMember.retainedData_incoming_relativeChainEnergyIndex
      hQ W s p b he selection) u hTwo hConc

/-- The original incoming `ProfileBubbleMass` consumer, with every
geometric and energy–index input discharged on the same retained member. -/
theorem retainedData_incoming_profileBubbleMass (he : edge ∉ s) :
    ProfileBubbleMass RD j₀ j₁ hRange₀ hRange₁ selection :=
  NativeCylindricalProfileMass.retainedData_incoming_profileBubbleMass
    hQ W s p b selection he
    (RetainedMember.retainedData_incoming_relativeChainEnergyIndex
      hQ W s p b he selection)

/-- The SAME actual retained incoming chain has total full physical
index at most zero. Its strict subsequence, all original native profiles
and the `2π` original-energy budget remain part of the conclusion. -/
theorem retainedData_incoming_retainedChain_indexNonpos (he : edge ∉ s)
    {input output : HamiltonianChord A L₀ L₁}
    (u : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex RD j₀ j₁ hRange₀ hRange₁ selection (u n) = 2)
    (hConc : Concentrates RD u) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ c : RetainedProfileChain (fun n ↦ u (ψ n)),
      c.toMatchedChain.energy + 2 * Real.pi ≤ (u 0).energy ∧
      chainIndex RD j₀ j₁ hRange₀ hRange₁ selection c.toMatchedChain ≤ 0 := by
  obtain ⟨ψ, hψ, c, hBudget⟩ :=
    retainedData_incoming_retainedChain hQ W s p b selection he u hTwo hConc
  refine ⟨ψ, hψ, c, hBudget, ?_⟩
  exact chainIndex_nonpos_of_budget RD j₀ j₁ hRange₀ hRange₁ selection
    (RetainedMember.retainedData_incoming_relativeChainEnergyIndex
      hQ W s p b he selection) (u 0) (hTwo 0) c.toMatchedChain hBudget

end Incoming

end JainFirst.Pairwise.NativeCylindricalProfileMassUnconditional
