module

public import JainFirst.Unconditional.CrossBlock.Compactness.MassClosed
public import JainFirst.Pairwise.NativeCylindricalFactorLowerPeriods
public import JainFirst.Pairwise.NativeCylindricalFactorRemainingPeriods
public import JainFirst.Unconditional.CylindricalAlignedMembers.FredholmStatements
public import JainFirst.Unconditional.CylindricalAlignedMembers.Readback
public import JainFirst.Pairwise.CylindricalGraphFredholmTransversality
public import JainFirst.Unconditional.CylindricalAlignedMembers.Chords

/-!
# Original profile and bubble mass on the retained cylindrical members

For every actual outgoing member, and every actual incoming member with
`edge ∉ s`, a concentrating full-index-two sequence has one strict
subsequence carrying a nonempty finite retained chain of original native
profiles. Its total original energy plus `2π` is at most the energy of the
original source. The weaker `ProfileBubbleMass` consumer is then a direct
projection of this same chain.

The original datum `retainedData hQ W p s b`, its height, end tuple, stage,
both Hilbert parameters, full chord paths and supplied physical section
selection are retained throughout. Compact confinement, closed Lagrangian
branes, finite transverse full chords and the actual local bubble cost are
proved from those data. Only the relative energy-index identity for that
same section selection is supplied. No regularity, index-sign assumption,
source-class conservation or numerical mass certificate enters the proof.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalProfileMass

open JainFirst.Analysis Floer Floer.V4 GraphTrace NativeInterface.V2
  NativeCylindricalGraph NativeCylindricalReindex NativeCylindricalOriginalEnds
  GraphCoefficients.NativeVertexSupport CylindricalGraphBraneAttachment
  CylindricalGraphFredholm NativeCylindricalFactor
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
local notation "IV" => nativeVertexModel V
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "IA" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel RD))
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "P" => originalHeightData hRef upper hUpper a
local notation "Lower" => compactSupport edge (originalMovedLower G hRef upper hUpper a)
local notation "Rest" => remainingStage edge s
local notation "A" => retainedData hQ W p s b
local notation "L₀" profile:max => cobordismFixedBoundaryLower profile Lower
local notation "L₁" => cobordismFixedBoundaryUpper hR Rest

local instance profileMassExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance profileMassTraceChart : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance profileMassTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- Construct the retained chain and its actual bubble budget on the same
member, before specializing to either original test profile. -/
private theorem retainedData_retainedChain_of_profile
    {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile) {r η : ℝ}
    (selection : MixedStageCobordismRelativeUniformFamilySelection RD
      (lowerEmbedding G φ edge (P (∅, false)) hprofile) (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false)) hprofile)
      (upperEmbedding_range edge hR s) A r η)
    (hEI : RelativeChainEnergyIndex RD
      (lowerEmbedding G φ edge (P (∅, false)) hprofile) (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false)) hprofile)
      (upperEmbedding_range edge hR s) selection)
    (hConfined : ∀ {input output : HamiltonianChord A (L₀ profile) L₁}
      (u : Strip A input output), ∀ q,
        (u.map q).1.1 ∈ NativeCylindricalAdmissible.commonWindow WB)
    (hChords : Finite (HamiltonianChord A (L₀ profile) L₁))
    (hTrans : ∀ (x : ℝ × (V → TrineLevel))
      (y : cylindricalTrace hR × NativeStageCarrier (remainingActive edge s)),
      lowerEmbedding G φ edge (P (∅, false)) hprofile x = upperEmbedding edge hR s y →
      IsCompl (mfderiv (𝓘(ℝ).prod IV) IA
        (lowerEmbedding G φ edge (P (∅, false)) hprofile) x).range
        (mfderiv ((IT).prod (nativeStageModel (remainingActive edge s))) IA
          (upperEmbedding edge hR s) y).range)
    {input output : HamiltonianChord A (L₀ profile) L₁}
    (u : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex RD
      (lowerEmbedding G φ edge (P (∅, false)) hprofile) (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false)) hprofile)
      (upperEmbedding_range edge hR s) selection (u n) = 2)
    (hConc : Concentrates RD u) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ c : RetainedProfileChain (fun n ↦ u (ψ n)),
      c.toMatchedChain.energy + 2 * Real.pi ≤ (u 0).energy := by
  let K : Set Target :=
    (NativeCylindricalAdmissible.commonWindow WB ×ˢ (univ : Set (UnitSphere × UnitSphere))) ×ˢ
      (univ : Set (RD → UnitSphere))
  have hCompact : IsCompact K :=
    ((NativeCylindricalAdmissible.isCompact_commonWindow WB).prod isCompact_univ).prod isCompact_univ
  have hWindow : ∀ {i o : HamiltonianChord A (L₀ profile) L₁}
      (u : Strip A i o), range u.map ⊆ K := by
    intro i o u x hx
    obtain ⟨q, rfl⟩ := hx
    exact ⟨⟨hConfined u q, mem_univ _⟩, mem_univ _⟩
  have hPL : range (movedLowerEmbedding G φ edge (P (∅, false))) = Lower := by
    rw [originalMovedLower_eq_finalLower G hRef upper hUpper a (∅, false)]
    simpa only [movedLowerEmbedding, SmoothEmbedding.coe_ofIsSmoothEmbedding] using
      movedLowerParam_range G φ edge (P (∅, false))
  have hQL : range (remainingEmbedding edge s) = Rest := by
    simpa only [remainingEmbedding, SmoothEmbedding.coe_ofIsSmoothEmbedding] using
      remainingParam_range edge s
  have hClosedP := movedLowerEmbedding_range_isClosed G φ edge (P (∅, false))
  have hClosedQ := remainingEmbedding_range_isClosed edge s
  have hLagP := (movedLowerParam_isLagrangian G φ edge (P (∅, false))).isLagrangianMap
  have hCost : FrozenBubbleCost RD A (L₀ profile) L₁ := by
    have h := frozenBubbleCost_literal RD hR (Fact.out (p := R < 1 / 8)) hprofile
      (movedLowerEmbedding G φ edge (P (∅, false))) hClosedP
      (by simpa only [movedLowerEmbedding, SmoothEmbedding.coe_ofIsSmoothEmbedding] using hLagP)
      (remainingEmbedding edge s)
      (movedLower_factorEvenPeriods G φ edge (P (∅, false)))
      (remaining_factorEvenPeriods edge s) A
    simpa only [hPL, hQL] using h
  have hClosedLower : IsClosed (L₀ profile) := by
    rw [← hPL]
    exact isClosed_cobordismFixedBoundaryLower RD hprofile.continuous hClosedP
  have hClosedUpper : IsClosed L₁ := by
    rw [← hQL]
    exact isClosed_cobordismFixedBoundaryUpper_literal RD hR (remainingEmbedding edge s) hClosedQ
  exact exists_retained_chain_two_pi_of_window RD
    (lowerEmbedding G φ edge (P (∅, false)) hprofile) (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge (P (∅, false)) hprofile)
    (upperEmbedding_range edge hR s) selection hEI hCompact hWindow hCost
    (retainedData_hamiltonian_zero hQ W s p b)
    (lowerEmbedding_isLagrangian G φ edge (P (∅, false)) hprofile)
    (upperEmbedding_isLagrangian edge hR s) hClosedLower hClosedUpper hChords
    (fun _ x y hx hy ↦ hTrans x y (hx.trans hy.symm)) u hTwo hConc

section Outgoing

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

/-- A concentrating original full-index-two outgoing sequence retains
one strict subsequence and one finite matched native profile chain, with
its original-energy `2π` bubble budget. Neither regularity nor index signs
are assumed; every geometric input comes from the same retained member. -/
theorem retainedData_outgoing_retainedChain
    (hEI : RelativeChainEnergyIndex RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) selection)
    {input output : HamiltonianChord A (L₀ (WB).outgoingProfile) L₁}
    (u : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) selection (u n) = 2)
    (hConc : Concentrates RD u) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ c : RetainedProfileChain (fun n ↦ u (ψ n)),
      c.toMatchedChain.energy + 2 * Real.pi ≤ (u 0).energy := by
  apply retainedData_retainedChain_of_profile hQ W s p b
    (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) selection hEI
    (fun v ↦ NativeCylindricalAlignedAdmissible.ActualFamily.outgoing_strip_mem_commonWindow
      (retainedFamily hQ W p s) b Lower Rest v)
    (retainedData_outgoing_chords_finite hQ W s p b) _ u hTwo hConc
  intro x y hxy
  exact retained_outgoing_tangent_isCompl G φ edge hR WB hRef upper hUpper a
    (retained_seed_endpoints hQ) s x y hxy

/-- The existing mass consumer is supplied by the actual retained chain
constructed above, for exactly the original section selection. -/
theorem retainedData_outgoing_profileBubbleMass
    (hEI : RelativeChainEnergyIndex RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) selection) :
    ProfileBubbleMass RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) selection := by
  intro input output u hTwo hConc
  obtain ⟨ψ, -, c, hc⟩ := retainedData_outgoing_retainedChain
    hQ W s p b selection hEI u hTwo hConc
  exact ⟨c.toMatchedChain, hc⟩

end Outgoing

section Incoming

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

/-- A concentrating original full-index-two incoming sequence retains
one strict subsequence and one finite matched native profile chain, with
its original-energy `2π` bubble budget. Neither regularity nor index signs
are assumed; every geometric input comes from the same retained member. -/
theorem retainedData_incoming_retainedChain (he : edge ∉ s)
    (hEI : RelativeChainEnergyIndex RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) selection)
    {input output : HamiltonianChord A (L₀ (WB).incomingProfile) L₁}
    (u : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) selection (u n) = 2)
    (hConc : Concentrates RD u) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ c : RetainedProfileChain (fun n ↦ u (ψ n)),
      c.toMatchedChain.energy + 2 * Real.pi ≤ (u 0).energy := by
  apply retainedData_retainedChain_of_profile hQ W s p b
    (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) selection hEI
    (fun v ↦ NativeCylindricalAlignedAdmissible.ActualFamily.incoming_strip_mem_commonWindow
      (retainedFamily hQ W p s) b Lower Rest v)
    (retainedData_incoming_chords_finite hQ W s p b he) _ u hTwo hConc
  intro x y hxy
  exact retained_incoming_tangent_isCompl G φ edge hR WB hRef upper hUpper a
    (retained_seed_endpoints hQ) s he x y hxy

/-- The existing mass consumer is supplied by the actual retained chain
constructed above, for exactly the original section selection. -/
theorem retainedData_incoming_profileBubbleMass (he : edge ∉ s)
    (hEI : RelativeChainEnergyIndex RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) selection) :
    ProfileBubbleMass RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) selection := by
  intro input output u hTwo hConc
  obtain ⟨ψ, -, c, hc⟩ := retainedData_incoming_retainedChain
    hQ W s p b selection he hEI u hTwo hConc
  exact ⟨c.toMatchedChain, hc⟩

end Incoming

end JainFirst.Pairwise.NativeCylindricalProfileMass
