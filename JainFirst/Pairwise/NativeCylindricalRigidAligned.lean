module

public import JainFirst.Pairwise.NativeCylindricalRigidFiniteness
public import JainFirst.Pairwise.NativeCylindricalFactorLowerPeriods
public import JainFirst.Pairwise.NativeCylindricalFactorRemainingPeriods
public import JainFirst.Unconditional.CylindricalAlignedMembers.FredholmStatements
public import JainFirst.Unconditional.CylindricalAlignedMembers.Readback
public import JainFirst.Pairwise.CylindricalGraphFredholmTransversality
public import JainFirst.Unconditional.CylindricalAlignedMembers.Chords

/-!
# Rigid finiteness on every original retained cylindrical member

The complete outgoing carrier of `retainedData hQ W p s b` has a finite
index-one translation quotient.  The complete incoming carrier also has a
finite quotient whenever `edge ∉ s`, including `s = ∅`.  The original
retained end family, height, buffered test window, stage, both Hilbert
parameters, full labels and selected section family are unchanged.

The actual member supplies zero Hamiltonian and compact confinement.  The
original graph factors supply closed Lagrangian embeddings and even
periods; the retained end family supplies full chord finiteness and actual
tangent transversality.  The only remaining analytic inputs are the
relative energy-index identity and regularity for the supplied same
selection.  Its original margin `η ≤ r` is retained explicitly; no new
weight or selection is chosen.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalRigid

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

local instance rigidAlignedExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance rigidAlignedTraceChart : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance rigidAlignedTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The factor cost and compact ambient window are constructed on the
same retained member before specializing to either original test profile. -/
private theorem retainedData_rigid_finite_of_profile
    {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile) {r η : ℝ}
    (selection : MixedStageCobordismRelativeUniformFamilySelection RD
      (lowerEmbedding G φ edge (P (∅, false)) hprofile) (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false)) hprofile)
      (upperEmbedding_range edge hR s) A r η)
    (hEI : RelativeChainEnergyIndex RD
      (lowerEmbedding G φ edge (P (∅, false)) hprofile) (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false)) hprofile)
      (upperEmbedding_range edge hR s) selection)
    {δ : ℝ} (hReg : AllStripsRegular RD
      (lowerEmbedding G φ edge (P (∅, false)) hprofile) (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false)) hprofile)
      (upperEmbedding_range edge hR s) selection δ)
    (hηr : η ≤ r)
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
    {input output : HamiltonianChord A (L₀ profile) L₁} (hEnds : input ≠ output) :
    (indexOneQuotient RD
      (lowerEmbedding G φ edge (P (∅, false)) hprofile) (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false)) hprofile)
      (upperEmbedding_range edge hR s) selection input output).Finite := by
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
  exact indexOneQuotient_finite_of_window RD
    (lowerEmbedding G φ edge (P (∅, false)) hprofile) (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge (P (∅, false)) hprofile)
    (upperEmbedding_range edge hR s) selection hEI hReg hCompact hWindow hCost
    (retainedData_hamiltonian_zero hQ W s p b) hηr
    (lowerEmbedding_isLagrangian G φ edge (P (∅, false)) hprofile)
    (upperEmbedding_isLagrangian edge hR s) hClosedLower hClosedUpper hChords
    (fun _ x y hx hy ↦ hTrans x y (hx.trans hy.symm)) hEnds

/-- Every actual retained outgoing member has a finite entire native
index-one quotient for distinct complete original chords.  All geometric,
confinement, bubble-cost, finite-chord and transversality premises are
discharged from its original data. -/
theorem retainedData_outgoing_indexOneQuotient_finite {r η : ℝ}
    (selection : MixedStageCobordismRelativeUniformFamilySelection RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) A r η)
    (hEI : RelativeChainEnergyIndex RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) selection)
    {δ : ℝ} (hReg : AllStripsRegular RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) selection δ)
    (hηr : η ≤ r)
    {input output : HamiltonianChord A (L₀ (WB).outgoingProfile) L₁}
    (hEnds : input ≠ output) :
    (indexOneQuotient RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) selection input output).Finite := by
  apply retainedData_rigid_finite_of_profile hQ W s p b
    (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) selection hEI hReg hηr
    (fun u ↦ NativeCylindricalAlignedAdmissible.ActualFamily.outgoing_strip_mem_commonWindow
      (retainedFamily hQ W p s) b Lower Rest u)
    (retainedData_outgoing_chords_finite hQ W s p b) _ hEnds
  intro x y hxy
  exact retained_outgoing_tangent_isCompl G φ edge hR WB hRef upper hUpper a
    (retained_seed_endpoints hQ) s x y hxy

/-- For every stage satisfying `edge ∉ s`, including `s = ∅`, the complete
incoming member has a finite entire native index-one quotient for distinct
complete original chords.  This includes both crossing fibres and their
off-diagonal strips.  The same selected family and retained regularity
weight are used; no diagonal restriction is made. -/
theorem retainedData_incoming_indexOneQuotient_finite (he : edge ∉ s) {r η : ℝ}
    (selection : MixedStageCobordismRelativeUniformFamilySelection RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) A r η)
    (hEI : RelativeChainEnergyIndex RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) selection)
    {δ : ℝ} (hReg : AllStripsRegular RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) selection δ)
    (hηr : η ≤ r)
    {input output : HamiltonianChord A (L₀ (WB).incomingProfile) L₁}
    (hEnds : input ≠ output) :
    (indexOneQuotient RD
      (lowerEmbedding G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false))
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) selection input output).Finite := by
  apply retainedData_rigid_finite_of_profile hQ W s p b
    (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) selection hEI hReg hηr
    (fun u ↦ NativeCylindricalAlignedAdmissible.ActualFamily.incoming_strip_mem_commonWindow
      (retainedFamily hQ W p s) b Lower Rest u)
    (retainedData_incoming_chords_finite hQ W s p b he) _ hEnds
  intro x y hxy
  exact retained_incoming_tangent_isCompl G φ edge hR WB hRef upper hUpper a
    (retained_seed_endpoints hQ) s he x y hxy

end JainFirst.Pairwise.NativeCylindricalRigid
