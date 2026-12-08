module

public import JainFirst.Unconditional.CylindricalAlignedMembers.FredholmStatements
public import JainFirst.Unconditional.CylindricalAlignedMembers.Readback
public import JainFirst.Pairwise.CylindricalGraphFredholmTransversality
public import JainFirst.Unconditional.CrossBlock.Compactness.AnalyticGap
public import JainFirst.Unconditional.CrossBlock.Compactness.Cylinder

/-! A positive cost for every nonstationary full native strip at either
original cylindrical comparison end. These ends have the exact retained
zero-Hamiltonian datum, not a zero-H replacement of the continuation
member in its nonautonomous central region. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open JainFirst.Analysis Floer Floer.V4 JainFirst.Pairwise GraphTrace NativeInterface.V2
  NativeCylindricalGraph NativeCylindricalReindex NativeCylindricalOriginalEnds
  GraphCoefficients.NativeVertexSupport CylindricalGraphBraneAttachment
  CylindricalGraphFredholm
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option maxErrors 1
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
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
local notation "hω" => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic RD))

local instance tailGapTraceChart : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance tailGapTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

private theorem retained_tail_gap_of_profile
    {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (hConfined : ∀ {input output : HamiltonianChord A (L₀ profile) L₁}
      (u : Strip A input output), ∀ q,
        (u.map q).1.1 ∈ NativeCylindricalAdmissible.commonWindow WB)
    (hTrans : ∀ (x : ℝ × (V → TrineLevel))
      (y : cylindricalTrace hR × NativeStageCarrier (remainingActive edge s)),
      lowerEmbedding G φ edge (P (∅, false)) hprofile x = upperEmbedding edge hR s y →
      IsCompl (mfderiv (𝓘(ℝ).prod IV) IA
        (lowerEmbedding G φ edge (P (∅, false)) hprofile) x).range
        (mfderiv ((IT).prod (nativeStageModel (remainingActive edge s))) IA
          (upperEmbedding edge hR s) y).range) :
    ∃ η > (0 : ℝ), ∀ (input output : HamiltonianChord A (L₀ profile) L₁)
      (u : Strip A input output), u.Nonstationary → η ≤ u.energy := by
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
  have hClosedLower : IsClosed (L₀ profile) := by
    rw [← hPL]
    exact isClosed_cobordismFixedBoundaryLower RD hprofile.continuous
      (movedLowerEmbedding_range_isClosed G φ edge (P (∅, false)))
  have hClosedUpper : IsClosed L₁ := by
    rw [← hQL]
    exact isClosed_cobordismFixedBoundaryUpper_literal RD hR (remainingEmbedding edge s)
      (remainingEmbedding_range_isClosed edge s)
  obtain ⟨η,hη,hGap⟩ := exists_confined_analytic_energyGap A hω
    (cobordismFixedBoundary_fullAmbientInclusion_isometry RD)
    (cobordismFixedBoundary_fullAmbientInclusion RD).isImmersion
    (lowerEmbedding_isLagrangian G φ edge (P (∅, false)) hprofile)
    (upperEmbedding_isLagrangian edge hR s)
    (lowerEmbedding_range G φ edge (P (∅, false)) hprofile).symm
    (upperEmbedding_range edge hR s).symm hClosedLower hClosedUpper
    (retainedData_hamiltonian_zero hQ W s p b) hTrans hCompact
  exact ⟨η,hη,fun input output u hNonstationary ↦ hGap input output u (hWindow u) hNonstationary⟩

/-- A positive original energy cost for every nonstationary entire
outgoing native strip of this exact retained member. -/
theorem retained_outgoing_tail_energy_gap :
    ∃ η > (0 : ℝ), ∀ (input output : HamiltonianChord A (L₀ (WB).outgoingProfile) L₁)
      (u : Strip A input output), u.Nonstationary → η ≤ u.energy := by
  apply retained_tail_gap_of_profile hQ W s p b
    (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1))
    (fun u ↦ NativeCylindricalAlignedAdmissible.ActualFamily.outgoing_strip_mem_commonWindow
      (retainedFamily hQ W p s) b Lower Rest u)
  intro x y hxy
  exact retained_outgoing_tangent_isCompl G φ edge hR WB hRef upper hUpper a
    (retained_seed_endpoints hQ) s x y hxy

/-- The incoming carrier includes both crossing fibres; no diagonal
restriction or regular-strip hypothesis is made. -/
theorem retained_incoming_tail_energy_gap (he : edge ∉ s) :
    ∃ η > (0 : ℝ), ∀ (input output : HamiltonianChord A (L₀ (WB).incomingProfile) L₁)
      (u : Strip A input output), u.Nonstationary → η ≤ u.energy := by
  apply retained_tail_gap_of_profile hQ W s p b
    (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2))
    (fun u ↦ NativeCylindricalAlignedAdmissible.ActualFamily.incoming_strip_mem_commonWindow
      (retainedFamily hQ W p s) b Lower Rest u)
  intro x y hxy
  exact retained_incoming_tangent_isCompl G φ edge hR WB hRef upper hUpper a
    (retained_seed_endpoints hQ) s he x y hxy

/-- One positive cost covers both actual selected cylindrical ends.
Reversing the continuation direction only exchanges these two carriers. -/
theorem retained_both_ends_tail_energy_gap (he : edge ∉ s) :
    ∃ η > (0 : ℝ),
      (∀ (input output : HamiltonianChord A (L₀ (WB).outgoingProfile) L₁)
        (u : Strip A input output), u.Nonstationary → η ≤ u.energy) ∧
      (∀ (input output : HamiltonianChord A (L₀ (WB).incomingProfile) L₁)
        (u : Strip A input output), u.Nonstationary → η ≤ u.energy) := by
  obtain ⟨η₀,hη₀,hOut⟩ := retained_outgoing_tail_energy_gap hQ W s p b
  obtain ⟨η₁,hη₁,hIn⟩ := retained_incoming_tail_energy_gap hQ W s p b he
  refine ⟨min η₀ η₁,lt_min hη₀ hη₁,?_,?_⟩
  · intro input output u hu
    exact (min_le_left _ _).trans (hOut input output u hu)
  · intro input output u hu
    exact (min_le_right _ _).trans (hIn input output u hu)

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_outgoing_tail_energy_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_outgoing_tail_energy_gap

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_incoming_tail_energy_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_incoming_tail_energy_gap

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_both_ends_tail_energy_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_both_ends_tail_energy_gap
