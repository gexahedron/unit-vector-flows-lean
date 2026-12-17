module

public import JainFirst.Unconditional.CylindricalContinuationEnergy.PhysicalAreaRelative
public import JainFirst.Unconditional.ContinuationCollaredClass.SelectedClassApplication
public import JainFirst.Pairwise.NativeContinuationBoundaryCollarSelectedArea

/-!
# Physical energy of each original one-way comparison

The cap-area argument for the relative family also applies to the two
original comparison directions. The original complete endpoint chords,
uniform collar, admissible Hamiltonian family and cap records are retained.
Only the fixed endpoint correction is absorbed in passing from the sewn
class to the original unflattened collared class.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Interval Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.CylindricalContinuationEnergy
open JainFirst.Unconditional.ContinuationCollaredAreaDegree
open JainFirst.Unconditional.ContinuationCollaredClass
open GraphTrace CylindricalGraphBraneAttachment NativeCylindricalOriginalEnds
  NativeCylindricalReindex NativeCylindricalGraph NativeCylindricalCommonWeightPicker
  NativeCylindricalSelectedComparison NativeRelativeContinuationMoving
  NativeContinuationBoundaryCollar NativeCylindricalBroken.Characters
open JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "IA" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) axes U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR axes U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "P₀" => originalHeightData hRef Up hUp axes (∅, false)
local notation "LowerFibre" => compactSupport edge (originalMovedLower G hRef Up hUp axes)
local notation "Upper" => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "Labels" => stripLabels
  (cobordismFixedBoundaryLower (NativeCylindricalTestWindow.outgoingProfile WB) LowerFibre) Upper
local notation "FixedUpper" => NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "hW" => contDiff_cylindricalTestProfile
  (NativeCylindricalTestWindow.H WB) (NativeCylindricalTestWindow.C WB + 1)
local notation "σ" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "hUpper" => upperBrane_support edge hR s

local instance physicalSelectedAreaTraceCharts :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance physicalSelectedAreaTraceManifold :
    IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local notation "area" => (JainFirst.Unconditional.CrossBlock.pairArea RD
  (lowerEmbedding G φ edge P₀ (profile := NativeCylindricalTestWindow.outgoingProfile WB) hW)
  (upperEmbedding edge hR s)
  (L₀ := cobordismFixedBoundaryLower (NativeCylindricalTestWindow.outgoingProfile WB) LowerFibre)
  (L₁ := Upper)
  (lowerEmbedding_range G φ edge P₀ (profile := NativeCylindricalTestWindow.outgoingProfile WB) hW)
  (upperEmbedding_range edge hR s)
  (lowerEmbedding_isLagrangian G φ edge P₀
    (profile := NativeCylindricalTestWindow.outgoingProfile WB) hW)
  (upperEmbedding_isLagrangian edge hR s) :
  PolygonClass (TopCat.of Target) Labels →ₗ[ℤ] ℝ)

/-- A fixed one-way comparison has one cap/collar/analytic allowance
on the full prescribed parameter ball and at the full original endpoints. -/
theorem selectedContinuation_energy_le_actualSewnArea_on_ball
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (input : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordFinish) FixedUpper)
    (output : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) FixedUpper)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c ∈ closedBall (0 : HilbertParameters) r,
      ∀ (u : ContinuationStrip (K.family.data c)
        (movingLowerTrack G edge hRef Up hUp WB axes forward)
        (fun _ ↦ FixedUpper) input.val output.val),
        u.energy ≤ area (actualSewnWholeClass WB
          (continuous_movingBoundaryClock forward) u LowerFibre Upper
          (fun _ ↦ rfl) (fun _ ↦ hUpper)) + B := by
  obtain ⟨Bcollar, hBcollar, hCollar⟩ :=
    exists_uniform_selectedCollar_area_bound (G := G) (φ := φ)
      («hRef» := hRef) (upper := Up) («hUpper» := hUp) WB s axes
  obtain ⟨Banalytic, hBanalytic, hAnalytic⟩ :=
    exists_selected_family_analytic_correction_bound_on_ball hQ W K hr
  obtain ⟨n, ψminus, ψplus, Gminus, Gplus, hCaps⟩ :=
    selectedContinuation_collaredClassIdentification_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he K input output
  refine ⟨Bcollar + Banalytic, add_nonneg hBcollar.le hBanalytic, ?_⟩
  intro c hc u
  obtain ⟨caps0, _, _⟩ := hCaps c u
  let caps : FullProductEndpointCaps WB forward u LowerFibre Upper ψminus ψplus :=
    Eq.mp (congrArg (fun U' : Set Target ↦ FullProductEndpointCaps WB forward u
      LowerFibre U' ψminus ψplus) hUpper) caps0
  have hMinus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) output
  have hPlus := Native.Gluing.chord_constant_of_zeroHamiltonian Datum
    (retainedData_hamiltonian_zero hQ W s p b) input
  let hSewn := caps.sewn_readbacks WB hMinus hPlus (fun _ ↦ rfl) (fun _ ↦ hUpper)
  obtain ⟨N, hN⟩ := caps.eventually_cappedWindow_class_eq_whole WB
    (fun _ ↦ rfl) (fun _ ↦ hUpper) hSewn Gminus Gplus hMinus hPlus
  let C := fun k ↦ caps.cappedWindow WB (fun _ ↦ rfl) (fun _ ↦ hUpper) hSewn k
  have hArea (k : ℕ) : area (C k).polygonClass =
      (integrationIntCochain (σ).val).hom (C k).ambientChain :=
    relativePhysicalArea_cappedWindow W s (C k)
  have hCapped : Tendsto (fun k ↦ area (C k).polygonClass) atTop
      (𝓝 (area (actualSewnWholeClass WB (continuous_movingBoundaryClock forward)
        u LowerFibre Upper (fun _ ↦ rfl) (fun _ ↦ hUpper)))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with k hk
    exact congrArg area (hN k hk).symm
  have hCorrection := caps.chain_area_correction_tendsto WB
    (fun _ ↦ rfl) (fun _ ↦ hUpper) hSewn hMinus hPlus
  have hError : Tendsto (fun k ↦ area (C k).polygonClass -
      actualStripAndCollarArea WB (movingBoundaryClock forward) u
        (caps.negativeCut k) (caps.positiveCut k)) atTop (𝓝 0) := by
    simpa only [hArea] using hCorrection
  have hBand (k : ℕ) : -Bcollar ≤
      fullArea (sphereProductForm RD) (WB).outgoingProfile (WB).incomingProfile
        (fun q ↦ movingBoundaryClock forward (stripParameter q))
        (fun q ↦ stripMap u.map (q, 0)) (caps.negativeCut k) (caps.positiveCut k) := by
    have h := hCollar Datum forward K c u
      (caps.negativeCut k) (caps.positiveCut k) (caps.cuts k).2.2.le
    rw [selectedCollarArea_eq_fullArea] at h
    exact (abs_le.mp h).1
  have hω : (σ).IsNondegenerate :=
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic RD)).isNondegenerate
  have h := energy_le_of_capped_windows hω u (K.family.cylindricalEnds c)
    ((Datum).hamiltonian.contMDiff.continuous) ((Datum).hamiltonian.contMDiff.continuous)
    caps.negative_tendsto caps.positive_tendsto hCapped hError hBand
    (hAnalytic c hc u)
  exact h.trans_eq (by ring)

/-- The one-way bound refers to the original collared class. Its fixed
ordered-end sewing defect is absorbed once, before the parameter and strip. -/
theorem selectedContinuation_energy_le_actualCollaredArea_on_ball
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (input : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordFinish) FixedUpper)
    (output : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) FixedUpper)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c ∈ closedBall (0 : HilbertParameters) r,
      ∀ (u : ContinuationStrip (K.family.data c)
        (movingLowerTrack G edge hRef Up hUp WB axes forward)
        (fun _ ↦ FixedUpper) input.val output.val),
        u.energy ≤ area (actualCollaredClass WB
          (continuous_movingBoundaryClock forward) u LowerFibre Upper
          (fun _ ↦ rfl) (fun _ ↦ hUpper)) + B := by
  classical
  obtain ⟨B, hB, hEnergy⟩ :=
    selectedContinuation_energy_le_actualSewnArea_on_ball hQ W s p b
      ordinaryAxes F aL hWeight he K input output hr
  by_cases hExists : ∃ c ∈ closedBall (0 : HilbertParameters) r,
      Nonempty (ContinuationStrip (K.family.data c)
        (movingLowerTrack G edge hRef Up hUp WB axes forward)
        (fun _ ↦ FixedUpper) input.val output.val)
  · obtain ⟨c₀, _hc₀, ⟨v⟩⟩ := hExists
    let defect := area (actualSewnWholeClass WB
        (continuous_movingBoundaryClock forward) v LowerFibre Upper
        (fun _ ↦ rfl) (fun _ ↦ hUpper)) -
      area (actualCollaredClass WB
        (continuous_movingBoundaryClock forward) v LowerFibre Upper
        (fun _ ↦ rfl) (fun _ ↦ hUpper))
    refine ⟨B + |defect|, add_nonneg hB (abs_nonneg _), ?_⟩
    intro c hc u
    have hClass := actualSewnWholeClass_sub_eq_original_of_endClocks WB
      (continuous_movingBoundaryClock forward) u LowerFibre Upper
      (fun _ ↦ rfl) (fun _ ↦ hUpper)
      (continuous_movingBoundaryClock forward) v
      (fun _ ↦ rfl) (fun _ ↦ hUpper) rfl rfl
    have hArea := congrArg area hClass
    simp only [map_sub] at hArea
    have h := hEnergy c hc u
    have hDefect := le_abs_self defect
    dsimp only [defect] at hDefect
    linarith
  · refine ⟨0, le_rfl, ?_⟩
    intro c hc u
    exact False.elim (hExists ⟨c, hc, ⟨u⟩⟩)

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
