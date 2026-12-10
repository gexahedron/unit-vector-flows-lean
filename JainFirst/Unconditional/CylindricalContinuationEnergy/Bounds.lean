module

public import JainFirst.Unconditional.CylindricalContinuationEnergy.Core
public import JainFirst.Unconditional.CylindricalContinuationEnergy.Endpoints
public import JainFirst.Unconditional.CylindricalContinuationEnergy.PhysicalAreaRelative
public import JainFirst.Unconditional.CylindricalContinuationEnergy.PhysicalAreaSelected
public import JainFirst.Unconditional.ContinuationCollaredAreaDegree.SelectedApplication
public import JainFirst.Unconditional.ContinuationCollaredAreaDegree.SelectedRelativeApplication

/-!
# Uniform energy in the original graph degree

The degree is the existing full-graph `movingEvaluation` of the same
unflattened collared class. A reference is selected from the whole
fixed-end family, including every neck and allowed parameter, before the
variable solution. The actual complete endpoint carriers are finite,
so the final constant precedes both endpoints as well.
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

local instance energyBoundsTraceCharts :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance energyBoundsTraceManifold :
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

local notation "ev" => (movingEvaluation G φ edge (chordTimeOneHomeomorph P₀
  (sphereProductForm_isSymplectic (Dart E)))
  (chordTimeOneHomotopic P₀ (sphereProductForm_isSymplectic (Dart E)))
  hR (Fact.out (p := R < 1 / 8)) s (NativeCylindricalTestWindow.outgoingProfile WB) :
  PolygonClass (TopCat.of Target) Labels →ₗ[ℤ] (E → ℤ))

/-- For fixed complete ends, one degree-energy constant works on the
entire original relative family, before its neck, parameter and solution. -/
theorem selectedRelativeContinuation_energy_le_originalDegree_fixed_ends
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (Kfirst : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (Ksecond : Family G φ edge hRef Up hUp hR WB s axes Datum (!forward))
    (bfirst bsecond : HilbertParameters)
    (input output : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) FixedUpper)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (hT : 0 ≤ T)
      (c : HilbertParameters × HilbertParameters), c ∈ closedBall 0 r →
      ∀ (u : ContinuationStrip
        (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
        (lowerTrack G edge hRef Up hUp WB axes forward T)
        (fun _ ↦ FixedUpper) input.val output.val),
        u.energy ≤ (2 * Real.pi) * ((∑ e : E,
          ev (actualCollaredClass WB (continuous_relativeCompactClock forward hT) u
            LowerFibre Upper (fun _ ↦ rfl) (fun _ ↦ hUpper)) e : ℤ) : ℝ) + C := by
  obtain ⟨B, _hB, hArea⟩ :=
    selectedRelativeContinuation_energy_le_actualCollaredArea_on_ball hQ W s p b
      ordinaryAxes F aL hWeight he Kfirst Ksecond bfirst bsecond input output hr
  let X := Σ T : {T : ℝ // 0 ≤ T},
    Σ c : {c : HilbertParameters × HilbertParameters // c ∈ closedBall 0 r},
      ContinuationStrip
        (translatedData Kfirst.family Ksecond.family bfirst bsecond T.val c.val)
        (lowerTrack G edge hRef Up hUp WB axes forward T.val)
        (fun _ ↦ FixedUpper) input.val output.val
  let cls (x : X) := actualCollaredClass WB
    (continuous_relativeCompactClock forward x.1.property) x.2.2
    LowerFibre Upper (fun _ ↦ rfl) (fun _ ↦ hUpper)
  let degree (x : X) : ℤ := ∑ e : E, ev (cls x) e
  have hBound (x : X) : x.2.2.energy ≤ area (cls x) + B :=
    hArea x.1.val x.1.property x.2.1.val x.2.1.property x.2.2
  have hCalibration (x y : X) : area (cls x) - area (cls y) =
      (2 * Real.pi) * ((degree x - degree y : ℤ) : ℝ) := by
    have h := selectedRelativeContinuation_actualCollaredArea_eq_originalDegree
      hQ W s p b Kfirst Ksecond bfirst bsecond input output
      x.1.property y.1.property x.2.1.val y.2.1.val x.2.2 y.2.2
    simpa only [cls, degree, map_sub, Pi.sub_apply, Finset.sum_sub_distrib] using h
  obtain ⟨C, hC, hEnergy⟩ := exists_energy_bound_of_area_calibration
    (fun x : X ↦ x.2.2.energy) (fun x ↦ area (cls x)) degree (2 * Real.pi) B
    hBound hCalibration
  exact ⟨C, hC, fun T hT c hc u ↦ hEnergy ⟨⟨T, hT⟩, ⟨c, hc⟩, u⟩⟩

/-- The actual one-way comparison strips satisfy the same bound in
their original degree on the whole prechosen parameter ball. -/
theorem selectedContinuation_energy_le_originalDegree_fixed_ends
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
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ closedBall (0 : HilbertParameters) r,
      ∀ (u : ContinuationStrip (K.family.data c)
        (movingLowerTrack G edge hRef Up hUp WB axes forward)
        (fun _ ↦ FixedUpper) input.val output.val),
        u.energy ≤ (2 * Real.pi) * ((∑ e : E,
          ev (actualCollaredClass WB (continuous_movingBoundaryClock forward) u
            LowerFibre Upper (fun _ ↦ rfl) (fun _ ↦ hUpper)) e : ℤ) : ℝ) + C := by
  obtain ⟨B, _hB, hArea⟩ :=
    selectedContinuation_energy_le_actualCollaredArea_on_ball hQ W s p b
      ordinaryAxes F aL hWeight he K input output hr
  let X := Σ c : {c : HilbertParameters // c ∈ closedBall 0 r},
    ContinuationStrip (K.family.data c.val)
      (movingLowerTrack G edge hRef Up hUp WB axes forward)
      (fun _ ↦ FixedUpper) input.val output.val
  let cls (x : X) := actualCollaredClass WB (continuous_movingBoundaryClock forward)
    x.2 LowerFibre Upper (fun _ ↦ rfl) (fun _ ↦ hUpper)
  let degree (x : X) : ℤ := ∑ e : E, ev (cls x) e
  have hBound (x : X) : x.2.energy ≤ area (cls x) + B :=
    hArea x.1.val x.1.property x.2
  have hCalibration (x y : X) : area (cls x) - area (cls y) =
      (2 * Real.pi) * ((degree x - degree y : ℤ) : ℝ) := by
    have h := selectedContinuation_actualCollaredArea_eq_originalDegree
      hQ W s p b K input output x.1.val y.1.val x.2 y.2
    simpa only [cls, degree, map_sub, Pi.sub_apply, Finset.sum_sub_distrib] using h
  obtain ⟨C, hC, hEnergy⟩ := exists_energy_bound_of_area_calibration
    (fun x : X ↦ x.2.energy) (fun x ↦ area (cls x)) degree (2 * Real.pi) B
    hBound hCalibration
  exact ⟨C, hC, fun c hc u ↦ hEnergy ⟨⟨c, hc⟩, u⟩⟩

/-- One nonnegative constant bounds every original translated relative
continuation, independently of its complete ordered endpoints, parameter
in the prescribed ball, solution, and every nonnegative round-trip neck. -/
theorem selectedRelativeContinuation_uniform_energy_le_originalDegree
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (Kfirst : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (Ksecond : Family G φ edge hRef Up hUp hR WB s axes Datum (!forward))
    (bfirst bsecond : HilbertParameters) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (input output : HamiltonianChord Datum
        (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) FixedUpper)
        (T : ℝ) (hT : 0 ≤ T) (c : HilbertParameters × HilbertParameters),
        c ∈ closedBall 0 r →
        ∀ (u : ContinuationStrip
          (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
          (lowerTrack G edge hRef Up hUp WB axes forward T)
          (fun _ ↦ FixedUpper) input.val output.val),
          u.energy ≤ (2 * Real.pi) * ((∑ e : E,
            ev (actualCollaredClass WB (continuous_relativeCompactClock forward hT) u
              LowerFibre Upper (fun _ ↦ rfl) (fun _ ↦ hUpper)) e : ℤ) : ℝ) + C := by
  classical
  let Chords := HamiltonianChord Datum
    (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) FixedUpper
  let : Finite Chords := retained_moving_start_chords_finite hQ W s p b he forward
  let X (i : Chords × Chords) := Σ T : {T : ℝ // 0 ≤ T},
    Σ c : {c : HilbertParameters × HilbertParameters // c ∈ closedBall 0 r},
      ContinuationStrip
        (translatedData Kfirst.family Ksecond.family bfirst bsecond T.val c.val)
        (lowerTrack G edge hRef Up hUp WB axes forward T.val)
        (fun _ ↦ FixedUpper) i.1.val i.2.val
  let energy (i : Chords × Chords) (x : X i) := x.2.2.energy
  let degree (i : Chords × Chords) (x : X i) : ℤ := ∑ e : E,
    ev (actualCollaredClass WB (continuous_relativeCompactClock forward x.1.property)
      x.2.2 LowerFibre Upper (fun _ ↦ rfl) (fun _ ↦ hUpper)) e
  have hBound (i : Chords × Chords) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : X i, energy i x ≤ (2 * Real.pi) * (degree i x : ℝ) + C := by
    obtain ⟨C, hC, hEnergy⟩ :=
      selectedRelativeContinuation_energy_le_originalDegree_fixed_ends hQ W s p b
        ordinaryAxes F aL hWeight he Kfirst Ksecond bfirst bsecond i.1 i.2 hr
    exact ⟨C, hC, fun x ↦ hEnergy x.1.val x.1.property x.2.1.val x.2.1.property x.2.2⟩
  obtain ⟨C, hC, hEnergy⟩ := exists_uniform_energy_bound_of_finite_fibres
    energy degree (2 * Real.pi) hBound
  exact ⟨C, hC, fun input output T hT c hc u ↦
    hEnergy (input, output) ⟨⟨T, hT⟩, ⟨c, hc⟩, u⟩⟩

/-- The same finite-endpoint argument gives one constant for every
original one-way comparison strip on the prechosen parameter ball. -/
theorem selectedContinuation_uniform_energy_le_originalDegree
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (input : HamiltonianChord Datum
        (movingLowerTrack G edge hRef Up hUp WB axes forward chordFinish) FixedUpper)
        (output : HamiltonianChord Datum
          (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) FixedUpper)
        (c : HilbertParameters), c ∈ closedBall 0 r →
        ∀ (u : ContinuationStrip (K.family.data c)
          (movingLowerTrack G edge hRef Up hUp WB axes forward)
          (fun _ ↦ FixedUpper) input.val output.val),
          u.energy ≤ (2 * Real.pi) * ((∑ e : E,
            ev (actualCollaredClass WB (continuous_movingBoundaryClock forward) u
              LowerFibre Upper (fun _ ↦ rfl) (fun _ ↦ hUpper)) e : ℤ) : ℝ) + C := by
  classical
  let Input := HamiltonianChord Datum
    (movingLowerTrack G edge hRef Up hUp WB axes forward chordFinish) FixedUpper
  let Output := HamiltonianChord Datum
    (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) FixedUpper
  let : Finite Input := retained_moving_finish_chords_finite hQ W s p b he forward
  let : Finite Output := retained_moving_start_chords_finite hQ W s p b he forward
  let X (i : Input × Output) := Σ c : {c : HilbertParameters // c ∈ closedBall 0 r},
    ContinuationStrip (K.family.data c.val)
      (movingLowerTrack G edge hRef Up hUp WB axes forward)
      (fun _ ↦ FixedUpper) i.1.val i.2.val
  let energy (i : Input × Output) (x : X i) := x.2.energy
  let degree (i : Input × Output) (x : X i) : ℤ := ∑ e : E,
    ev (actualCollaredClass WB (continuous_movingBoundaryClock forward) x.2
      LowerFibre Upper (fun _ ↦ rfl) (fun _ ↦ hUpper)) e
  have hBound (i : Input × Output) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : X i, energy i x ≤ (2 * Real.pi) * (degree i x : ℝ) + C := by
    obtain ⟨C, hC, hEnergy⟩ :=
      selectedContinuation_energy_le_originalDegree_fixed_ends hQ W s p b
        ordinaryAxes F aL hWeight he K i.1 i.2 hr
    exact ⟨C, hC, fun x ↦ hEnergy x.1.val x.1.property x.2⟩
  obtain ⟨C, hC, hEnergy⟩ := exists_uniform_energy_bound_of_finite_fibres
    energy degree (2 * Real.pi) hBound
  exact ⟨C, hC, fun input output c hc u ↦ hEnergy (input, output) ⟨⟨c, hc⟩, u⟩⟩

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
