module

public import JainFirst.Unconditional.ContinuationBreakingPreglue.Main
import all JainFirst.Unconditional.ContinuationPreglueClass.NegativeNeckDisplacement

/-! Adapted from the verified fixed-label displacement proof; the lower analytic
track remains the original variable track. Uniform physical displacement of the literal positive splice from
the matched full chord in the retained chord-flow chart. Only the original
half-neck shifts, cutoff, and continuous ends are used. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open TauCeti.Floer (pregluingCutoff pregluingCutoff_nonneg pregluingCutoff_le_one)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local notation "CI" => ChordInterval

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form}
  {K : ContinuationData form} {L₀ L₁ : Set M}
  {lower : CI → Set M}
  {middle input : HamiltonianChord P L₀ L₁} {output : C(CI,M)}
  (C : ChordFlowCoordinates P L₀ L₁ middle.val V)
  (w : ContinuationStrip K lower (fun _ ↦ L₁) middle.val output)
  (u : Strip P input middle)

/-- The exact positive splice tends uniformly to the full matched physical
chord, before any nonlinear correction or energy convergence. -/
theorem eventually_positiveMovingPreglue_splice_close_chord
    (hAt : ∀ᶠ R : ℝ in atTop, PositiveBreakingPreglueAtLength C w u R)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ s : ℝ, |s - R / 2| < 1 → ∀ t : CI,
      dist (positiveBreakingPreglue C w u R (stripParameter s,t)) (middle.val t) < ε := by
  obtain ⟨η,hη,hTube⟩ := ContinuationPreglueClass.exists_negativeChordChart_small_displacement C hε
  have hHalf : Tendsto (fun R : ℝ ↦ R/2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have hSmall := hHalf.eventually
    (StripGluing.eventually_commonChart_neck C.chart.toOpenPartialHomeomorph
      C.center_mem C.center_zero (C.tendsto_straight_atTop w.map w.atInput)
      (C.tendsto_straight_atBot u.map u.atOutput) (half_pos hη))
  filter_upwards [hAt,hSmall] with R hR hBuffer s hs t
  let z : ℝ × ℝ := (s - R/2,t.val)
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  have hz : z ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨by change -2 ≤ s - R/2; linarith,
      by change s - R/2 ≤ 2; linarith⟩, t.property⟩
  have h := hBuffer z hz
  have hW : z + (R/2,0) = (s,t.val) := by
    apply Prod.ext
    · change (s - R/2) + R/2 = s
      ring
    · simp [z]
  have hU : z - (R/2,0) = ((s,t.val) : ℝ × ℝ) - (R,0) := by
    apply Prod.ext
    · change (s - R/2) - R/2 = s - R
      ring
    · rfl
  rw [hW,hU] at h
  let w₀ := C.chart (C.straight w.map (s,t.val))
  let u₀ := C.chart (C.straight u.map (((s,t.val) : ℝ × ℝ) - (R,0)))
  let a := pregluingCutoff (s - R/2)
  let b := pregluingCutoff (-(s - R/2))
  have ha : 0 ≤ a := pregluingCutoff_nonneg _
  have hb : 0 ≤ b := pregluingCutoff_nonneg _
  have hA : a ≤ 1 := pregluingCutoff_le_one _
  have hB : b ≤ 1 := pregluingCutoff_le_one _
  have hWg : ‖w₀‖ < η/2 := h.2.2.1
  have hUg : ‖u₀‖ < η/2 := h.2.2.2
  have hSmallNorm : ‖a • w₀ + b • u₀‖ < η := by
    calc
      ‖a • w₀ + b • u₀‖ ≤ ‖a • w₀‖ + ‖b • u₀‖ := norm_add_le _ _
      _ = a * ‖w₀‖ + b * ‖u₀‖ := by
        simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
      _ ≤ ‖w₀‖ + ‖u₀‖ := add_le_add
        (mul_le_of_le_one_left (norm_nonneg _) hA) (mul_le_of_le_one_left (norm_nonneg _) hB)
      _ < η := by linarith only [hWg,hUg]
  have hForm : positiveBreakingPreglue C w u R (stripParameter s,t) =
      C.flow t.val (C.positiveSplice w.map u.map R (s,t.val)) := by
    simpa only [stripMap, projIcc_of_mem zero_le_one t.property,
      ChordFlowCoordinates.positiveFormula] using
      hR.formula (s,t.val) (show (s,t.val) ∈ Floer.closedStrip from t.property)
  rw [hForm, C.positiveSplice_window w.map u.map hs]
  exact hTube t (a • w₀ + b • u₀) hSmallNorm

end JainFirst.Unconditional.ContinuationCoherentClass

/-- info: 'JainFirst.Unconditional.ContinuationCoherentClass.eventually_positiveMovingPreglue_splice_close_chord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCoherentClass.eventually_positiveMovingPreglue_splice_close_chord
