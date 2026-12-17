module

public import JainFirst.Unconditional.ContinuationBreakingPreglue.Main

/-! Uniform physical displacement of the literal negative splice from
the matched full chord in the retained chord-flow chart. This only uses
the original half-neck shifts, the existing cutoff and continuous ends. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationPreglueClass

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
  {middle output : HamiltonianChord P L₀ L₁} {input : C(CI,M)}
  (C : ChordFlowCoordinates P L₀ L₁ middle.val V)

/-- Uniformly in transverse time, the original forward flow of the original
inverse chart sends small coordinates close to the full matched chord. -/
private theorem exists_negativeChordChart_small_displacement
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ t : CI, ∀ z : V, ‖z‖ < η →
      dist (C.flow t.val (C.chart.toOpenPartialHomeomorph.symm z)) (middle.val t) < ε := by
  let ψ := C.chart.toOpenPartialHomeomorph
  have hzero : (0 : V) ∈ ψ.target := C.center_zero ▸ ψ.map_source C.center_mem
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp ψ.open_target 0 hzero
  let S : Set (ℝ × V) := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : V) (r/2)
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hIn : ∀ p ∈ S, p.2 ∈ ψ.target := fun p hp ↦
    hBall ((closedBall_subset_ball (half_lt_self hr)) hp.2)
  have hEval : ContinuousOn (fun p : ℝ × V ↦ C.flow p.1 (ψ.symm p.2)) S := by
    have hA : ContinuousOn (fun p : ℝ × V ↦ (p.1,ψ.symm p.2)) S :=
      continuous_fst.continuousOn.prodMk (ψ.continuousOn_symm.comp continuous_snd.continuousOn hIn)
    have hFlow : Continuous (fun p : ℝ × M ↦ C.flow p.1 p.2) := C.flow_smooth.continuous
    exact hFlow.continuousOn.comp hA (mapsTo_univ _ _)
  obtain ⟨η,hη,hUC⟩ := Metric.uniformContinuousOn_iff.1
    (hS.uniformContinuousOn_of_continuous hEval) ε hε
  have hInv : ψ.symm 0 = middle.val chordStart := by
    have he : ψ (middle.val chordStart) = 0 := C.center_zero
    rw [← he]
    exact ψ.left_inv C.center_mem
  have hChord (t : CI) : C.flow t.val (ψ.symm 0) = middle.val t := by
    rw [hInv]
    exact (C.chord_eq t).symm
  refine ⟨min (r/2) η, lt_min (half_pos hr) hη, fun t z hz ↦ ?_⟩
  have hzS : (t.val,z) ∈ S := ⟨t.property,
    by simpa only [mem_closedBall,dist_zero_right] using (hz.trans_le (min_le_left _ _)).le⟩
  have hz₀ : (t.val,(0 : V)) ∈ S := ⟨t.property, mem_closedBall_self (half_pos hr).le⟩
  rw [← hChord t]
  apply hUC _ hzS _ hz₀
  simpa only [Prod.dist_eq,dist_self,dist_zero_right,max_eq_right (norm_nonneg z)] using
    hz.trans_le (min_le_right _ _)

variable
  (w : ContinuationStrip K (fun _ ↦ L₀) (fun _ ↦ L₁) input middle.val)
  (u : Strip P middle output)

/-- The exact in-splice physical displacement of the original negative
preglue tends uniformly to zero before any nonlinear correction. -/
theorem eventually_negativePreglue_splice_close_chord
    (hAt : ∀ᶠ R : ℝ in atTop, NegativeBreakingPreglueAtLength C w u R)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ s : ℝ, |s + R / 2| < 1 → ∀ t : CI,
      dist (negativeBreakingPreglue C w u R (stripParameter s,t)) (middle.val t) < ε := by
  obtain ⟨η,hη,hTube⟩ := exists_negativeChordChart_small_displacement C hε
  have hHalf : Tendsto (fun R : ℝ ↦ R/2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have hSmall := hHalf.eventually
    (StripGluing.eventually_commonChart_neck C.chart.toOpenPartialHomeomorph
      C.center_mem C.center_zero (C.tendsto_straight_atTop u.map u.atInput)
      (C.tendsto_straight_atBot w.map w.atOutput) (half_pos hη))
  filter_upwards [hAt,hSmall] with R hR hBuffer s hs t
  let z : ℝ × ℝ := (s + R/2,t.val)
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  have hz : z ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨by change -2 ≤ s + R/2; linarith,
      by change s + R/2 ≤ 2; linarith⟩, t.property⟩
  have h := hBuffer z hz
  have hL : z + (R/2,0) = ((s,t.val) : ℝ × ℝ) + (R,0) := by
    apply Prod.ext
    · change (s + R/2) + R/2 = s + R
      ring
    · rfl
  have hW : z - (R/2,0) = (s,t.val) := by
    apply Prod.ext
    · change (s + R/2) - R/2 = s
      ring
    · simp [z]
  rw [hL,hW] at h
  let u₀ := C.chart (C.straight u.map (((s,t.val) : ℝ × ℝ) + (R,0)))
  let w₀ := C.chart (C.straight w.map (s,t.val))
  let a := pregluingCutoff (s + R/2)
  let b := pregluingCutoff (-(s + R/2))
  have ha : 0 ≤ a := pregluingCutoff_nonneg _
  have hb : 0 ≤ b := pregluingCutoff_nonneg _
  have hA : a ≤ 1 := pregluingCutoff_le_one _
  have hB : b ≤ 1 := pregluingCutoff_le_one _
  have hUg : ‖u₀‖ < η/2 := h.2.2.1
  have hWg : ‖w₀‖ < η/2 := h.2.2.2
  have hSmallNorm : ‖a • u₀ + b • w₀‖ < η := by
    calc
      ‖a • u₀ + b • w₀‖ ≤ ‖a • u₀‖ + ‖b • w₀‖ := norm_add_le _ _
      _ = a * ‖u₀‖ + b * ‖w₀‖ := by
        simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
      _ ≤ ‖u₀‖ + ‖w₀‖ := add_le_add
        (mul_le_of_le_one_left (norm_nonneg _) hA) (mul_le_of_le_one_left (norm_nonneg _) hB)
      _ < η := by linarith only [hUg,hWg]
  have hForm : negativeBreakingPreglue C w u R (stripParameter s,t) =
      C.flow t.val (C.negativeSplice w.map u.map R (s,t.val)) := by
    simpa only [stripMap, projIcc_of_mem zero_le_one t.property,
      ChordFlowCoordinates.negativeFormula] using
      hR.formula (s,t.val) (show (s,t.val) ∈ Floer.closedStrip from t.property)
  rw [hForm, C.negativeSplice_window w.map u.map hs]
  exact hTube t (a • u₀ + b • w₀) hSmallNorm

end JainFirst.Unconditional.ContinuationPreglueClass

/-- info: 'JainFirst.Unconditional.ContinuationPreglueClass.eventually_negativePreglue_splice_close_chord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationPreglueClass.eventually_negativePreglue_splice_close_chord
