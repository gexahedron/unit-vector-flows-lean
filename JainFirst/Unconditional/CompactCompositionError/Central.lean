module

public import JainFirst.Unconditional.CompactCompositionError.Splice
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.StripGluingSmooth

/-! The unperturbed compact round trip has the middle coefficients on the splice window. Only the two decaying first jets contribute there. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionError

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width

variable {E H M V A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {γ : C(ChordInterval, M)}

  (C : ChordFlowCoordinates P L₀ L₁ γ V)
  (a b : C(Square, M))

theorem splice_germ {T : ℝ} (h : Good C a b T)
    {z : Point} (hz : z ∈ openStrip) (hw : |z.1| ≤ 1) :
    (stripMap (splice C a b T) =ᶠ[𝓝 z]
      fun q ↦ C.flow q.2 (C.chart.symm (cutoffCoordinate C a b T q))) ∧
    (∀ᶠ q in 𝓝 z, cutoffCoordinate C a b T q ∈ C.chart.target) := by
  let U : Set Point := {q | |q.1| < 2} ∩ openStrip
  have hopen : IsOpen U := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_Ioo.preimage continuous_snd)
  have hmem : z ∈ U := ⟨hw.trans_lt one_lt_two,hz⟩
  have hg : ∀ᶠ q in 𝓝 z, stripMap (splice C a b T) q =
      C.flow q.2 (C.chart.symm (cutoffCoordinate C a b T q)) ∧
      cutoffCoordinate C a b T q ∈ C.chart.target := by
    filter_upwards [hopen.mem_nhds hmem] with q hq
    have hc : q ∈ closedStrip := Ioo_subset_Icc_self hq.2
    obtain ⟨ha,hb,hx⟩ := h.chart q ⟨abs_le.mp hq.1.le,hc⟩
    refine ⟨?_,hx⟩
    rw [h.read q hc]
    unfold formula
    rw [StripGluing.chartPreglue_eq_inverse _ _ _ ha hb]
    rfl
  exact ⟨hg.mono fun _ hq ↦ hq.1,hg.mono fun _ hq ↦ hq.2⟩

theorem central_bound
    [FiniteDimensional ℝ E] [I.Boundaryless]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ A]
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (ha : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap a) closedStrip)
    (hb : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap b) closedStrip)
    (h₁ : ∀ t, a (chordFinish, t) = γ t)
    (h₂ : ∀ t, b (chordStart, t) = γ t)
    {rate K : ℝ} (hrate : 0 < rate) (hK : 0 < K)
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Width,
      C.straight a (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight a (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight a) closedStrip (s, t)‖ ≤
            K * Real.exp (-(rate * s)))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Width,
      C.straight b (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight b (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight b) closedStrip (s, t)‖ ≤
            K * Real.exp (rate * s)) :
    ∃ B > (0 : ℝ), ∀ᶠ T in atTop, ∀ z ∈ openStrip, |z.1| ≤ 1 →
      ∀ D : ContinuationData form, D.ExactOnStripData P {z.1} →
      ‖(show A from mfderiv I 𝓘(ℝ, A) i (stripMap (splice C a b T) z)
        (continuationNativeResidual D (splice C a b T) z))‖ ≤
          B * Real.exp (-(rate * T)) := by
  obtain ⟨r, hr, _, D₀, hD, hphysical⟩ := exists_ambient_residual_chart_bound i C
  obtain ⟨B₀, hB₀, hjet⟩ := eventually_cutoffCoordinate_C1 C a b ha hb hrate hK hu hv
  have hexp : Tendsto (fun T : ℝ ↦ B₀ * Real.exp (-(rate * T))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hrate)).const_mul B₀
  refine ⟨(D₀ + 1) * B₀, mul_pos (by linarith) hB₀, ?_⟩
  filter_upwards [eventually_good C a b ha hb h₁ h₂,hjet,hexp.eventually (gt_mem_nhds hr)]
    with T hgood hjetT hsmall
  intro z hz hw D hExact
  have hsize := hjetT z ⟨abs_le.mp hw,hz⟩
  obtain ⟨hmap,htarget⟩ := splice_germ C a b hgood hz hw
  have hξ := coordinate_differentiableAt_of_physical_germ C (splice C a b T)
    hgood.smooth (cutoffCoordinate C a b T) hz hmap htarget
  have hc : ‖cutoffCoordinate C a b T z‖ ≤ r :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hsize.trans hsmall.le)
  calc
    _ ≤ D₀ * ‖fderiv ℝ (cutoffCoordinate C a b T) z‖ :=
      hphysical D _ _ z hz hξ hc hmap hExact
    _ ≤ D₀ * (B₀ * Real.exp (-(rate * T))) :=
      mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (norm_nonneg _)).trans hsize) hD
    _ ≤ (D₀ + 1) * B₀ * Real.exp (-(rate * T)) := by
      nlinarith [Real.exp_pos (-(rate * T))]

end JainFirst.Unconditional.CompactCompositionError
