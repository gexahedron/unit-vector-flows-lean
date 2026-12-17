module

public import JainFirst.Unconditional.MovingHomotopyLevels.Profile
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.AutonomousWindowMassConvergence
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.AutonomousWindowMassConvergence
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.SeparatedWindowEnergy
import all JainFirst.StripCompactnessRescaling
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! In an autonomous region the actual members agree with a single equation
on each bounded source window. Use the physical chart limit up to the two
edges and the exact density on the interior, where the edge lines are null. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingHomotopyLevels

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy
  Pairwise.NativeRelativeContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
  {low : ℕ → ChordInterval → Set M} {U : Set M} {x y : ℕ → C(ChordInterval, M)}

theorem on_window {D₀ D' : ContinuationData form} {l h : ChordInterval → Set M}
    {i o : C(ChordInterval,M)} (u : ContinuationStrip D₀ l h i o) (a : ℝ)
    {q : R2} (hq : q ∈ openStrip) (hD : AgreesAt D₀ D' (q+(a,0)) q) :
    continuationLimitDensity D' (stripMap (compactStripShift a u.map)) q =
      continuationDensity D₀ u.map (q+(a,0)) := by
  rw [← shifted_continuation_density_of_agrees u a hq hD,continuationLimitDensity_eq_native]
  rfl

variable [FiniteDimensional ℝ E] [I.Boundaryless]

theorem window_mass
    (hω : form.IsNondegenerate)
    (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (x n) (y n)) (a : ℕ → ℝ)
    (D' : ContinuationData form)
    {v : R2 → M} {V : Set R2} (hV : IsOpen V)
    (hv : ContMDiffOn IR I 1 v (closedStrip ∩ V))
    (hval : TendstoLocallyUniformlyOn
      (fun n ↦ stripMap (compactStripShift (a n) (u n).map)) v atTop (closedStrip ∩ V))
    (hj : ∀ p : M, TendstoLocallyUniformlyOn
      (fun n ↦ fderivWithin ℝ (extChartAt I p ∘ stripMap (compactStripShift (a n) (u n).map)) closedStrip)
      (fderivWithin ℝ (extChartAt I p ∘ v) closedStrip) atTop
      ((closedStrip ∩ V) ∩ v ⁻¹' (extChartAt I p).source))
    {W : Set R2} (hW : IsCompact W) (hWS : W ⊆ closedStrip ∩ V)
    (hA : ∀ᶠ n in atTop, ∀ q ∈ W ∩ openStrip, AgreesAt (D n) D' (q+(a n,0)) q) :
    Tendsto (fun n ↦ ∫ q in W, continuationDensity (D n) (u n).map (q + (a n,0))) atTop
      (𝓝 (∫ q in W, continuationLimitDensity D' v q)) := by
  classical
  let S := closedStrip ∩ V
  let m (n : ℕ) := compactStripShift (a n) (u n).map
  let f (n : ℕ) := stripMap (m n)
  let e (n : ℕ) := continuationLimitDensity D' (f n)
  let eLim := continuationLimitDensity D' v
  have hf (n : ℕ) : ContMDiffOn IR I 1 (f n) closedStrip :=
    ((u n).compactStripShift_smooth (a n)).of_le (by simp)
  have hJoint (x : R2) (hx : x ∈ S) :=
    window_density_joint (D := D') hω hV hf hv hval hj hx
  have hp (x : R2) (hx : x ∈ S) (hxO : x ∈ openStrip) :
      Tendsto (fun n ↦ e n x) atTop (𝓝 (eLim x)) := by
    obtain ⟨B,hB,hEq⟩ := hJoint x hx
    have hc : Tendsto (fun n : ℕ ↦ (n,x)) atTop (atTop ×ˢ 𝓝[S ∩ openStrip] x) :=
      tendsto_id.prodMk (tendsto_const_nhdsWithin ⟨hx,hxO⟩)
    rw [hEq hxO] at hB
    exact hB.comp hc
  have hLocal (x : W) : ∃ r > 0, ∃ B : ℝ, ∀ᶠ n in atTop,
      ∀ q ∈ (S ∩ openStrip) ∩ ball x.1 r, ‖e n q‖ ≤ B := by
    obtain ⟨b,hb,_⟩ := hJoint x (hWS x.2)
    obtain ⟨N,hN,T,hT,ht⟩ := eventually_prod_iff.1 (hb.eventually (ball_mem_nhds b zero_lt_one))
    obtain ⟨r,hr,hBall⟩ := Metric.mem_nhdsWithin_iff.1 hT
    refine ⟨r,hr,1 + ‖b‖,hN.mono fun n hn q hq ↦ ?_⟩
    have h₁ : ‖e n q - b‖ ≤ 1 :=
      (by simpa only [Metric.mem_ball, dist_eq_norm] using ht hn (hBall ⟨hq.2,hq.1⟩) :
        ‖e n q - b‖ < 1).le
    calc
      ‖e n q‖ = ‖(e n q - b) + b‖ := by rw [sub_add_cancel]
      _ ≤ ‖e n q - b‖ + ‖b‖ := norm_add_le _ _
      _ ≤ 1 + ‖b‖ := by linarith
  choose r hr b hb using hLocal
  obtain ⟨t,ht⟩ := hW.elim_finite_subcover (fun q : W ↦ ball q.1 (r q))
    (fun _ ↦ isOpen_ball) (fun z hz ↦ mem_iUnion.2 ⟨⟨z,hz⟩,mem_ball_self (hr ⟨z,hz⟩)⟩)
  obtain ⟨B,hB,hTb⟩ := exists_nonneg_ge_of_finset t b
  have hBound : ∀ᶠ n in atTop, ∀ᵐ q ∂volume.restrict W, ‖e n q‖ ≤ B := by
    filter_upwards [(Finset.eventually_all t).2 (fun q _ ↦ hb q)] with n hn
    refine (ae_restrict_iff' hW.measurableSet).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip (fun q hq ↦ (hWS hq).1)]
      with q hqO hqW
    obtain ⟨z,hz,hzq⟩ := mem_iUnion₂.1 (ht hqW)
    exact (hn z hz q ⟨⟨hWS hqW,hqO hqW⟩,hzq⟩).trans (hTb _ hz)
  have hShiftInt (n : ℕ) : IntegrableOn
      (fun q ↦ continuationDensity (D n) (u n).map (q + (a n,0))) W :=
    ((continuationShift_measurePreserving (a n)).integrableOn_image
      (Homeomorph.addRight (a n,0)).measurableEmbedding).1
      ((continuationDensity_integrable_closed (u n)).mono_set
        (shiftedContinuationWindow_subset_closedStrip _ (fun q hq ↦ (hWS hq).1)))
  have hMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (e n) (volume.restrict W) := by
    filter_upwards [hA] with n hn
    apply (hShiftInt n).aestronglyMeasurable.congr
    refine (ae_restrict_iff' hW.measurableSet).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip (fun q hq ↦ (hWS hq).1)] with q hqO hqW
    exact (on_window (u n) (a n) (hqO hqW) (hn q ⟨hqW,hqO hqW⟩)).symm
  have hlim : ∀ᵐ q ∂volume.restrict W, Tendsto (fun n ↦ e n q) atTop (𝓝 (eLim q)) := by
    refine (ae_restrict_iff' hW.measurableSet).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip (fun q hq ↦ (hWS hq).1)] with q hqO hqW
    exact hp q (hWS hqW) (hqO hqW)
  let _ : IsFiniteMeasure ((volume : Measure R2).restrict W) := ⟨by
    simp only [Measure.restrict_apply_univ]
    exact hW.measure_lt_top⟩
  have hInt : Integrable (fun _ : R2 ↦ B) (volume.restrict W) := integrable_const B
  have hM := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) hMeas hBound hInt hlim
  refine hM.congr' (hA.mono fun n hn ↦ integral_congr_ae ?_)
  refine (ae_restrict_iff' hW.measurableSet).2 ?_
  filter_upwards [closedStrip_ae_le_openStrip (fun q hq ↦ (hWS hq).1)] with q hqO hqW
  exact on_window (u n) (a n) (hqO hqW) (hn q ⟨hqW,hqO hqW⟩)

end JainFirst.Unconditional.MovingHomotopyLevels
