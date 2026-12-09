module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.GraphClosedEquation
public import JainFirst.StripBubble3Boundary
public import JainFirst.StableExtraction3PlaneRescaling
public import JainFirst.Unconditional.Extraction.LevelChartConvergence
import all JainFirst.StripCompactnessRescaling

/-! A normalized continuation graph is precomposed by the genuinely chosen
holomorphic affine maps. The same local theorem works on whole-plane or
closed half-plane windows, retaining the actual graph equation and exactly
the physical derivative normalization, including the upper-edge rotation. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Ic" => 𝓘(ℝ,ℂ)

/-- On an actual rescaled compact window the normalization is measured in
the original graph embedding, not in a surrogate equation or chart. -/
theorem rescaled_graph_window_equation_and_derivative
    {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (he : ContMDiff I 𝓘(ℝ,W) ∞ e)
    {J : SmoothAlmostComplexStructure I M} {w : ℂ → M}
    {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hw : ContMDiffOn Ic I ∞ w (complexStrip ∩ Ω))
    (hCR : ∀ z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ Ω,
      mfderiv Ic I w z Complex.I = J (w z) (mfderiv Ic I w z (1 : ℂ)))
    {a : ℂ → ℂ} {S : Set ℂ} {z : ℂ} (hz : z ∈ S)
    (hS : UniqueDiffWithinAt ℝ S z) (hm : MapsTo a S (complexStrip ∩ Ω))
    (ha : DifferentiableAt ℂ a z) :
    (mfderivWithin Ic I (w ∘ a) S z Complex.I =
      J (w (a z)) (mfderivWithin Ic I (w ∘ a) S z (1 : ℂ))) ∧
    ‖fderivWithin ℝ (e ∘ w ∘ a) S z‖ =
      ‖fderivWithin ℝ (e ∘ w) complexStrip (a z)‖ * ‖deriv a z‖ := by
  constructor
  · exact closed_graph_comp_equation (J := J) hΩ hw hCR hz hS hm ha
  · have hd := ((contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn hw)).differentiableOn
      (by simp)) _ (hm hz)
    have h := StableExtraction.norm_fderivWithin_comp_complex hS hm ha hd
    rw [fderivWithin_inter (hΩ.mem_nhds (hm hz).2)] at h
    simpa only [Function.comp_assoc] using h

/-- The complex affine maps at normalized distances escaping from both
edges lie in the actual open strip on every fixed finite window. -/
theorem eventually_planeAffine_maps_openStrip
    {c : ℕ → ℂ} {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hb : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
    (ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop atTop)
    (r : ℝ) :
    ∀ᶠ n in atTop, MapsTo (StableExtraction.planeRescale (c n) (ε n)) (closedBall 0 r)
      {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} := by
  filter_upwards [hb.eventually_gt_atTop r, ht.eventually_gt_atTop r] with n hn hn' z hz
  have hlo := (lt_div_iff₀ (hε n)).1 hn
  have hhi := (lt_div_iff₀ (hε n)).1 hn'
  have hzi := abs_le.1 ((abs_im_le_norm z).trans (mem_closedBall_zero_iff.1 hz))
  have hmul := mul_le_mul_of_nonneg_left hzi.1 (hε n).le
  have hmul' := mul_le_mul_of_nonneg_left hzi.2 (hε n).le
  change (c n + ε n • z).im ∈ Ioo (0 : ℝ) 1
  simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  constructor <;> nlinarith

theorem tendsto_planeAffine (c : ℕ → ℂ) (ε : ℕ → ℝ) {z₀ : ℂ}
    (hc : Tendsto c atTop (𝓝 z₀)) (hε : Tendsto ε atTop (𝓝 0)) (z : ℂ) :
    Tendsto (fun n ↦ StableExtraction.planeRescale (c n) (ε n) z) atTop (𝓝 z₀) := by
  simpa only [StableExtraction.planeRescale,zero_smul,add_zero] using hc.add (hε.smul_const z)

/-- One common positive bound exactly controls the normalized affine graph
derivative on each expanding plane window. -/
theorem planeAffine_hofer_windows
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hb : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
    (ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop atTop)
    (hR : Tendsto R atTop atTop) (r : ℝ) :
    ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) r,
      (StableExtraction.planeRescale (c n) (ε n) z).im ∈ Ioo (0 : ℝ) 1 ∧
      dist (c n) (StableExtraction.planeRescale (c n) (ε n) z) ≤ ε n * R n := by
  filter_upwards [eventually_planeAffine_maps_openStrip hε hb ht r,hR.eventually_ge_atTop r]
    with n hn hRn z hz
  refine ⟨hn hz,?_⟩
  calc
    dist (c n) (StableExtraction.planeRescale (c n) (ε n) z) = ε n * ‖z‖ := by
      simp [StableExtraction.planeRescale,dist_eq_norm,abs_of_pos (hε n)]
    _ ≤ ε n * R n :=
      mul_le_mul_of_nonneg_left ((mem_closedBall_zero_iff.1 hz).trans hRn) (hε n).le

/-- The moving normalized point lies on the closed upper half-plane even
if maximization occurred at the original strip edge itself. -/
def boundaryHoferPoint (upper : Bool) (c : ℂ) (ε : ℝ) : ℂ :=
  (((if upper then 1-c.im else c.im) / ε : ℝ) : ℂ) * Complex.I

theorem boundaryHoferPoint_mem (upper : Bool) {c : ℂ} (hc : c ∈ complexStrip)
    {ε : ℝ} (hε : 0 < ε) : boundaryHoferPoint upper c ε ∈ boundaryHalfPlane := by
  have h : 0 ≤ (if upper then 1-c.im else c.im) / ε := by
    apply div_nonneg _ hε.le
    cases upper
    · exact hc.1
    · exact sub_nonneg.2 hc.2
  simpa [boundaryHoferPoint,boundaryHalfPlane] using h

theorem boundaryAffine_boundaryHoferPoint (upper : Bool) (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    boundaryAffine upper c.re ε (boundaryHoferPoint upper c ε) = c := by
  cases upper <;> apply Complex.ext <;>
    simp [boundaryAffine,boundaryHoferPoint,mul_div_cancel₀,hε.ne']

theorem boundaryAffine_hofer_windows
    (upper : Bool) {c : ℕ → ℂ} {ε R : ℕ → ℝ}
    (hc : ∀ n, c n ∈ complexStrip) (hε : ∀ n, 0 < ε n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hR : Tendsto R atTop atTop) {b : ℝ}
    (hgap : Tendsto (fun n ↦ (if upper then 1 - (c n).im else (c n).im) / ε n)
      atTop (𝓝 b)) (r : ℝ) :
    ∀ᶠ n in atTop, ∀ z ∈ boundaryHalfPlane ∩ closedBall 0 r,
      boundaryAffine upper (c n).re (ε n) z ∈ complexStrip ∧
      dist (c n) (boundaryAffine upper (c n).re (ε n) z) ≤ ε n * R n := by
  let d (n : ℕ) := (if upper then 1 - (c n).im else (c n).im) / ε n
  let p (n : ℕ) := boundaryHoferPoint upper (c n) (ε n)
  have hd (n : ℕ) : 0 ≤ d n := by
    apply div_nonneg _ (hε n).le
    cases upper
    · exact (hc n).1
    · exact sub_nonneg.2 (hc n).2
  have hsmall : ∀ᶠ n in atTop, ε n * r ≤ 1 := by
    have ht : Tendsto (fun n ↦ ε n * r) atTop (𝓝 0) := by simpa using hε₀.mul_const r
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h ↦ h.le
  filter_upwards [hgap.eventually (gt_mem_nhds (lt_add_one b)),
    hR.eventually_ge_atTop (b + 1 + r), hsmall] with n hdn hRn hs z hz
  refine ⟨boundaryAffine_mem_strip upper (c n).re (hε n).le hs hz,?_⟩
  have hrew : boundaryAffine upper (c n).re (ε n) (p n) -
      boundaryAffine upper (c n).re (ε n) z =
        (if upper then -(ε n : ℂ) else (ε n : ℂ)) * (p n - z) := by
    cases upper <;> dsimp [boundaryAffine] <;> ring
  have hgp : boundaryAffine upper (c n).re (ε n) (p n) = c n :=
    boundaryAffine_boundaryHoferPoint upper (c n) (hε n)
  calc
    dist (c n) (boundaryAffine upper (c n).re (ε n) z) =
      dist (boundaryAffine upper (c n).re (ε n) (p n))
        (boundaryAffine upper (c n).re (ε n) z) := congrArg (fun q ↦ dist q _) hgp.symm
    _ ≤ ε n * R n := by
      rw [dist_eq_norm,hrew,norm_mul]
      have hnorm : ‖(if upper then -(ε n : ℂ) else (ε n : ℂ))‖ = ε n := by
        cases upper <;> simp [abs_of_pos (hε n)]
      rw [hnorm]
      apply mul_le_mul_of_nonneg_left _ (hε n).le
      have hpn : ‖p n‖ = d n := by
        change ‖((d n : ℝ) : ℂ) * Complex.I‖ = d n
        rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (hd n),norm_I,mul_one]
      calc
        ‖p n - z‖ ≤ ‖p n‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ b + 1 + r := by
          rw [hpn]
          exact add_le_add hdn.le (mem_closedBall_zero_iff.1 hz.2)
        _ ≤ R n := hRn

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.rescaled_graph_window_equation_and_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.rescaled_graph_window_equation_and_derivative

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.boundaryAffine_hofer_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.boundaryAffine_hofer_windows
