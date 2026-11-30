module

public import TauCeti.Analysis.Complex.EvenReflection
public import TauCeti.Analysis.Complex.Pompeiu.Pointwise
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.Analysis.Calculus.FDeriv.Submodule
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Topology.UniformSpace.Equicontinuity

/-!
# Derivative estimates on a straight edge

For the real components of an adapted boundary chart, the Cauchy–Riemann equation gives
a homogeneous Neumann condition. The even extension has a bounded Laplacian whenever
the original components do. A cutoff and the Cauchy–Pompeiu formula give a local common
modulus of continuity for the gradients.
-/

public noncomputable section

open Complex ComplexConjugate ContinuousLinearMap Filter Function InnerProductSpace Laplacian
  MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace JainFirst

private theorem equicontinuousAt_cauchyTransform {ι : Type*} {g : ι → ℂ → ℂ}
    {c : ℂ} {r B : ℝ} (hg : ∀ i, Continuous (g i))
    (hs : ∀ i, support (g i) ⊆ closedBall c r) (hB : ∀ i z, ‖g i z‖ ≤ B) (x : ℂ) :
    EquicontinuousAt (fun i ↦ cauchyTransform (g i)) x := by
  have hbound (y : ℂ) (i : ι) : dist (cauchyTransform (g i) x) (cauchyTransform (g i) y) ≤
      Real.pi⁻¹ * (B * ∫ z in closedBall c r, ‖(z - y)⁻¹ - (z - x)⁻¹‖) := by
    have hgi : MemLp (g i) ∞ volume := memLp_top_of_bound (hg i).aestronglyMeasurable B
      (Eventually.of_forall (hB i))
    have hk : IntegrableOn (fun z ↦ (y - z)⁻¹ - (x - z)⁻¹) (closedBall c r) :=
      ((Complex.locallyIntegrable_sub_inv y).integrableOn_isCompact
        (isCompact_closedBall c r)).sub
        ((Complex.locallyIntegrable_sub_inv x).integrableOn_isCompact (isCompact_closedBall c r))
    have hnorm (z : ℂ) : ‖(z - y)⁻¹ - (z - x)⁻¹‖ = ‖(y - z)⁻¹ - (x - z)⁻¹‖ := by
      rw [← neg_sub y z, ← neg_sub x z, inv_neg, inv_neg, neg_sub_neg, norm_sub_rev]
    rw [dist_comm, dist_eq_norm,
      cauchyTransform_sub_cauchyTransform_eq_setIntegral (p := ∞) (q := 1) (by norm_num)
        hgi (hs i), norm_pi_inv_smul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 Real.pi_pos.le)
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hk.norm.const_mul B).congr ?_) ?_
    · exact Eventually.of_forall fun z ↦ by simp only [hnorm]
    · exact Eventually.of_forall fun z ↦ by
        rw [hnorm, norm_smul, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hB i z) (norm_nonneg _)
  have htend := (tendsto_integral_norm_sub_inv_sub_sub_inv_closedBall
    (tendsto_id (x := 𝓝 x)) c r).const_mul B |>.const_mul Real.pi⁻¹
  simp only [mul_zero] at htend
  rw [Metric.uniformity_basis_dist.equicontinuousAt_iff_right]
  intro ε hε
  filter_upwards [htend.eventually (gt_mem_nhds hε)] with y hy i
  exact (hbound y i).trans_lt hy

private theorem wirtingerDeriv_ofReal_apply {u : ℂ → ℝ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) :
    wirtingerDeriv (fun y ↦ (u y : ℂ)) z 1 =
      (2 : ℂ)⁻¹ * ((fderiv ℝ u z 1 : ℂ) - I * (fderiv ℝ u z I : ℂ)) := by
  have hd : fderiv ℝ (fun y ↦ (u y : ℂ)) z = ofRealCLM.comp (fderiv ℝ u z) :=
    (ofRealCLM.hasFDerivAt.comp z hu.hasFDerivAt).fderiv
  rw [wirtingerDeriv_apply, hd]
  simp

private def recoverRealDerivative : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  2 • (reCLM.smulRight reCLM - imCLM.smulRight imCLM)

private theorem recoverRealDerivative_wirtinger {u : ℂ → ℝ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) :
    recoverRealDerivative (wirtingerDeriv (fun y ↦ (u y : ℂ)) z 1) = fderiv ℝ u z := by
  rw [wirtingerDeriv_ofReal_apply hu]
  ext q
  have hq : q = q.re • (1 : ℂ) + q.im • I := by
    rw [real_smul, real_smul, mul_one, re_add_im]
  conv_rhs => rw [hq, map_add, map_smul, map_smul]
  simp [recoverRealDerivative, mul_re, mul_im, add_comm]
  ring

/-- On an open planar set, a uniform bound on the gradients and Laplacians on compact
subsets of a family of real-valued C² functions gives equicontinuous gradients. -/
theorem equicontinuousOn_fderiv_of_locally_bounded_laplacian
    {ι : Type*} {U : Set ℂ} (hU : IsOpen U) {u : ι → ℂ → ℝ}
    (hu : ∀ i, ContDiffOn ℝ 2 (u i) U)
    (hb : ∀ K, IsCompact K → K ⊆ U → ∃ B, ∀ i, ∀ z ∈ K,
      ‖fderiv ℝ (u i) z‖ ≤ B ∧ ‖Δ (u i) z‖ ≤ B) :
    EquicontinuousOn (fun i ↦ fderiv ℝ (u i)) U := by
  intro x hx
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
  let V := ball x (r / 2)
  have hVU : V ⊆ U := (ball_subset_ball (half_le_self hr.le)).trans hrU
  have hVV : closedBall x (r / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hrU
  obtain ⟨B, hB⟩ := hb _ (isCompact_closedBall x (r / 2)) hVV
  obtain ⟨χ, hχ, hχr, hχ₁, hχc, hχV⟩ := (isCompact_singleton (x := x)).exists_contDiff_cutoff
    (isOpen_ball (x := x) (ε := r / 2)) (singleton_subset_iff.2 (mem_ball_self (half_pos hr)))
  let v (i : ι) (z : ℂ) := wirtingerDeriv (fun y ↦ (u i y : ℂ)) z 1
  let w (i : ι) (z : ℂ) := (χ z : ℂ) • v i z
  let g (i : ι) (z : ℂ) := conjWirtingerDeriv (w i) z 1
  have hv (i : ι) : ContDiffOn ℝ 1 (v i) U :=
    (ofRealCLM.contDiff.comp_contDiffOn (hu i)).wirtingerDeriv_apply_of_isOpen hU (by norm_num) 1
  have hw (i : ι) : ContDiff ℝ 1 (w i) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ V
    · exact (ofRealCLM.contDiff.comp hχ |>.of_le (by simp)).contDiffAt.smul
        ((hv i).contDiffAt (hU.mem_nhds (hVU hz)))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have hz' : z ∉ tsupport χ := fun h ↦ hz (hχV h)
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz'] with y hy
      have hy' : χ y = 0 := hy
      simp [w, hy']
  have ht (i : ι) : tsupport (w i) ⊆ tsupport χ := by
    apply closure_mono
    intro z hz
    exact fun hχz ↦ hz (by simp [w, hχz])
  have hwc (i : ι) : HasCompactSupport (w i) := HasCompactSupport.of_support_subset_isCompact hχc
    (fun _ hz ↦ ht i (subset_closure hz))
  have hgc (i : ι) : Continuous (g i) := by
    exact continuousOn_univ.1 ((hw i).contDiffOn.conjWirtingerDeriv_apply_of_isOpen
      isOpen_univ (m := 0) (by norm_num) 1).continuousOn
  have hgzero (i : ι) (z : ℂ) (hz : z ∉ tsupport (w i)) : g i z = 0 := by
    change conjWirtingerDeriv (w i) z 1 = 0
    rw [(notMem_tsupport_iff_eventuallyEq.1 hz).conjWirtingerDeriv_eq]
    simp
  have hgs (i : ι) : support (g i) ⊆ closedBall x (r / 2) := by
    intro z hz
    have hz' : z ∈ tsupport (w i) := by
      by_contra h
      exact hz (hgzero i z h)
    exact ball_subset_closedBall (hχV (ht i hz'))
  obtain ⟨C, hC⟩ := (hχ.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
    (hχc.fderiv ℝ).norm
  have hgB (i : ι) (z : ℂ) : ‖g i z‖ ≤ (|C| + 1) * (|B| + 1) := by
    by_cases hz : z ∈ V
    · have hzU := hU.mem_nhds (hVU hz)
      have hu' : ContDiffAt ℝ 2 (fun y ↦ (u i y : ℂ)) z :=
        (ofRealCLM.contDiff.comp_contDiffOn (hu i)).contDiffAt hzU
      have hχd : DifferentiableAt ℝ (fun y ↦ (χ y : ℂ)) z :=
        ofRealCLM.differentiableAt.comp z (hχ.differentiable (by simp) z)
      change ‖conjWirtingerDeriv (fun y ↦ (χ y : ℂ) • v i y) z 1‖ ≤ _
      rw [conjWirtingerDeriv_smul_apply hχd
          ((hv i).contDiffAt hzU).differentiableAt_one 1,
        show conjWirtingerDeriv (v i) z 1 = (4 : ℂ)⁻¹ • Δ (fun y ↦ (u i y : ℂ)) z by
          rw [show v i = _ from rfl, conjWirtingerDeriv_wirtingerDeriv_self hu',
            laplacian_eq_iteratedFDeriv_complexPlane]
          simp only [smul_eq_mul, mul_one]]
      have hbound := hB i z (ball_subset_closedBall hz)
      have hcD : ‖fderiv ℝ χ z‖ ≤ |C| := (hC (mem_range_self _)).trans (le_abs_self _)
      have hd₁ : ‖fderiv ℝ (fun y ↦ (χ y : ℂ)) z‖ ≤ |C| :=
        (norm_fderiv_ofReal_comp_le χ z).trans hcD
      have hd₂ : ‖fderiv ℝ (fun y ↦ (u i y : ℂ)) z‖ ≤ |B| :=
        (norm_fderiv_ofReal_comp_le (u i) z).trans (hbound.1.trans (le_abs_self B))
      have hΔ : ‖Δ (fun y ↦ (u i y : ℂ)) z‖ ≤ |B| := by
        rw [show (fun y ↦ (u i y : ℂ)) = ofRealCLM ∘ u i from rfl,
          ((hu i).contDiffAt hzU).laplacian_CLM_comp_left]
        simpa using hbound.2.trans (le_abs_self B)
      have hn₁ : ‖conjWirtingerDeriv (fun y ↦ (χ y : ℂ)) z 1‖ ≤ |C| :=
        (by simpa using norm_conjWirtingerDeriv_apply_le (fun y ↦ (χ y : ℂ)) z (1 : ℂ) :
          ‖conjWirtingerDeriv (fun y ↦ (χ y : ℂ)) z 1‖ ≤
            ‖fderiv ℝ (fun y ↦ (χ y : ℂ)) z‖).trans hd₁
      have hn₂ : ‖v i z‖ ≤ |B| :=
        (by simpa [v] using norm_wirtingerDeriv_apply_le (fun y ↦ (u i y : ℂ)) z (1 : ℂ) :
          ‖v i z‖ ≤ ‖fderiv ℝ (fun y ↦ (u i y : ℂ)) z‖).trans hd₂
      have hn₃ : ‖(χ z : ℂ)‖ ≤ 1 := by
        have hzχ := hχr (mem_range_self z)
        simpa [abs_of_nonneg hzχ.1] using hzχ.2
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul, norm_inv, Complex.norm_ofNat]
      have h₁ := mul_le_mul hn₁ hn₂ (norm_nonneg _) (abs_nonneg C)
      have h₂ := mul_le_mul hn₃ (mul_le_mul_of_nonneg_left hΔ (by norm_num : 0 ≤ (4 : ℝ)⁻¹))
        (by positivity) zero_le_one
      exact (add_le_add h₂ h₁).trans (by nlinarith [abs_nonneg C, abs_nonneg B])
    · have hz' : z ∉ tsupport (w i) := fun hz' ↦ hz (hχV (ht i hz'))
      rw [hgzero i z hz', norm_zero]
      positivity
  have hw_eq (i : ι) (z : ℂ) : cauchyTransform (g i) z = w i z :=
    (hwc i).cauchyTransform_conjWirtingerDeriv (hw i) z
  have hwId : (fun i ↦ cauchyTransform (g i)) = w := funext fun i ↦ funext (hw_eq i)
  have he : EquicontinuousAt w x := hwId ▸ equicontinuousAt_cauchyTransform hgc hgs hgB x
  have hχN : ∀ᶠ z in 𝓝 x, χ z = 1 := mem_of_superset
    (isOpen_interior.mem_nhds (hχ₁ (mem_singleton x))) interior_subset
  have hlocal : ∀ᶠ z in 𝓝 x, ∀ i, recoverRealDerivative (w i z) = fderiv ℝ (u i) z := by
    filter_upwards [hχN, hU.mem_nhds hx] with z hz hzU i
    simpa only [w, hz, ofReal_one, one_smul] using
      recoverRealDerivative_wirtinger
        (((hu i).contDiffAt (hU.mem_nhds hzU)).differentiableAt (by norm_num))
  rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right]
  intro ε hε
  have hL : 0 < ‖recoverRealDerivative‖ + 1 := by positivity
  filter_upwards [nhdsWithin_le_nhds hlocal, nhdsWithin_le_nhds
    (Metric.uniformity_basis_dist.equicontinuousAt_iff_right.1 he _ (div_pos hε hL))]
    with y hy hnear i
  rw [← hlocal.self_of_nhds i, ← hy i, dist_eq_norm, ← map_sub]
  refine (recoverRealDerivative.le_opNorm _).trans_lt ?_
  have h := (lt_div_iff₀ hL).1 (hnear i)
  rw [dist_eq_norm] at h
  nlinarith [norm_nonneg (w i x - w i y)]

/-- The same estimate holds up to a straight edge for real functions with homogeneous
Neumann data. Only the interior Laplacian enters the hypothesis. -/
theorem equicontinuousOn_fderivWithin_of_locally_bounded_laplacian_neumann
    {ι : Type*} {U : Set ℂ} (hU : IsOpen U) (hUc : ∀ z ∈ U, conj z ∈ U)
    {u : ι → ℂ → ℝ}
    (hu : ∀ i, ContDiffOn ℝ 2 (u i) ({z : ℂ | 0 ≤ z.im} ∩ U))
    (hN : ∀ i, ∀ z ∈ U, z.im = 0 →
      fderivWithin ℝ (u i) ({z : ℂ | 0 ≤ z.im} ∩ U) z I = 0)
    (hb : ∀ K, IsCompact K → K ⊆ {z : ℂ | 0 ≤ z.im} ∩ U →
      ∃ B, ∀ i, ∀ z ∈ K, ‖fderivWithin ℝ (u i) ({z : ℂ | 0 ≤ z.im} ∩ U) z‖ ≤ B ∧
        (0 < z.im → ‖Δ (u i) z‖ ≤ B)) :
    EquicontinuousOn (fun i ↦ fderivWithin ℝ (u i) ({z : ℂ | 0 ≤ z.im} ∩ U))
      ({z : ℂ | 0 ≤ z.im} ∩ U) := by
  let S : Set ℂ := {z : ℂ | 0 ≤ z.im} ∩ U
  let w (i : ι) := evenReflection (u i)
  have hw (i : ι) : ContDiffOn ℝ 2 (w i) U := contDiffOn_evenReflection hU hUc (hu i) (hN i)
  have huniq : UniqueDiffOn ℝ S := (uniqueDiffOn_setOfPred_le_im 0).inter hU
  have hD (i : ι) (z : ℂ) (hz : z ∈ S) :
      fderiv ℝ (w i) z = fderivWithin ℝ (u i) S z := by
    have hd := ((hw i).contDiffAt (hU.mem_nhds hz.2)).differentiableAt (by norm_num)
    exact (hd.hasFDerivAt.hasFDerivWithinAt.congr
      (fun y (hy : y ∈ S) ↦ (evenReflection_of_nonneg hy.1).symm)
      (evenReflection_of_nonneg hz.1).symm).fderivWithin (huniq z hz) |>.symm
  have he := equicontinuousOn_fderiv_of_locally_bounded_laplacian hU hw (fun K hK hKU ↦ by
    obtain ⟨V, hV, hKV, hVcU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
    let T := (closure V ∪ conj '' closure V) ∩ {z : ℂ | 0 ≤ z.im}
    have hT : IsCompact T := (hVc.union (hVc.image Complex.continuous_conj)).inter_right
      (isClosed_le continuous_const Complex.continuous_im)
    have hTS : T ⊆ S := fun z hz ↦ ⟨hz.2, by
      rcases hz.1 with hzV | ⟨y, hy, rfl⟩
      · exact hVcU hzV
      · exact hUc y (hVcU hy)⟩
    obtain ⟨B, hB⟩ := hb T hT hTS
    have hpos (i : ι) (z : ℂ) (hz : z ∈ V) (hzi : 0 < z.im) : ‖Δ (w i) z‖ ≤ B := by
      rw [show w i = evenReflection (u i) from rfl, laplacian_evenReflection_of_pos hzi]
      exact (hB i z ⟨Or.inl (subset_closure hz), hzi.le⟩).2 hzi
    refine ⟨B, fun i z hz ↦ ⟨?_, ?_⟩⟩
    · by_cases hz₀ : 0 ≤ z.im
      · rw [hD i z ⟨hz₀, hKU hz⟩]
        exact (hB i z ⟨Or.inl (subset_closure (hKV hz)), hz₀⟩).1
      · have hz' : conj z ∈ T :=
          ⟨Or.inr ⟨z, subset_closure (hKV hz), rfl⟩, by simpa using (le_of_not_ge hz₀)⟩
        have hsym : w i ∘ (conjCLE : ℂ →L[ℝ] ℂ) = w i :=
          funext fun _ ↦ evenReflection_conj
        have hd := ((hw i).contDiffAt (hU.mem_nhds (hTS hz').2)).differentiableAt
          (by norm_num : (2 : ℕ∞ω) ≠ 0)
        have hcomp := hd.hasFDerivAt.comp z (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
        have hDcomp : fderiv ℝ (w i ∘ (conjCLE : ℂ →L[ℝ] ℂ)) z =
            (fderiv ℝ (w i) (conj z)).comp (conjCLE : ℂ →L[ℝ] ℂ) := hcomp.fderiv
        rw [← hsym, hDcomp, hD i (conj z) (hTS hz')]
        have hcn : ‖(conjCLE : ℂ →L[ℝ] ℂ)‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun y ↦ by
          change ‖conj y‖ ≤ 1 * ‖y‖
          simp
        refine (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left hcn (norm_nonneg _)).trans ?_)
        simpa using (hB i _ hz').1
    · rcases lt_trichotomy 0 z.im with h | h | h
      · exact hpos i z (hKV hz) h
      · have hzV := hKV hz
        have hcl : z ∈ closure (V ∩ {y : ℂ | 0 < y.im}) := hV.inter_closure ⟨hzV, by
          rw [Complex.closure_setOfPred_lt_im]
          exact h.le⟩
        have : NeBot (𝓝[V ∩ {y : ℂ | 0 < y.im}] z) :=
          mem_closure_iff_nhdsWithin_neBot.mp hcl
        have hh : ∀ᶠ y in 𝓝[V ∩ {y : ℂ | 0 < y.im}] z, ‖Δ (w i) y‖ ≤ B :=
          mem_of_superset self_mem_nhdsWithin fun y hy ↦ hpos i y hy.1 hy.2
        exact le_of_tendsto
          ((((hw i).continuousOn_laplacian hU z (hKU hz)).mono
            (inter_subset_left.trans (subset_closure.trans hVcU))).norm.tendsto)
          hh
      · have hz' : conj z ∈ T :=
          ⟨Or.inr ⟨z, subset_closure (hKV hz), rfl⟩, by simpa using h.le⟩
        rw [show w i = evenReflection (u i) from rfl, laplacian_evenReflection_of_neg h]
        exact (hB i _ hz').2 (by simpa using h))
  refine fun z (hz : z ∈ S) ↦ ?_
  rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.uniformity_basis_dist.equicontinuousAt_iff_right.1
      ((he z hz.2).equicontinuousAt (hU.mem_nhds hz.2)) ε hε)] with y hy hyε i
  simpa only [hD i z hz, hD i y hy] using hyε i

/-- In two real source dimensions, differentiating the Cauchy–Riemann equation eliminates
all second derivatives of the map from its Laplacian. The coefficient is the field read
along the map, and its derivative is therefore a derivative in the source variable. -/
theorem laplacian_eq_of_fderiv_I_eq
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : ℂ → V} {A : ℂ → V →L[ℝ] V} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) (hA : DifferentiableAt ℝ A z)
    (hsq : ∀ v, A z (A z v) = -v)
    (hCR : (fun y ↦ fderiv ℝ u y I) =ᶠ[𝓝 z] fun y ↦ A y (fderiv ℝ u y 1)) :
    Δ u z = fderiv ℝ A z I (fderiv ℝ u z 1) +
      A z (fderiv ℝ A z 1 (fderiv ℝ u z 1)) := by
  have hD (e : ℂ) :
      HasFDerivAt (fun y ↦ fderiv ℝ u y e) ((fderiv ℝ (fderiv ℝ u) z).flip e) z :=
    hu.hasFDerivAt_fderiv_apply le_rfl e
  have h₂ (e : ℂ) :
      fderiv ℝ (fderiv ℝ u) z e I =
        A z (fderiv ℝ (fderiv ℝ u) z e 1) + fderiv ℝ A z e (fderiv ℝ u z 1) := by
    have h := congrArg (fun L : ℂ →L[ℝ] V ↦ L e)
      ((hD I).fderiv.symm.trans
        (hCR.fderiv_eq.trans (hA.hasFDerivAt.clm_apply (hD 1)).fderiv))
    simpa only [ContinuousLinearMap.flip_apply, add_apply,
      ContinuousLinearMap.comp_apply] using h
  rw [laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt_one),
    (hD 1).fderiv, (hD I).fderiv]
  simp only [ContinuousLinearMap.flip_apply]
  rw [h₂ I, hu.isSymmSndFDerivAt (by simp) I 1, h₂ 1, map_add, hsq]
  abel

private theorem equicontinuousOn_of_coordinate_projections {ι : Type*} {m : ℕ} {S : Set ℂ}
    {D : ι → ℂ → ℂ →L[ℝ] (Fin m → ℝ)}
    (h : ∀ j : Fin m, EquicontinuousOn (fun i z ↦ (proj j).comp (D i z)) S) :
    EquicontinuousOn D S := by
  intro x hx
  rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right]
  intro ε hε
  have hnear : ∀ᶠ y in 𝓝[S] x, ∀ j : Fin m, ∀ i,
      dist ((proj j).comp (D i x)) ((proj j).comp (D i y)) < ε / 2 :=
    eventually_all.2 fun j ↦
      Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right.1 (h j x hx) _ (half_pos hε)
  filter_upwards [hnear] with y hy i
  rw [dist_eq_norm]
  refine (opNorm_le_bound _ (half_pos hε).le fun q ↦ ?_).trans_lt (half_lt_self hε)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have hj := (hy j i).le
  rw [dist_eq_norm] at hj
  exact (((proj j).comp (D i x) - (proj j).comp (D i y)).le_opNorm q).trans
    (mul_le_mul_of_nonneg_right hj (norm_nonneg _))

/-- The interior gradient estimate holds in any finite-dimensional real target. This permits
the Laplacian identity for the Cauchy–Riemann equation to be used for sequences of coefficients
with bounded first derivatives. -/
theorem equicontinuousOn_fderiv_of_locally_bounded_laplacian_finiteDimensional
    {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {U : Set ℂ} (hU : IsOpen U) {u : ι → ℂ → V} (hu : ∀ i, ContDiffOn ℝ 2 (u i) U)
    (hb : ∀ K, IsCompact K → K ⊆ U → ∃ B, ∀ i, ∀ z ∈ K,
      ‖fderiv ℝ (u i) z‖ ≤ B ∧ ‖Δ (u i) z‖ ≤ B) :
    EquicontinuousOn (fun i ↦ fderiv ℝ (u i)) U := by
  let m := Module.finrank ℝ V
  let e : V ≃L[ℝ] (Fin m → ℝ) := ContinuousLinearEquiv.ofFinrankEq
    (by simp [m, Module.finrank_fintype_fun_eq_card])
  let P (j : Fin m) : V →L[ℝ] ℝ := (proj j).comp e.toContinuousLinearMap
  let D (i : ι) (z : ℂ) := e.toContinuousLinearMap.comp (fderiv ℝ (u i) z)
  have hD (j : Fin m) (i : ι) (z : ℂ) (hz : z ∈ U) :
      fderiv ℝ (P j ∘ u i) z = (proj j).comp (D i z) :=
    ((P j).hasFDerivAt.comp z
      (((hu i).contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hp (j : Fin m) : EquicontinuousOn (fun i z ↦ (proj j).comp (D i z)) U := by
    have h := equicontinuousOn_fderiv_of_locally_bounded_laplacian hU
      (u := fun i ↦ P j ∘ u i) (fun i ↦ (P j).contDiff.comp_contDiffOn (hu i))
      (fun K hK hKU ↦ by
        obtain ⟨B, hB⟩ := hb K hK hKU
        refine ⟨‖P j‖ * B, fun i z hz ↦ ⟨?_, ?_⟩⟩
        · rw [hD j i z (hKU hz)]
          change ‖(P j).comp (fderiv ℝ (u i) z)‖ ≤ _
          exact (opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (hB i z hz).1 (norm_nonneg _))
        · rw [((hu i).contDiffAt (hU.mem_nhds (hKU hz))).laplacian_CLM_comp_left,
            Function.comp_apply]
          exact ((P j).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hB i z hz).2 (norm_nonneg _)))
    intro z hz
    have h' := h z hz
    rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right] at h' ⊢
    intro ε hε
    filter_upwards [h' ε hε, self_mem_nhdsWithin] with y hy hyU i
    simpa only [hD j i z hz, hD j i y hyU] using hy i
  have he := equicontinuousOn_of_coordinate_projections hp
  let C : (ℂ →L[ℝ] V) ≃L[ℝ] (ℂ →L[ℝ] (Fin m → ℝ)) :=
    (ContinuousLinearEquiv.refl ℝ ℂ).arrowCongr e
  have hC : D = (C ∘ ·) ∘ fun i ↦ fderiv ℝ (u i) := by
    funext i z
    ext v
    simp [D, C]
  rw [hC] at he
  exact (C.isUniformEmbedding.isUniformInducing.equicontinuousOn_iff
    (F := fun i ↦ fderiv ℝ (u i)) (S := U)).2 he

local notation "V[" m "]" => (Fin m → ℝ) × (Fin m → ℝ)

/-- At a straight Lagrangian edge, solutions in adapted coordinates with locally bounded first
derivatives have equicontinuous within derivatives. The coefficients are read along the
solutions and have locally bounded values and first derivatives. The boundary normalization
is multiplication by the standard
imaginary unit. The Neumann estimate controls the real projection, and the Cauchy–Riemann
equation recovers the imaginary projection at the edge. -/
theorem equicontinuousWithinAt_fderivWithin_of_adapted_cauchyRiemann
    {ι : Type*} {m : ℕ} {U : Set ℂ} (hU : IsOpen U) (hUc : ∀ z ∈ U, conj z ∈ U)
    {u : ι → ℂ → V[m]} {A : ι → ℂ → V[m] →L[ℝ] V[m]}
    (hu : ∀ i, ContDiffOn ℝ 2 (u i) ({z : ℂ | 0 ≤ z.im} ∩ U))
    (hA : ∀ i, ContDiffOn ℝ 1 (A i) ({z : ℂ | 0 ≤ z.im} ∩ U))
    (hCR : ∀ i, ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ U,
      fderivWithin ℝ (u i) ({z : ℂ | 0 ≤ z.im} ∩ U) z I =
        A i z (fderivWithin ℝ (u i) ({z : ℂ | 0 ≤ z.im} ∩ U) z 1))
    (hsq : ∀ i, ∀ z ∈ {z : ℂ | 0 < z.im} ∩ U, ∀ v, A i z (A i z v) = -v)
    (hL : ∀ i, ∀ z ∈ U, z.im = 0 → (u i z).2 = 0)
    (hstd : ∀ i, ∀ z ∈ U, z.im = 0 → ∀ v, A i z v = (-v.2, v.1))
    (hbd : ∀ K, IsCompact K → K ⊆ {z : ℂ | 0 ≤ z.im} ∩ U →
      ∃ B, ∀ i, ∀ z ∈ K,
        ‖fderivWithin ℝ (u i) ({z : ℂ | 0 ≤ z.im} ∩ U) z‖ ≤ B ∧ ‖A i z‖ ≤ B ∧
        ‖fderivWithin ℝ (A i) ({z : ℂ | 0 ≤ z.im} ∩ U) z‖ ≤ B)
    {x : ℂ} (hx : x ∈ U) (hx₀ : x.im = 0) :
    EquicontinuousWithinAt
      (fun i ↦ fderivWithin ℝ (u i) ({z : ℂ | 0 ≤ z.im} ∩ U)) ({z : ℂ | 0 ≤ z.im} ∩ U) x := by
  let S : Set ℂ := {z : ℂ | 0 ≤ z.im} ∩ U
  let O : Set ℂ := {z : ℂ | 0 < z.im} ∩ U
  let D (i : ι) := fderivWithin ℝ (u i) S
  let P : V[m] →L[ℝ] (Fin m → ℝ) := fst ℝ _ _
  let Q : V[m] →L[ℝ] (Fin m → ℝ) := snd ℝ _ _
  let Pj (j : Fin m) : V[m] →L[ℝ] ℝ := (proj j).comp P
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_setOfPred_le_im 0).inter hU
  have hOS : O ⊆ S := by
    intro z hz
    have h : 0 < z.im := hz.1
    exact ⟨h.le, hz.2⟩
  have hO : IsOpen O := (isOpen_lt continuous_const Complex.continuous_im).inter hU
  have hD (i : ι) (z : ℂ) (hz : z ∈ S) : HasFDerivWithinAt (u i) (D i z) S z :=
    ((hu i).differentiableOn (by norm_num) z hz).hasFDerivWithinAt
  have hDj (i : ι) (j : Fin m) (z : ℂ) (hz : z ∈ S) :
      fderivWithin ℝ (Pj j ∘ u i) S z = (Pj j).comp (D i z) :=
    ((Pj j).hasFDerivAt.comp_hasFDerivWithinAt z (hD i z hz)).fderivWithin (hS z hz)
  have hD' (i : ι) (z : ℂ) (hz : z ∈ O) : D i z = fderiv ℝ (u i) z :=
    fderivWithin_of_mem_nhds (mem_of_superset (hO.mem_nhds hz) hOS)
  have hN (i : ι) (j : Fin m) (z : ℂ) (hz : z ∈ U) (hz₀ : z.im = 0) :
      fderivWithin ℝ (Pj j ∘ u i) S z I = 0 := by
    have hzS : z ∈ S := ⟨hz₀.ge, hz⟩
    have hline := eventually_add_smul_one_mem_setOfPred_le_im_inter hU hzS
    have hvel : D i z 1 ∈ Q.ker :=
      (hD i z hzS).apply_mem_of_eventually_add_smul_sub_mem Q.isClosed_ker hline
        (hline.mono fun t ht ↦ Q.ker.sub_mem (hL i _ ht.2 (by simp [hz₀])) (hL i z hz hz₀))
    have hcr : D i z I = A i z (D i z 1) := hCR i z hzS
    rw [hDj i j z hzS, ContinuousLinearMap.comp_apply, hcr, hstd i z hz hz₀]
    change (-(D i z 1).2) j = 0
    have hv : (D i z 1).2 = 0 := hvel
    rw [hv, neg_zero]
    rfl
  have hp (j : Fin m) : EquicontinuousOn (fun i z ↦ (Pj j).comp (D i z)) S := by
    have hh := equicontinuousOn_fderivWithin_of_locally_bounded_laplacian_neumann hU hUc
      (u := fun i ↦ Pj j ∘ u i) (fun i ↦ (Pj j).contDiff.comp_contDiffOn (hu i))
      (fun i z hz hz₀ ↦ hN i j z hz hz₀) (fun K hK hKS ↦ by
        obtain ⟨B, hB⟩ := hbd K hK hKS
        let C := |B| + 1
        have hC : 0 ≤ C := by dsimp [C]; positivity
        have hCB : B ≤ C := by dsimp [C]; linarith [le_abs_self B]
        refine ⟨‖Pj j‖ * (C + C ^ 2 + C ^ 3), fun i z hz ↦ ⟨?_, fun hz₀ ↦ ?_⟩⟩
        · rw [hDj i j z (hKS hz)]
          refine (opNorm_comp_le _ _).trans ?_
          gcongr
          exact ((hB i z hz).1.trans hCB).trans (by
            linarith [sq_nonneg C, pow_nonneg hC 3])
        · have hzO : z ∈ O := ⟨hz₀, (hKS hz).2⟩
          have hn := hO.mem_nhds hzO
          have hu' := ((hu i).mono hOS).contDiffAt hn
          have hcr : (fun y ↦ fderiv ℝ (u i) y I) =ᶠ[𝓝 z]
              fun y ↦ A i y (fderiv ℝ (u i) y 1) := by
            filter_upwards [hn] with y hy
            simpa only [← hD' i y hy] using hCR i y (hOS hy)
          rw [hu'.laplacian_CLM_comp_left, Function.comp_apply,
            laplacian_eq_of_fderiv_I_eq hu'
              (((hA i).mono hOS).contDiffAt hn).differentiableAt_one (hsq i z hzO) hcr,
            ← hD' i z hzO]
          have hAn : ‖fderiv ℝ (A i) z‖ ≤ B := by
            rw [← fderivWithin_of_mem_nhds (mem_of_superset hn hOS)]
            exact (hB i z hz).2.2
          have hv (e : ℂ) (he : ‖e‖ = 1) :
              ‖fderiv ℝ (A i) z e (D i z 1)‖ ≤ C ^ 2 := by
            calc
              _ ≤ ‖fderiv ℝ (A i) z‖ * ‖e‖ * ‖D i z 1‖ :=
                (fderiv ℝ (A i) z).le_opNorm₂ _ _
              _ ≤ C * 1 * C := by
                gcongr
                · exact hAn.trans hCB
                · exact he.le
                · exact (by simpa using (D i z).le_opNorm 1 :
                    ‖D i z 1‖ ≤ ‖D i z‖).trans ((hB i z hz).1.trans hCB)
              _ = _ := by ring
          refine ((Pj j).le_opNorm _).trans ?_
          gcongr
          have hsecond : ‖A i z (fderiv ℝ (A i) z 1 (D i z 1))‖ ≤ C * C ^ 2 :=
            ((A i z).le_opNorm _).trans (mul_le_mul ((hB i z hz).2.1.trans hCB)
              (hv 1 norm_one) (norm_nonneg _) hC)
          exact ((norm_add_le _ _).trans (add_le_add (hv I norm_I) hsecond)).trans
            (by nlinarith))
    intro z hz
    have hh' := hh z hz
    rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right] at hh' ⊢
    intro ε hε
    filter_upwards [hh' ε hε, self_mem_nhdsWithin] with y hy hyS i
    have h := hy i
    change dist (fderivWithin ℝ (Pj j ∘ u i) S z) (fderivWithin ℝ (Pj j ∘ u i) S y) < ε at h
    rwa [hDj i j z hz, hDj i j y hyS] at h
  have hproj : EquicontinuousOn (fun i z ↦ P.comp (D i z)) S :=
    equicontinuousOn_of_coordinate_projections (fun j ↦ by
      simpa only [← ContinuousLinearMap.comp_assoc] using hp j)
  have hxS : x ∈ S := ⟨hx₀.ge, hx⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
  let K := {z : ℂ | 0 ≤ z.im} ∩ closedBall x (r / 2)
  have hK : IsCompact K := (isCompact_closedBall x (r / 2)).of_isClosed_subset
    ((isClosed_le continuous_const Complex.continuous_im).inter isClosed_closedBall)
    inter_subset_right
  have hKS : K ⊆ S := fun y hy ↦ ⟨hy.1, hrU (closedBall_subset_ball (by linarith) hy.2)⟩
  obtain ⟨B, hB⟩ := hbd K hK hKS
  let C := |B| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hCB : B ≤ C := by dsimp [C]; linarith [le_abs_self B]
  have hcoef : EquicontinuousWithinAt A S x := by
    rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right]
    intro ε hε
    have hnear : ∀ᶠ y in 𝓝[S] x, dist y x < min (r / 2) (ε / C) :=
      nhdsWithin_le_nhds (ball_mem_nhds x (lt_min (half_pos hr) (div_pos hε hC)))
    have hcv : Convex ℝ K := (convex_halfSpace_im_ge 0).inter (convex_closedBall _ _)
    filter_upwards [hnear, self_mem_nhdsWithin] with y hy hyS i
    have h := hcv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := A i) (f' := fderivWithin ℝ (A i) S) (C := C)
      (fun z hz ↦ (((hA i).differentiableOn_one z (hKS hz)).hasFDerivWithinAt).mono hKS)
      (fun z hz ↦ (hB i z hz).2.2.trans hCB)
      (show x ∈ K from ⟨hx₀.ge, mem_closedBall_self (half_pos hr).le⟩)
      (show y ∈ K from ⟨hyS.1, mem_closedBall.2 (hy.le.trans (min_le_left _ _))⟩)
    rw [dist_comm, dist_eq_norm]
    refine h.trans_lt ?_
    rw [← dist_eq_norm, mul_comm C]
    exact (lt_div_iff₀ hC).1 (hy.trans_le (min_le_right _ _))
  rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (closedBall_mem_nhds x (half_pos hr)),
    Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right.1
      (hproj x hxS) _ (by positivity : 0 < ε / 8),
    Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right.1
      hcoef _ (by positivity : 0 < (ε / 8) / C)]
    with y hy hyK hyp hya i
  let T := D i x - D i y
  let d := ‖P.comp (D i x) - P.comp (D i y)‖
  let k := (A i x - A i y) (D i y 1)
  have hk : ‖k‖ < ε / 8 := by
    refine ((A i x - A i y).le_opNorm _).trans_lt ?_
    have hc := (lt_div_iff₀ hC).1 (hya i)
    rw [dist_eq_norm] at hc
    exact (mul_le_mul_of_nonneg_left
      ((by simpa using (D i y).le_opNorm 1 : ‖D i y 1‖ ≤ ‖D i y‖).trans
        ((hB i y ⟨hy.1, hyK⟩).1.trans hCB)) (norm_nonneg _)).trans_lt hc
  have hd : d < ε / 8 := by simpa only [d, dist_eq_norm] using hyp i
  have hpair : T I = (-(T 1).2, (T 1).1) + k := by
    change D i x I - D i y I = _
    rw [hCR i x hxS, hCR i y hy, ← hstd i x hx hx₀]
    simp only [T, k, sub_apply, map_sub]
    abel
  have hf (e : ℂ) (he : ‖e‖ = 1) : ‖(T e).1‖ ≤ d := by
    have h := (P.comp (D i x) - P.comp (D i y)).le_opNorm e
    simpa [T, P, d, he] using h
  have hsecond : ‖(T 1).2‖ ≤ d + ‖k‖ := by
    have h := congrArg Prod.fst hpair
    change (T I).1 = -(T 1).2 + k.1 at h
    rw [show (T 1).2 = k.1 - (T I).1 by rw [h]; abel]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_fst_le _) (hf I norm_I)).trans_eq
      (add_comm _ _))
  have hb₁ : ‖T 1‖ ≤ d + ‖k‖ := by
    rw [Prod.norm_def]
    exact max_le ((hf 1 norm_one).trans (le_add_of_nonneg_right (norm_nonneg _))) hsecond
  have hb₂ : ‖T I‖ ≤ d + 2 * ‖k‖ := by
    rw [hpair]
    refine (norm_add_le _ _).trans ?_
    rw [show ‖(-(T 1).2, (T 1).1)‖ = ‖T 1‖ by simp [Prod.norm_def, max_comm]]
    linarith
  rw [dist_eq_norm]
  change ‖T‖ < ε
  refine (opNorm_le_bound _ (show 0 ≤ ‖T 1‖ + ‖T I‖ by positivity)
    (norm_apply_le_norm_one_add_norm_I T)).trans_lt ?_
  linarith

end JainFirst
