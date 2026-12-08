module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.AutonomousGaugeClosed
import all JainFirst.Floer.UnaryStripPerturbations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A real transverse arc reads the order of native sides from the
actual original equation coefficients. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer UnaryStrip JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000

private theorem clm_eval_complex (A : ℂ →L[ℝ] ℝ) (z : ℂ) :
    A z = z.re * A 1 + z.im * A Complex.I := by
  have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    simpa only [Complex.real_smul,mul_one] using Complex.re_add_im z
  calc
    A z = A (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg A hz.symm
    _ = _ := by simp only [map_add,map_smul,smul_eq_mul]

/-- The lower and upper endpoints of a transverse interval occur in
the original order. Only zeroth equation jets at fixed physical x are used. -/
theorem unary_pulledTime_lt_endpoints
    (dseq : ℕ → PolygonDomain 1) (d : PolygonDomain 1)
    (r : ℕ → SphereAutomorphism) (s : ℝ)
    {K : Set ℂ}
    (hK : MapsTo (fun t : ℝ ↦ unaryFullStripChart d (s,t)) (Icc 0 1) K)
    (hMap : ∀ᶠ m in atTop,∀ q ∈ K,
      r m (q : OnePoint ℂ) ∈ (fun w : ℂ ↦ (w : OnePoint ℂ)) '' (dseq m).surface)
    (h₁ : TendstoUniformlyOn
      (fun m q ↦ fderiv ℝ (unaryTime (dseq m) ∘ affineRead (r m)) q 1)
      (fun q ↦ fderiv ℝ (unaryTime d) q 1) atTop K)
    (hI : TendstoUniformlyOn
      (fun m q ↦ fderiv ℝ (unaryTime (dseq m) ∘ affineRead (r m)) q Complex.I)
      (fun q ↦ fderiv ℝ (unaryTime d) q Complex.I) atTop K) :
    ∀ᶠ m in atTop,
      unaryTime (dseq m) (affineRead (r m) (unaryFullStripChart d (s,0))) <
      unaryTime (dseq m) (affineRead (r m) (unaryFullStripChart d (s,1))) := by
  let arc (t : ℝ) := unaryFullStripChart d (s,t)
  let ξ (t : ℝ) := fderivWithin ℝ (unaryFullStripChart d) closedStrip (s,t) (0,1)
  have hm : MapsTo (fun t : ℝ ↦ (s,t)) (Icc 0 1) closedStrip := fun _ ht ↦ ht
  have hc : Continuous (fun t : ℝ ↦ (s,t)) := continuous_const.prodMk continuous_id
  have hξ : ContinuousOn ξ (Icc 0 1) :=
    (((unaryFullStripChart_contDiffOn d).continuousOn_fderivWithin
      uniqueDiffOn_closedStrip (by simp)).comp hc.continuousOn hm).clm_apply
      continuousOn_const
  obtain ⟨b,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hξ
  let B := max b 0
  have hB : ∀ t ∈ Icc (0 : ℝ) 1, ‖ξ t‖ ≤ B := fun t ht ↦ (hb t ht).trans (le_max_left _ _)
  have hB₀ : 0 ≤ B := le_max_right _ _
  let ε : ℝ := 1 / (4 * (B + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεB : B * ε + B * ε < 1 := by
    dsimp [ε]
    have hpos : 0 < 4 * (B + 1) := by positivity
    have hEq : B * (1 / (4 * (B + 1))) + B * (1 / (4 * (B + 1))) =
        (B + B) / (4 * (B + 1)) := by ring
    rw [hEq,div_lt_iff₀ hpos]
    linarith
  filter_upwards [hMap,Metric.tendstoUniformlyOn_iff.mp h₁ ε hε,
    Metric.tendstoUniformlyOn_iff.mp hI ε hε] with m hm' h₁' hI'
  let u := unaryTime (dseq m) ∘ affineRead (r m)
  have hu (t : ℝ) (ht : t ∈ Icc 0 1) : DifferentiableAt ℝ u (arc t) :=
    (native_pulledTime_regular (hm' _ (hK ht))).2.1.differentiableAt (by simp)
  have hUCont : ContinuousOn u K := fun q hq ↦
    (native_pulledTime_regular (hm' q hq)).2.1.continuousAt.continuousWithinAt
  have hArcCont : ContinuousOn arc (Icc 0 1) :=
    (unaryFullStripChart_contDiffOn d).continuousOn.comp hc.continuousOn hm
  have hCont : ContinuousOn (u ∘ arc) (Icc 0 1) := hUCont.comp hArcCont hK
  have hPos (t : ℝ) (ht : t ∈ interior (Icc (0 : ℝ) 1)) : 0 < deriv (u ∘ arc) t := by
    rw [interior_Icc] at ht
    have htc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hN : closedStrip ∈ 𝓝 (s,t) := by
      refine mem_of_superset (continuous_snd.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ht)) ?_
      exact fun _ h ↦ Ioo_subset_Icc_self h
    have hA := (((unaryFullStripChart_contDiffOn d) (s,t) (hm htc)).contDiffAt
      hN).differentiableAt (by simp)
    have hp : HasDerivAt (fun q : ℝ ↦ (s,q)) (0,1) t :=
      (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
    have hArc : HasDerivAt arc (ξ t) t := by
      have h : HasDerivAt arc (fderiv ℝ (unaryFullStripChart d) (s,t) (0,1)) t :=
        hA.hasFDerivAt.comp_hasDerivAt t hp
      rw [← fderivWithin_of_mem_nhds hN] at h
      exact h
    rw [((hu t htc).hasFDerivAt.comp_hasDerivAt t hArc).deriv]
    let A := fderiv ℝ u (arc t)
    let C := fderiv ℝ (unaryTime d) (arc t)
    let v := ξ t
    have hC : C v = 1 := unaryTime_differential_fullStripChart d (hm htc) (0,1)
    have hOne : |(A - C) 1| < ε := by
      simpa only [sub_apply,A,C,u,arc,Real.dist_eq,
        abs_sub_comm] using h₁' (arc t) (hK htc)
    have hI'': |(A - C) Complex.I| < ε := by
      simpa only [sub_apply,A,C,u,arc,Real.dist_eq,
        abs_sub_comm] using hI' (arc t) (hK htc)
    have hNear : |(A - C) v| < 1 := calc
      |(A - C) v| = |v.re * (A - C) 1 + v.im * (A - C) Complex.I| := by
        rw [clm_eval_complex (A - C) v]
      _ ≤ |v.re * (A - C) 1| + |v.im * (A - C) Complex.I| := abs_add_le _ _
      _ ≤ B * ε + B * ε := by
        simp only [abs_mul]
        exact add_le_add
          (mul_le_mul ((Complex.abs_re_le_norm v).trans (hB t htc))
            hOne.le (abs_nonneg _) hB₀)
          (mul_le_mul ((Complex.abs_im_le_norm v).trans (hB t htc))
            hI''.le (abs_nonneg _) hB₀)
      _ < 1 := hεB
    change 0 < A v
    rw [sub_apply,hC] at hNear
    exact by linarith [(abs_lt.mp hNear).1]
  exact strictMonoOn_of_deriv_pos (convex_Icc _ _) hCont hPos (by norm_num)
    (by norm_num) zero_lt_one

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.unary_pulledTime_lt_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.unary_pulledTime_lt_endpoints
