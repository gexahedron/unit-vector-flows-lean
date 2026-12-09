module

public import JainFirst.LagrangianBoundaryDarboux
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy
import TauCeti.Geometry.Symplectic.Liouville.Radial
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Exact-Stokes rigidity in Darboux coordinates

The polar cap used for Stokes is defined on the whole plane and takes values in the closed
disc. Its cosine radial coordinate allows the original disc to have only within-set
regularity at the boundary.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Real Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst

private def boundaryCircle (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.ofRealCLM t * Complex.I)

private def stokesCap (z : ℝ × ℝ) : ℂ :=
  Real.cos (Real.pi / 2 * z.1) • boundaryCircle z.2

private theorem norm_boundaryCircle (t : ℝ) : ‖boundaryCircle t‖ = 1 :=
  by simpa only [boundaryCircle, ofRealCLM_apply, ofReal_mul] using
    Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

private theorem contDiff_stokesCap : ContDiff ℝ 2 stokesCap := by
  unfold stokesCap boundaryCircle
  fun_prop

private theorem mapsTo_stokesCap : MapsTo stokesCap univ (closedBall 0 1) := by
  intro z _
  rw [mem_closedBall_zero_iff, stokesCap, norm_smul, norm_boundaryCircle, mul_one,
    Real.norm_eq_abs]
  exact abs_cos_le_one _

private theorem stokesCap_snd (s : ℝ) :
    stokesCap (s, 1) = stokesCap (s, -1) := by
  have h : boundaryCircle 1 = 1 := by simp [boundaryCircle]
  have hneg : boundaryCircle (-1) = 1 := by
    simp only [boundaryCircle, ofRealCLM_apply, ofReal_neg, ofReal_one, mul_neg, mul_one,
      neg_mul, Complex.exp_neg, ofReal_mul, ofReal_ofNat, Complex.exp_two_pi_mul_I, inv_one]
  rw [stokesCap, stokesCap, h, hneg]

private theorem stokesCap_fst (t : ℝ) : stokesCap (1, t) = 0 := by
  simp [stokesCap]

private theorem stokesCap_open_mem {z : ℝ × ℝ} (hz : z.1 ∈ Ioo (0 : ℝ) 1) :
    stokesCap z ∈ ball 0 1 := by
  have hx : 0 < Real.pi / 2 * z.1 := mul_pos (by positivity) hz.1
  have hπ : Real.pi / 2 * z.1 < Real.pi / 2 := by
    simpa using mul_lt_mul_of_pos_left hz.2 (half_pos Real.pi_pos)
  rw [mem_ball_zero_iff, stokesCap, norm_smul, norm_boundaryCircle, mul_one, Real.norm_eq_abs,
    abs_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩)]
  simpa only [Real.cos_zero] using
    Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith [Real.pi_pos]) hx

private theorem exists_stokesCap_eq {w : ℂ} (hw : w ∈ closedBall 0 1) :
    ∃ z ∈ Icc ((0 : ℝ), (-1 : ℝ)) (1, 1), stokesCap z = w := by
  rw [mem_closedBall_zero_iff] at hw
  let s := Real.arccos ‖w‖ / (Real.pi / 2)
  let t := w.arg / (2 * Real.pi)
  have hs : s ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Real.arccos_nonneg _) (by positivity), ?_⟩
    rw [div_le_iff₀ (half_pos Real.pi_pos), one_mul]
    simp
  have ht : t ∈ Icc (-1 : ℝ) 1 := by
    have hp : 0 < 2 * Real.pi := by positivity
    exact ⟨(le_div_iff₀ hp).mpr (by linarith [w.neg_pi_lt_arg]),
      (div_le_iff₀ hp).mpr (by linarith [w.arg_le_pi])⟩
  refine ⟨(s, t), ⟨⟨hs.1, ht.1⟩, hs.2, ht.2⟩, ?_⟩
  have hs' : Real.pi / 2 * s = Real.arccos ‖w‖ := by
    dsimp [s]
    field_simp
  have ht' : 2 * Real.pi * t = w.arg := by
    dsimp [t]
    field_simp
  rw [stokesCap, hs', Real.cos_arccos (by linarith [norm_nonneg w]) hw, boundaryCircle]
  simpa only [Complex.real_smul, ofRealCLM_apply, ← ofReal_mul, ht'] using
    Complex.norm_mul_exp_arg_mul_I w

private theorem fderiv_stokesCap (z : ℝ × ℝ) :
    fderiv ℝ stokesCap z (1, 0) =
        (-(Real.pi / 2) * Real.sin (Real.pi / 2 * z.1)) • boundaryCircle z.2 ∧
      fderiv ℝ stokesCap z (0, 1) =
        (2 * Real.pi * Real.cos (Real.pi / 2 * z.1)) • (boundaryCircle z.2 * Complex.I) := by
  let A : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B : ℝ × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hA := ((A.hasFDerivAt (x := z)).const_mul (Real.pi / 2)).cos
  have hB := (((B.hasFDerivAt (x := z)).const_mul ((2 * Real.pi : ℝ) : ℂ)).mul_const
    Complex.I).cexp
  have hd := (hA.smul hB).fderiv
  change fderiv ℝ stokesCap z = _ at hd
  constructor
  · rw [hd]
    simp [A, B, boundaryCircle, mul_comm]
  · rw [hd]
    simp [A, B, boundaryCircle, smul_smul, Complex.real_smul, mul_assoc, mul_left_comm]
    ring

section Model

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem disc_eqOn_const_of_exact_boundary_action
    (σ : SymplecticForm V) (J : V → V →L[ℝ] V) {g : ℂ → V}
    (hg : ContDiffOn ℝ 2 g (closedBall 0 1))
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ v, J (g z) (J (g z) v) = -v)
    (htame : ∀ z ∈ ball (0 : ℂ) 1, ∀ v ≠ 0, 0 < σ v (J (g z) v))
    (hCR : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ g z Complex.I = J (g z) (fderiv ℝ g z 1))
    (hbd : pathIntegral σ.radialPrimitive.1 (g ∘ boundaryCircle) (-1) 1 = 0) :
    EqOn g (fun _ ↦ g 0) (closedBall 0 1) := by
  let f := g ∘ stokesCap
  have hf : ContDiff ℝ 2 f := hg.comp_contDiff contDiff_stokesCap (fun z ↦ mapsTo_stokesCap
    (mem_univ z))
  let e (z : ℝ × ℝ) := σ (fderiv ℝ f z (1, 0)) (fderiv ℝ f z (0, 1))
  let R := Icc ((0 : ℝ), (-1 : ℝ)) (1, 1)
  let U := Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hR : closure U = R := by
    rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    change _ = Icc ((0 : ℝ), (-1 : ℝ)) (1, 1)
    rw [Icc_prod_eq]
  have heval (z : ℝ × ℝ) : σ.constSmooth.1 (f z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) f z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) f z (0, 1)] = e z := by
    rw [← SmoothBundleForm.eval₂_apply]
    refine (σ.eval₂_constSmooth_mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) f z
      (show TangentSpace 𝓘(ℝ, ℝ × ℝ) z from (1, 0)) (0, 1)).trans ?_
    have hv (v : ℝ × ℝ) : mvfderiv 𝓘(ℝ, ℝ × ℝ) f z v = fderiv ℝ f z v :=
      mvfderiv_eq_fderiv_apply f z v
    exact congrArg₂ (fun v w : V ↦ σ v w) (hv (1, 0)) (hv (0, 1))
  have hcont : Continuous e :=
    ((σ.constSmooth.isSmoothForm.of_le (by simp : (0 : ℕ∞ω) ≤ ∞)).continuous_apply_mfderiv
      (hf.of_le one_le_two).contMDiff (1, 0) (0, 1)).congr heval
  have hzero : (∫ z in R, e z) = 0 := by
    have h := (σ.constSmooth.isSmoothForm.of_le (by simp : (0 : ℕ∞ω) ≤ ∞))
      |>.setIntegral_eq_rectangleIntegral (hf.of_le one_le_two).contMDiff
        (by norm_num : ((0 : ℝ), (-1 : ℝ)) ≤ (1, 1))
    simp only [heval] at h
    change (∫ z in R, e z) = _ at h
    rw [h, ← σ.mextDeriv_radialPrimitive,
      rectangleIntegral_mextDeriv (σ.radialPrimitive.isSmoothForm.of_le (by simp)) hf.contMDiff]
    have h₁ : (fun t : ℝ ↦ f (1, t)) = fun _ ↦ g 0 :=
      funext fun t ↦ congrArg g (stokesCap_fst t)
    have h₀ : (fun t : ℝ ↦ f (0, t)) = g ∘ boundaryCircle := by
      funext t
      simp [f, stokesCap]
    have heq : (fun s : ℝ ↦ f (s, 1)) = fun s ↦ f (s, -1) :=
      funext fun s ↦ congrArg g (stokesCap_snd s)
    simp only [h₁, h₀, heq, pathIntegral_const_curve, hbd, sub_self]
  have hfactor (z : ℝ × ℝ) (hz : z ∈ U) :
      let q := boundaryCircle z.2
      let v := fderiv ℝ g (stokesCap z) q
      let dr := -(Real.pi / 2) * Real.sin (Real.pi / 2 * z.1)
      let dθ := 2 * Real.pi * Real.cos (Real.pi / 2 * z.1)
      0 < -(dr * dθ) ∧ fderiv ℝ f z (1, 0) = dr • v ∧
        fderiv ℝ f z (0, 1) = dθ • J (g (stokesCap z)) v := by
    have hw := stokesCap_open_mem hz.1
    have hdiff := (hg.contDiffAt (mem_of_superset (isOpen_ball.mem_nhds hw)
      ball_subset_closedBall)).differentiableAt two_ne_zero
    have hcomp := fderiv_comp z hdiff (contDiff_stokesCap.differentiable two_ne_zero z)
    have hx : 0 < Real.pi / 2 * z.1 := mul_pos (by positivity) hz.1.1
    have hπ : Real.pi / 2 * z.1 < Real.pi / 2 := by
      simpa using mul_lt_mul_of_pos_left hz.1.2 (half_pos Real.pi_pos)
    have hsin := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
    have hcos := Real.cos_pos_of_mem_Ioo (show Real.pi / 2 * z.1 ∈
      Ioo (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [Real.pi_pos], hπ⟩)
    have hI : fderiv ℝ g (stokesCap z) (boundaryCircle z.2 * Complex.I) =
        J (g (stokesCap z)) (fderiv ℝ g (stokesCap z) (boundaryCircle z.2)) :=
      (fderiv ℝ g (stokesCap z)).toLinearMap.apply_mul_I_eq_of_apply_I_eq
        (A := (J (g (stokesCap z))).toLinearMap) (hCR _ hw) (hJ _ hw) _
    dsimp
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      (fderiv_stokesCap z).1, (fderiv_stokesCap z).2, map_smul, map_smul, hI]
    refine ⟨?_, rfl, rfl⟩
    rw [neg_pos]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hsin)
      (by positivity)
  have hsmul (a b : ℝ) (v w : V) : σ (a • v) (b • w) = (a * b) * σ v w := by
    change σ.toBilinForm (a • v) (b • w) = (a * b) * σ.toBilinForm v w
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hn (z : ℝ × ℝ) (hz : z ∈ U) : e z ≤ 0 := by
    obtain ⟨h, h₁, h₂⟩ := hfactor z hz
    have hv (v : V) : 0 ≤ σ v (J (g (stokesCap z)) v) := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (htame _ (stokesCap_open_mem hz.1) _ hv).le
    change σ (fderiv ℝ f z (1, 0)) (fderiv ℝ f z (0, 1)) ≤ 0
    rw [h₁, h₂]
    exact (hsmul _ _ _ _).trans_le
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonneg.mp h.le) (hv _))
  have hnR : ∀ z ∈ R, 0 ≤ -e z := by
    rw [← hR]
    exact (isClosed_le continuous_const hcont.neg).closure_subset_iff.2
      (fun z hz ↦ neg_nonneg.mpr (hn z hz))
  have hint := hcont.neg.continuousOn.integrableOn_compact (μ := volume)
    (isCompact_Icc (a := ((0 : ℝ), (-1 : ℝ))) (b := (1, 1)))
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Icc hnR) hint).mp
      (by rw [integral_neg, hzero, neg_zero])
  have hUR : U ⊆ R := by rw [← hR]; exact subset_closure
  have he := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hUR hae) hU
    hcont.neg.continuousOn continuousOn_const
  have hD (z : ℝ × ℝ) (hz : z ∈ U) : fderiv ℝ f z = 0 := by
    obtain ⟨h, h₁, h₂⟩ := hfactor z hz
    have hez : e z = 0 := neg_eq_zero.mp (he hz)
    change σ (fderiv ℝ f z (1, 0)) (fderiv ℝ f z (0, 1)) = 0 at hez
    rw [h₁, h₂, hsmul] at hez
    have hv := (mul_eq_zero.mp hez).resolve_left (neg_ne_zero.mp h.ne')
    have hv0 : fderiv ℝ g (stokesCap z) (boundaryCircle z.2) = 0 :=
      by_contra fun hne ↦ (htame _ (stokesCap_open_mem hz.1) _ hne).ne' hv
    rw [hv0, smul_zero] at h₁
    rw [hv0, map_zero, smul_zero] at h₂
    exact ContinuousLinearMap.prod_ext (ContinuousLinearMap.ext_ring h₁)
      (ContinuousLinearMap.ext_ring h₂)
  obtain ⟨c, hc⟩ := hU.exists_is_const_of_fderiv_eq_zero
    ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
    (hf.differentiable two_ne_zero).differentiableOn hD
  have hfR : EqOn f (fun _ ↦ c) R := by
    rw [← hR]
    exact (isClosed_singleton.preimage hf.continuous).closure_subset_iff.2 hc
  have hc₀ : g 0 = c := by
    have h := hfR (show ((1 : ℝ), (0 : ℝ)) ∈ R from by norm_num [R])
    simpa [f, stokesCap_fst] using h
  intro w hw
  obtain ⟨z, hz, rfl⟩ := exists_stokesCap_eq hw
  exact (hfR hz).trans hc₀.symm

end Model

section Darboux

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A tame pseudoholomorphic disc contained in a relative Darboux chart is constant. The radial
primitive of the constant chart form vanishes along the linear Lagrangian. -/
theorem eqOn_const_of_disc_in_lagrangianDarbouxChart
    {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M} (hJ : form.Tames J)
    {n : ℕ} {L : Set M} {σ : SymplecticForm (BoundaryCoordinates n)}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞)
    (hψL : ψ.toOpenPartialHomeomorph.IsImage L (boundaryPlane n))
    (hσL : σ.IsLagrangian (boundaryPlane n))
    (hψσ : ∀ z ∈ ψ.target, ∀ v w, boundaryChartForm form ψ z ![v, w] = σ v w)
    {u : ℂ → M} (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (closedBall 0 1))
    (huψ : MapsTo u (closedBall 0 1) ψ.source)
    (huL : MapsTo u (sphere 0 1) L)
    (hCR : ∀ z ∈ closedBall (0 : ℂ) 1,
      mfderivWithin 𝓘(ℝ, ℂ) I u (closedBall 0 1) z Complex.I =
        J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u (closedBall 0 1) z (1 : ℂ))) :
    EqOn u (fun _ ↦ u 0) (closedBall 0 1) := by
  let V := BoundaryCoordinates n
  let g := ψ ∘ u
  let J' := J.chartPushforward ψ.toOpenPartialHomeomorph
  have huniq : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [interior_closedBall _ one_ne_zero]
      exact ⟨0, mem_ball_self one_pos⟩)
  obtain ⟨hg, htr⟩ := lagrangianBoundaryChart_transport form J ψ huniq hu huψ hCR
  have hgt (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : g z ∈ ψ.target :=
    ψ.map_source (huψ hz)
  have hJsq (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (v : V) : J' (g z) (J' (g z) v) = -v := by
    have h := hgt z (ball_subset_closedBall hz)
    simpa only [SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using
      (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply ψ.toOpenPartialHomeomorph
        h (ψ.mdifferentiableAt (by simp) (ψ.map_target h)) (ψ.symm.mdifferentiableAt (by simp) h) v
  have ht (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (v : V) (hv : v ≠ 0) :
      0 < σ v (J' (g z) v) := by
    have h := hgt z (ball_subset_closedBall hz)
    obtain ⟨a, b, ha, hb, hcmp⟩ := exists_boundaryChart_energy_bounds hJ ψ
      (show IsCompact ({g z} : Set V) from isCompact_singleton) (singleton_subset_iff.2 h)
    exact (mul_pos ha (sq_pos_of_pos (norm_pos_iff.2 hv))).trans_le
      ((hcmp _ (mem_singleton _) v).1.trans_eq (hψσ _ h _ _))
  have hgCR (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      fderiv ℝ g z Complex.I = J' (g z) (fderiv ℝ g z 1) := by
    have hc := (htr z (ball_subset_closedBall hz)).1
    rwa [fderivWithin_of_mem_nhds
      (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)] at hc
  let γ := g ∘ boundaryCircle
  have hc : ContDiff ℝ 2 boundaryCircle := by unfold boundaryCircle; fun_prop
  have hγ : ContDiff ℝ 2 γ := (hg.of_le (by norm_num)).comp_contDiff hc fun t ↦
    mem_closedBall_zero_iff.2 (norm_boundaryCircle t).le
  have hγL (t : ℝ) : γ t ∈ boundaryPlane n := by
    have ht : boundaryCircle t ∈ sphere (0 : ℂ) 1 :=
      mem_sphere_zero_iff_norm.2 (norm_boundaryCircle t)
    exact (hψL (huψ (sphere_subset_closedBall ht))).2 (huL ht)
  let P : V →L[ℝ] EuclideanSpace ℝ (Fin n) := WithLp.sndL 2 ℝ _ _
  have hPγ : P ∘ γ = fun _ ↦ 0 := funext fun t ↦ (mem_boundaryPlane.mp (hγL t))
  have hγ'L (t : ℝ) : deriv γ t ∈ boundaryPlane n := by
    have hd := P.hasFDerivAt.comp_hasDerivAt t
      ((hγ.differentiable two_ne_zero t).hasDerivAt)
    rw [mem_boundaryPlane]
    change P (deriv γ t) = 0
    rw [← hd.deriv, hPγ, deriv_const]
  have hbd : pathIntegral σ.radialPrimitive.1 γ (-1) 1 = 0 := by
    rw [pathIntegral_def]
    have hzero (t : ℝ) : σ.radialPrimitive.1 (γ t)
        (fun _ ↦ Manifold.curveVelocity 𝓘(ℝ, V) γ t) = 0 := by
      let v := Manifold.curveVelocity 𝓘(ℝ, V) γ t
      have hv : (fun _ : Fin 1 ↦ v) = ![v] := by
        funext j
        fin_cases j
        rfl
      change σ.radialPrimitive.1 (γ t) (fun _ ↦ v) = 0
      rw [hv, σ.radialPrimitive_apply]
      have hm : (v : V) = deriv γ t := Manifold.curveVelocity_eq_deriv
      rw [hm, SymplecticForm.isIsotropic_iff.mp hσL.isIsotropic _ (hγL t) _ (hγ'L t), mul_zero]
    exact (intervalIntegral.integral_congr fun t _ ↦ hzero t).trans
      intervalIntegral.integral_zero
  have hconst :=
    disc_eqOn_const_of_exact_boundary_action σ J' (hg.of_le (by norm_num)) hJsq ht hgCR hbd
  intro z hz
  exact ψ.toOpenPartialHomeomorph.injOn (huψ hz) (huψ (mem_closedBall_self (by norm_num)))
    (hconst hz)

end Darboux

end JainFirst
