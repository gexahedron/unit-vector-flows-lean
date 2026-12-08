module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.RadialNullaryReadback
import all JainFirst.Unconditional.DesignatedBrokenPairLimits.RadialNullaryReadback
import all JainFirst.Floer.StableEndHamiltonians
import all JainFirst.Floer.SinglePuncturePairStructures
import all JainFirst.NativeInterface.Data
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-! At a fixed nonzero autonomous Hamiltonian value, the *actual*
one-ended radial perturbation has nonzero source curl. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer Floer.StableEndHamiltonians

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

private theorem wedge_complex_basis (A B : ℂ →L[ℝ] ℝ) (v w : ℂ) :
    A v * B w - A w * B v =
      (v.re * w.im - v.im * w.re) * (A 1 * B I - A I * B 1) := by
  have hr (z : ℂ) : z.re • (1 : ℂ) + z.im • I = z := by
    apply Complex.ext <;> simp [Complex.real_smul]
  conv_lhs => rw [← hr v,← hr w]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

private theorem cutoff_curl_of_scalar
    {b τ : ℂ → ℝ} {z : ℂ} (hb : ContDiffAt ℝ ∞ b z) (hτ : ContDiffAt ℝ ∞ τ z) (c : ℝ) :
    fderiv ℝ (fun q ↦ (b q*c)*fderiv ℝ τ q I) z 1 -
        fderiv ℝ (fun q ↦ (b q*c)*fderiv ℝ τ q 1) z I =
      c*(fderiv ℝ b z 1*fderiv ℝ τ z I - fderiv ℝ b z I*fderiv ℝ τ z 1) := by
  have hT (v : ℂ) : HasFDerivAt (fun q ↦ fderiv ℝ τ q v)
      ((fderiv ℝ (fderiv ℝ τ) z).flip v) z := by
    have h := ((hτ.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
    simpa only [ContinuousLinearMap.comp_zero,zero_add] using h.clm_apply (hasFDerivAt_const v z)
  have hD (v : ℂ) := ((hb.differentiableAt (by simp)).hasFDerivAt.mul_const c).fun_mul (hT v)
  rw [(hD I).fderiv,(hD 1).fderiv]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.flip_apply,smul_eq_mul]
  rw [(hτ.isSymmSndFDerivAt (by simp)) 1 I]
  ring

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {Iₘ : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M]
  {form : SmoothTwoForm Iₘ M}

private theorem nullary_oneForm_literal
    {d : PolygonDomain 0} (C : RadialEnds d) (A : StripData form)
    {J : SmoothAlmostComplexStructure Iₘ M} (hJ : form.Compatible J)
    (x : M) {c : ℝ} (hH : ∀ t,A.hamiltonian (t,x) = c) (z v : ℂ) :
    NativeInterface.oneForm (C.singlePuncturePolygonData A hJ) z v x =
      (nullaryRadialBump C z*c) * fderiv ℝ (nullaryRadialTime d) z v := by
  unfold NativeInterface.oneForm
  change v.re * (polygonData C (fun _ ↦ A) J hJ).hamiltonianReal z x +
    v.im * (polygonData C (fun _ ↦ A) J hJ).hamiltonianImag z x = _
  rw [polygonData_eval]
  change (∑ j : Fin 1,endCovector (d := d) (fun _ ↦ A) C.radius j z x) v = _
  rw [nullaryRadialBump_eq C,nullaryRadialTime_eq d,
    Fin.sum_univ_one,endCovector,smul_apply,smul_eq_mul,hH]

/-- The nullary component at the selected physical radial datum is not
closed at a genuine source-interior point; no map regularity is assumed. -/
theorem nullary_actual_curl_nonzero
    {d : PolygonDomain 0} (C : RadialEnds d) (A : StripData form)
    {J : SmoothAlmostComplexStructure Iₘ M} (hJ : form.Compatible J)
    (x : M) {c : ℝ} (hc : c ≠ 0) (hH : ∀ t,A.hamiltonian (t,x) = c) :
    let K := fun z v ↦ NativeInterface.oneForm (C.singlePuncturePolygonData A hJ) z v x
    ∃ z ∈ openDisc, fderiv ℝ (fun w ↦ K w I) z 1 ≠ fderiv ℝ (fun w ↦ K w 1) z I := by
  let q := radialEndMap d 0 C.cutoff
  let b := nullaryRadialBump C
  let τ := nullaryRadialTime d
  let p (s : ℝ) := (s,(1/2 : ℝ))
  have hp (s : ℝ) : p s ∈ openStrip := by
    change (1/2 : ℝ) ∈ Ioo 0 1
    norm_num
  have hClosed (s : ℝ) : p s ∈ closedStrip := Ioo_subset_Icc_self (hp s)
  have hb : ContDiff ℝ ∞ b := by
    rw [show b = endBump (d.puncture 0) C.radius from nullaryRadialBump_eq C]
    exact endBump_contDiff _ _
  have hbLine : Differentiable ℝ (fun s ↦ b (q (p s))) := by
    intro s
    have hpS : ContDiffAt ℝ ∞ p s := by fun_prop
    exact ((hb.contDiffAt.comp _ (nullary_radial_time_and_smooth d C.cutoff (hClosed s)).2).comp
      s hpS).differentiableAt (by simp)
  obtain ⟨h₀,s₁,h₁⟩ := nullary_radial_cutoff_changes C
  obtain ⟨s,hs⟩ : ∃ s,deriv (fun t ↦ b (q (p t))) s ≠ 0 := by
    by_contra! h
    exact one_ne_zero (h₀.symm.trans ((is_const_of_deriv_eq_zero hbLine h) 0 s₁ |>.trans h₁))
  let z := q (p s)
  have hz : z ∈ openDisc := nullary_radialInterior d C.cutoff (hp s)
  have hnorm : ‖z‖ < 1 := by simpa only [openDisc,mem_ball,dist_zero_right] using hz
  have hdist : dist z (d.puncture 0) < 2 := calc
    _ ≤ ‖z‖ + ‖d.puncture 0‖ := dist_le_norm_add_norm z (d.puncture 0)
    _ < 2 := by rw [norm_puncture]; linarith
  have hτ : ContDiffAt ℝ ∞ τ z := by
    rw [show τ = endTime d 0 from nullaryRadialTime_eq d]
    exact endTime_contDiffAt d 0 (DiscBoundaryExpansion.openDisc_subset_surface d hz) hdist
  have hq := ((nullary_radial_time_and_smooth d C.cutoff (hClosed s)).2.differentiableAt
    (by simp)).hasFDerivAt
  let Q := fderiv ℝ q (p s)
  have hTime : (fderiv ℝ τ z).comp Q = ContinuousLinearMap.snd ℝ ℝ ℝ := by
    have hE : τ ∘ q =ᶠ[𝓝 (p s)] Prod.snd := by
      have hOpen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
      filter_upwards [hOpen.mem_nhds (hp s)] with r hr
      exact (nullary_radial_time_and_smooth d C.cutoff (Ioo_subset_Icc_self hr)).1
    have h := ((hτ.differentiableAt (by simp)).hasFDerivAt.comp (p s) hq).fderiv
    rw [hE.fderiv_eq,fderiv_snd] at h
    exact h.symm
  have hT₀ : fderiv ℝ τ z (Q (1,0)) = 0 := DFunLike.congr_fun hTime (1,0)
  have hT₁ : fderiv ℝ τ z (Q (0,1)) = 1 := DFunLike.congr_fun hTime (0,1)
  have hB₀ : fderiv ℝ b z (Q (1,0)) ≠ 0 := by
    have hLine : HasDerivAt p (1,0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s (1/2 : ℝ))
    have hd := (((hb.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp (p s)
      hq).comp_hasDerivAt s hLine).deriv
    exact hd ▸ hs
  have hWedge : fderiv ℝ b z 1 * fderiv ℝ τ z I -
      fderiv ℝ b z I * fderiv ℝ τ z 1 ≠ 0 := by
    intro h
    have hW := wedge_complex_basis (fderiv ℝ b z) (fderiv ℝ τ z) (Q (1,0)) (Q (0,1))
    simp only [hT₀,hT₁,h,mul_one,mul_zero,sub_zero] at hW
    exact hB₀ hW
  refine ⟨z,hz,?_⟩
  simp_rw [nullary_oneForm_literal C A hJ x hH]
  apply sub_ne_zero.mp
  rw [cutoff_curl_of_scalar hb.contDiffAt hτ c]
  exact mul_ne_zero hc hWedge

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.nullary_actual_curl_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.nullary_actual_curl_nonzero
