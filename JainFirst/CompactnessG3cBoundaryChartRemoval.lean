module

public import JainFirst.CompactnessG3cBoundaryWeak
public import JainFirst.LagrangianBoundaryEnergy
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Transfer of continuous removal to a Lagrangian boundary chart

A centered adapted chart contains a compact coordinate ball on which one constant
symplectic form uniformly tames the pushed-forward structure. Within that ball,
the flat removal theorem applies using the finite area measured in the original
symplectic form.
-/

public noncomputable section

open Complex Filter Manifold MeasureTheory Metric Module Set TauCeti
open scoped InnerProductSpace Manifold Topology

namespace JainFirst

private theorem exists_boundaryCoordinateForm (n : ℕ) :
    ∃ Ω : SymplecticForm (BoundaryCoordinates n), ∀ v w,
      Ω v w = ⟪boundaryStandardComplex n v, w⟫_ℝ := by
  let V := BoundaryCoordinates n
  let A := boundaryStandardComplex n
  let B : LinearMap.BilinForm ℝ V := ((innerSL ℝ).comp A).toLinearMap₁₂
  have hB (v w : V) : B v w = ⟪A v, w⟫_ℝ := rfl
  have hAlt : B.IsAlt := by
    intro v
    rw [hB, WithLp.prod_inner_apply, boundaryStandardComplex_ofLp]
    simp [real_inner_comm]
  let A₀ : AlmostComplexStructure V :=
    ⟨A.toLinearMap, by
      ext v
      apply WithLp.ofLp_injective (p := 2)
      change (A (A v)).ofLp = (-v).ofLp
      rw [boundaryStandardComplex_ofLp, boundaryStandardComplex_ofLp]
      rw [WithLp.ofLp_neg]
      rfl⟩
  have hpos (v : V) (hv : v ≠ 0) : 0 < B v (A₀ v) := by
    rw [hB]
    change 0 < ⟪A v, A v⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    intro h
    have := congrArg A h
    have hv' : A (A v) = -v := A₀.apply_apply v
    rw [hv', map_zero, neg_eq_zero] at this
    exact hv this
  refine ⟨SymplecticForm.ofTames B hAlt hpos, fun v w ↦ ?_⟩
  rw [SymplecticForm.ofTames_apply]
  exact hB v w

private theorem boundaryCoordinate_uniform_tame {n : ℕ}
    {Ω : SymplecticForm (BoundaryCoordinates n)}
    (hΩ : ∀ v w, Ω v w = ⟪boundaryStandardComplex n v, w⟫_ℝ)
    {A : BoundaryCoordinates n →L[ℝ] BoundaryCoordinates n}
    (hA : ‖A - boundaryStandardComplex n‖ ≤ 1 / 2) (v : BoundaryCoordinates n) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ Ω v (A v) := by
  let C := boundaryStandardComplex n
  have hnorm : ‖C v‖ = ‖v‖ := by
    have hsq : ‖C v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        WithLp.prod_inner_apply, WithLp.prod_inner_apply, boundaryStandardComplex_ofLp]
      simp [add_comm]
    nlinarith [norm_nonneg (C v), norm_nonneg v]
  have hdiff : ‖A v - C v‖ ≤ (1 / 2 : ℝ) * ‖v‖ :=
    ((A - C).le_opNorm v).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have h : |⟪C v, A v - C v⟫_ℝ| ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    calc
      _ ≤ ‖C v‖ * ‖A v - C v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * ((1 / 2 : ℝ) * ‖v‖) := by rw [hnorm]; gcongr
      _ = _ := by ring
  have h' := (abs_le.mp h).1
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hnorm] at h'
  rw [hΩ]
  linarith

open scoped ContDiff

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

set_option linter.unusedSectionVars false in
/-- Every point of a smooth Lagrangian boundary admits a centered chart and a compact
coordinate ball with the following removal property. A finite-area pseudoholomorphic
punctured half-disc lying in that chart and ball extends continuously with its value at
the puncture on the Lagrangian. The filled coordinate map solves the weak equation
at some exponent above two on a smaller half-disc. Area is measured in the original
manifold form. -/
theorem exists_lagrangianBoundaryChart_continuousRemoval {form : SmoothTwoForm I M}
    (hΩ : form.IsNondegenerate) {J : SmoothAlmostComplexStructure I M} (hJ : form.Tames J)
    {i : N → M} (hL : hΩ.IsLagrangianEmbedding I' i) (p : N) :
    ∃ (ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates (finrank ℝ F))
        M (BoundaryCoordinates (finrank ℝ F)) ∞) (ρ : ℝ),
      i p ∈ ψ.source ∧ ψ (i p) = 0 ∧ 0 < ρ ∧ closedBall 0 ρ ⊆ ψ.target ∧
      (∀ ⦃x : M⦄, x ∈ ψ.source →
        (ψ x ∈ boundaryPlane (finrank ℝ F) ↔ x ∈ range i)) ∧
      (∀ x ∈ ψ.target ∩ boundaryPlane (finrank ℝ F),
        J.chartPushforward ψ.toOpenPartialHomeomorph x = boundaryStandardComplex (finrank ℝ F)) ∧
      ∀ ⦃u : ℂ → M⦄ ⦃x₀ : ℂ⦄ ⦃R : ℝ⦄, x₀.im = 0 → 0 < R →
        let S := boundaryHalfPlane ∩ (ball x₀ R \ {x₀})
        ContMDiffOn 𝓘(ℝ, ℂ) I 3 u S →
        (∀ z ∈ S, mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
          J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ))) →
        (∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ range i) →
        MapsTo u S ψ.source →
        MapsTo (ψ ∘ u) S (closedBall 0 ρ) →
        IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane)
          (boundaryHalfPlane ∩ ball x₀ R) →
        ∃ q ∈ range i, q ∈ ψ.source ∧ Tendsto u (𝓝[boundaryHalfPlane \ {x₀}] x₀) (𝓝 q) ∧
          ContinuousOn (Function.update u x₀ q) (boundaryHalfPlane ∩ ball x₀ R) ∧
          ∃ r ∈ Ioo 0 R, ∃ p : ENNReal, 2 < p ∧ p < ⊤ ∧
            IsWeakCauchyRiemannOn p (boundaryHalfPlane ∩ ball x₀ r)
              (fun _ ↦ J.chartPushforward ψ.toOpenPartialHomeomorph) 0
              (ψ ∘ Function.update u x₀ q) := by
  classical
  let n := finrank ℝ F
  let V := BoundaryCoordinates n
  let P := boundaryPlane n
  obtain ⟨ψ, hp, hψ0, hψL, hA, hstd⟩ := exists_lagrangianBoundaryChart hΩ hJ hL p
  let A := J.chartPushforward ψ.toOpenPartialHomeomorph
  have h0 : (0 : V) ∈ ψ.target := hψ0 ▸ ψ.map_source hp
  have hA0 : A 0 = boundaryStandardComplex n := hstd 0 ⟨h0, P.zero_mem⟩
  have hnear : ψ.target ∩ {x : V | ‖A x - boundaryStandardComplex n‖ < (1 / 2 : ℝ)} ∈
      𝓝 (0 : V) := by
    have hcont : ContinuousAt (fun x : V ↦ ‖A x - boundaryStandardComplex n‖) 0 :=
      ((hA.continuousOn.continuousAt (ψ.open_target.mem_nhds h0)).sub
        continuousAt_const).norm
    refine inter_mem (ψ.open_target.mem_nhds h0) ?_
    exact hcont.tendsto.eventually (gt_mem_nhds (by simp [hA0]))
  obtain ⟨r, hr, hrnear⟩ := Metric.mem_nhds_iff.mp hnear
  let ρ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hρnear := (closedBall_subset_ball (half_lt_self hr) :
    closedBall (0 : V) ρ ⊆ ball 0 r).trans hrnear
  have hρtarget : closedBall (0 : V) ρ ⊆ ψ.target := hρnear.trans inter_subset_left
  obtain ⟨Ω, hΩeq⟩ := exists_boundaryCoordinateForm n
  have hΩL (v : V) (hv : v ∈ P) (w : V) (hw : w ∈ P) : Ω v w = 0 := by
    rw [hΩeq]
    rw [real_inner_comm]
    exact inner_boundaryStandardComplex hw hv
  refine ⟨ψ, ρ, hp, hψ0, hρ, hρtarget, fun _ hx ↦ hψL hx, hstd, ?_⟩
  intro u x₀ R hx₀ hR S hu hCR huL huψ hK henergy
  let O := ball x₀ R \ {x₀}
  let w := ψ ∘ u
  let K := closedBall (0 : V) ρ
  have hO : IsOpen O := isOpen_ball.sdiff isClosed_singleton
  have hH : UniqueDiffOn ℝ boundaryHalfPlane := uniqueDiffOn_setOfPred_le_im 0
  have hS : UniqueDiffOn ℝ S := hH.inter hO
  have hD (z : ℂ) (hz : z ∈ S) :
      mfderivWithin 𝓘(ℝ, ℂ) I u S z = mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z :=
    mfderivWithin_inter (hO.mem_nhds hz.2)
  have hDw (z : ℂ) (hz : z ∈ S) :
      fderivWithin ℝ w S z = fderivWithin ℝ w boundaryHalfPlane z :=
    fderivWithin_inter (hO.mem_nhds hz.2)
  have hCRS (z : ℂ) (hz : z ∈ S) :
      mfderivWithin 𝓘(ℝ, ℂ) I u S z Complex.I =
        J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u S z (1 : ℂ)) := by
    rw [hD z hz]
    exact hCR z hz
  obtain ⟨hw, htr⟩ := lagrangianBoundaryChart_transport form J ψ hS hu huψ hCRS
  have hCRw (z : ℂ) (hz : z ∈ S) :
      fderivWithin ℝ w boundaryHalfPlane z Complex.I =
        A (w z) (fderivWithin ℝ w boundaryHalfPlane z 1) := by
    have he : fderivWithin ℝ w S z Complex.I = A (w z) (fderivWithin ℝ w S z 1) :=
      (htr z hz).1
    rwa [hDw z hz] at he
  have hJsq (x : V) (hx : x ∈ K) (v : V) : A x (A x v) = -v := by
    have hxt := hρtarget hx
    simpa only [SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using
      (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply ψ.toOpenPartialHomeomorph
        hxt (ψ.mdifferentiableAt (by simp) (ψ.map_target hxt))
        (ψ.symm.mdifferentiableAt (by simp) hxt) v
  obtain ⟨a, b, ha, -, hbounds⟩ :=
    exists_boundaryChart_energy_bounds hJ ψ (isCompact_closedBall _ _) hρtarget
  have harea (z : ℂ) (hz : z ∈ S) :
      a * ‖fderivWithin ℝ w boundaryHalfPlane z 1‖ ^ 2 ≤
        boundaryAreaDensity form u boundaryHalfPlane z := by
    have he : boundaryAreaDensity form u S z =
        boundaryChartForm form ψ (w z) ![fderivWithin ℝ w S z 1,
          fderivWithin ℝ w S z Complex.I] := (htr z hz).2
    have hareaEq : boundaryAreaDensity form u S z =
        boundaryAreaDensity form u boundaryHalfPlane z := by
      simp only [boundaryAreaDensity, hD z hz]
    rw [← hareaEq, he, hDw z hz, hCRw z hz]
    exact (hbounds _ (hK hz) _).1
  have hsmeas : MeasurableSet S :=
    (isClosed_le continuous_const Complex.continuous_im).measurableSet.inter hO.measurableSet
  have hderiv : ContinuousOn (fderivWithin ℝ w boundaryHalfPlane) S :=
    (hw.continuousOn_fderivWithin hS (by norm_num)).congr fun z hz ↦ (hDw z hz).symm
  have hint : IntegrableOn (fun z ↦ ‖fderivWithin ℝ w boundaryHalfPlane z 1‖ ^ 2)
      (boundaryHalfPlane ∩ ball x₀ R) := by
    have hsub : S ⊆ boundaryHalfPlane ∩ ball x₀ R :=
      inter_subset_inter_right _ sdiff_subset
    have hmajor : IntegrableOn (fun z ↦ a⁻¹ * boundaryAreaDensity form u boundaryHalfPlane z) S :=
      (henergy.mono_set hsub).const_mul _
    have hlocal : IntegrableOn (fun z ↦ ‖fderivWithin ℝ w boundaryHalfPlane z 1‖ ^ 2) S := by
      have hcont := (hderiv.clm_apply (continuousOn_const (c := (1 : ℂ)))).norm.pow 2
      refine hmajor.mono' (hcont.aestronglyMeasurable hsmeas) ?_
      filter_upwards [ae_restrict_mem hsmeas] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← div_eq_inv_mul, le_div_iff₀ ha]
      simpa only [mul_comm] using harea z hz
    apply hlocal.congr_set_ae
    filter_upwards [volume.ae_ne x₀] with z hz
    simp [S, hz]
  have hLw (z : ℂ) (hz : z ∈ O) (hiz : z.im = 0) : w z ∈ P :=
    (hψL (huψ ⟨hiz.ge, hz⟩)).mpr (huL z hz hiz)
  obtain ⟨q, hq, r', hr', p', hp', hp'top, hlim, -, -, -, hweak⟩ :=
    exists_weak_boundaryHalfDisc_filling_above_two
      (Ω := Ω) (c := 1 / 2) (by norm_num) hR ψ.open_target (hA.of_le (by simp))
      (isCompact_closedBall _ _) hρtarget hJsq
      (fun x hx v hv y hy ↦ by rw [hstd x ⟨hx.2, hx.1⟩]; exact inner_boundaryStandardComplex hv hy)
      hΩL hx₀ hw hCRw hLw hK
      (fun z hz v ↦ boundaryCoordinate_uniform_tame hΩeq (hρnear (hK hz)).2.le v) hint
  have hnearS : ∀ᶠ z in 𝓝[boundaryHalfPlane \ {x₀}] x₀, z ∈ S := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds x₀ hR)] with z hz hzR
    exact ⟨hz.1, hzR, hz.2⟩
  have hqt := hρtarget hq.1
  have hlimt : Tendsto w (𝓝[boundaryHalfPlane \ {x₀}] x₀) (𝓝[ψ.target] q) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, hnearS.mono fun z hz ↦ hρtarget (hK hz)⟩
  have hlimM : Tendsto u (𝓝[boundaryHalfPlane \ {x₀}] x₀) (𝓝 (ψ.symm q)) :=
    ((ψ.symm.contMDiffOn.continuousOn q hqt).tendsto.comp hlimt).congr'
      (hnearS.mono fun z hz ↦ ψ.left_inv (huψ hz))
  have hfill : ψ ∘ Function.update u x₀ (ψ.symm q) = Function.update w x₀ q := by
    funext z
    rcases eq_or_ne z x₀ with rfl | hne
    · simp only [Function.comp_apply, Function.update_self]
      exact ψ.right_inv hqt
    · simp only [Function.comp_apply, Function.update_of_ne hne, w]
  refine ⟨ψ.symm q, (hψL.symm hqt).mpr hq.2, ψ.map_target hqt, hlimM,
    continuousOn_update_iff.2 ⟨?_, ?_⟩,
    r', hr', p', hp', hp'top, ?_⟩
  · rw [inter_sdiff_assoc]
    exact hu.continuousOn
  · intro _
    exact hlimM.mono_left (nhdsWithin_mono _ fun _ hz ↦ ⟨hz.1.1, hz.2⟩)
  · rw [hfill]
    exact hweak

end JainFirst
