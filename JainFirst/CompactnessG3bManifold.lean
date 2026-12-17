module

public import JainFirst.CompactnessG3bRemovable
public import JainFirst.LagrangianBoundaryEnergy
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Symplectic.Manifold.Darboux
import TauCeti.Geometry.Symplectic.SymplecticTransport

/-!
# Interior elliptic regularity in symplectic manifolds

Interior regularity is local in the target. A finite-area puncture with a continuous
limit can be read in a compact subchart of a Darboux neighborhood of the limit. Its
smooth filling and the equation at the puncture follow from the coordinate theorem.
-/

public noncomputable section

open Complex Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff InnerProductSpace Manifold Topology

namespace JainFirst

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A `C³` solution of the interior Cauchy–Riemann equation for a smooth almost complex
structure is smooth on its open domain. -/
theorem contMDiffOn_of_mfderiv_apply_I_eq
    (J : SmoothAlmostComplexStructure I M)
    {u : ℂ → M} {S : Set ℂ} (hS : IsOpen S) (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u S)
    (hCR : ∀ z ∈ S, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
      J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))) :
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u S := by
  intro z hz
  let ψ := extChartPartialDiffeomorph I ∞ (u z)
  let T := S ∩ u ⁻¹' ψ.source
  have hT : IsOpen T := hu.continuousOn.isOpen_inter_preimage hS ψ.open_source
  have hzT : z ∈ T := ⟨hz, (mem_extChartPartialDiffeomorph_source I ∞ _).2
    BoundarylessManifold.isInteriorPoint⟩
  let v := ψ ∘ u
  let J' := J.chartPushforward ψ.toOpenPartialHomeomorph
  have hvT : MapsTo v T ψ.target := fun _ hw ↦ ψ.map_source hw.2
  obtain ⟨hv, htr⟩ := lagrangianBoundaryChart_transport (0 : SmoothTwoForm I M) J ψ hT.uniqueDiffOn
    (hu.mono inter_subset_left) (fun _ hw ↦ hw.2) (fun w hw ↦ by
      rw [mfderivWithin_of_mem_nhds (hT.mem_nhds hw)]
      exact hCR w hw.1)
  have hv' : ContDiffOn ℝ ∞ v T :=
    contDiffOn_of_fderiv_apply_I_eq hT ψ.open_target
      (J.contDiffOn_chartPushforward ψ.contMDiffOn ψ.symm.contMDiffOn)
      (hv.of_le (by norm_num)) hvT
      (fun w hw ↦ by
        have h := (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply
          ψ.toOpenPartialHomeomorph (hvT hw)
          (ψ.mdifferentiableAt (by simp) (ψ.map_target (hvT hw)))
          (ψ.symm.mdifferentiableAt (by simp) (hvT hw))
        simpa only [SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using h)
      (fun w hw ↦ by
        simpa only [v, J', Function.comp_apply, fderivWithin_of_mem_nhds (hT.mem_nhds hw)]
          using (htr w hw).1)
  have hcomp := ψ.symm.contMDiffOn.comp (contMDiffOn_iff_contDiffOn.mpr hv') hvT
  have heq : u =ᶠ[𝓝 z] ψ.symm ∘ v := by
    filter_upwards [hT.mem_nhds hzT] with w hw
    exact (ψ.left_inv hw.2).symm
  exact ((hcomp.contMDiffAt (hT.mem_nhds hzT)).congr_of_eventuallyEq heq).contMDiffWithinAt

open Classical in
/-- A finite-area puncture in a boundaryless symplectic manifold is smooth across its
continuous limit, and its filled value satisfies the Cauchy–Riemann equation. -/
theorem contMDiffOn_update_of_tendsto_of_finite_area
    {form : SmoothTwoForm I M} (hω : form.IsSymplectic)
    {J : SmoothAlmostComplexStructure I M} (hJ : form.Tames J)
    {u : ℂ → M} {z₀ : ℂ} {R : ℝ} {q : M} (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (ball z₀ R \ {z₀}))
    (hCR : ∀ z ∈ ball z₀ R \ {z₀}, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
      J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (harea : IntegrableOn (boundaryAreaDensity form u univ) (ball z₀ R \ {z₀}))
    (hlim : Tendsto u (𝓝[≠] z₀) (𝓝 q)) :
    let F := Function.update u z₀ q
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ F (ball z₀ R) ∧
      ∀ z ∈ ball z₀ R, mfderiv 𝓘(ℝ, ℂ) I F z Complex.I =
        J (F z) (mfderiv 𝓘(ℝ, ℂ) I F z (1 : ℂ)) := by
  obtain ⟨n, χ, hq, hχq, hχform⟩ := hω.exists_standardDarbouxChart q
  let G := EuclideanSpace ℝ (Fin n)
  let V := WithLp 2 (G × G)
  let A : (G × G) ≃L[ℝ] V := (WithLp.prodContinuousLinearEquiv 2 ℝ G G).symm
  let ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞ := χ.trans A.toPartialDiffeomorph
  let ω₀ : SymplecticForm V := (stdSymplecticForm (V := G)).transport A.toLinearEquiv
  let J₀ := (AlmostComplexStructure.product G).transport A.toLinearEquiv
  have hg (v w : V) : ω₀ v (J₀ w) = ⟪v, w⟫_ℝ := by
    simp [ω₀, J₀, A, stdSymplecticForm_apply, AlmostComplexStructure.product_apply]
    exact (WithLp.prod_inner_apply v w).symm
  have hψcoe : (ψ : M → V) = (A : (G × G) → V) ∘ χ := by
    rw [show ψ = _ from rfl, PartialDiffeomorph.coe_trans,
      ContinuousLinearEquiv.toPartialDiffeomorph_toPartialEquiv]; rfl
  have hψsource : ψ.source = χ.source := by
    ext x
    rw [show ψ = _ from rfl, PartialDiffeomorph.trans_source]
    simp [ContinuousLinearEquiv.toPartialDiffeomorph_toPartialEquiv]
  have hq' : q ∈ ψ.source := by rwa [hψsource]
  have hcψ := (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hq')).continuousAt
  have hψq : ψ q = 0 := by
    rw [hψcoe, Function.comp_apply, hχq, map_zero]
  have hψform (x : M) (hx : x ∈ ψ.source) (v w : TangentSpace I x) :
      form.eval₂ x v w =
        ω₀ (mfderiv I 𝓘(ℝ, V) ψ x v) (mfderiv I 𝓘(ℝ, V) ψ x w) := by
    have hx' : x ∈ χ.source := hψsource ▸ hx
    have hD (t : TangentSpace I x) :
        (mfderiv I 𝓘(ℝ, V) ψ x t : V) = A (mvfderiv I χ x t) := by
      rw [← mvfderiv_apply_eq_mfderiv_apply (ψ : M → V) x t, hψcoe]
      exact A.toContinuousLinearMap.mvfderiv_comp_apply
        (χ.mdifferentiableAt (by simp) hx') t
    have hωA (a b : G × G) : ω₀ (A a) (A b) = stdSymplecticForm a b := by
      change ((stdSymplecticForm (V := G)).transport A.toLinearEquiv)
        (A.toLinearEquiv a) (A.toLinearEquiv b) = _
      simp only [SymplecticForm.transport_apply, LinearEquiv.symm_apply_apply]
    rw [hD v, hD w, hωA]
    exact hχform x hx' v w
  have hωchart (y : V) (hy : y ∈ ψ.target) (v w : V) :
      boundaryChartForm form ψ y ![v, w] = ω₀ v w := by
    let x := ψ.symm y
    have hx : x ∈ ψ.source := ψ.map_target hy
    have hxy : ψ x = y := ψ.right_inv hy
    obtain ⟨v', hv'⟩ := (ψ.isInvertible_mfderiv (by simp) hx).surjective v
    obtain ⟨w', hw'⟩ := (ψ.isInvertible_mfderiv (by simp) hx).surjective w
    have he := (boundaryChartForm_apply_mfderiv form ψ hx v' w').trans (hψform x hx v' w')
    rw [hv', hw'] at he
    calc
      _ = boundaryChartForm form ψ (ψ x) ![v, w] :=
        congrArg (fun a : V ↦ boundaryChartForm form ψ a ![v, w]) hxy.symm
      _ = ω₀ v w := he
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 ψ.open_target 0 (hψq ▸ ψ.map_source hq')
  let K := closedBall (0 : V) (ρ / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKW : K ⊆ ψ.target := (closedBall_subset_ball (by linarith)).trans hρW
  have hnear : ∀ᶠ x in 𝓝 q, x ∈ ψ.source ∧ ψ x ∈ K := by
    have hKq : K ∈ 𝓝 (ψ q) := hψq ▸ closedBall_mem_nhds _ (half_pos hρ)
    filter_upwards [ψ.open_source.mem_nhds hq', hcψ.preimage_mem_nhds hKq] with x hx hxK
    exact ⟨hx, hxK⟩
  obtain ⟨r₀, hr₀, hr₀map⟩ := Metric.mem_nhdsWithin_iff.1 (hlim.eventually hnear)
  let r := min R r₀
  have hr : 0 < r := lt_min hR hr₀
  let P := ball z₀ r \ {z₀}
  have hP : IsOpen P := isOpen_ball.sdiff isClosed_singleton
  have hsub : P ⊆ ball z₀ R \ {z₀} :=
    sdiff_subset_sdiff_left (ball_subset_ball (min_le_left _ _))
  have hmaps (z : ℂ) (hz : z ∈ P) : u z ∈ ψ.source ∧ ψ (u z) ∈ K :=
    hr₀map ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩
  let v := ψ ∘ u
  let J' := J.chartPushforward ψ.toOpenPartialHomeomorph
  obtain ⟨hv, htr⟩ := lagrangianBoundaryChart_transport form J ψ hP.uniqueDiffOn
    (hu.mono hsub) (fun z hz ↦ (hmaps z hz).1) (fun z hz ↦ by
      rw [mfderivWithin_of_mem_nhds (hP.mem_nhds hz)]
      exact hCR z (hsub hz))
  have hCR' (z : ℂ) (hz : z ∈ P) : fderiv ℝ v z Complex.I = J' (v z) (fderiv ℝ v z 1) := by
    simpa only [v, J', Function.comp_apply, fderivWithin_of_mem_nhds (hP.mem_nhds hz)]
      using (htr z hz).1
  have ha' (z : ℂ) (hz : z ∈ P) :
      boundaryAreaDensity form u univ z = ω₀ (fderiv ℝ v z 1) (J' (v z) (fderiv ℝ v z 1)) := by
    have he := (htr z hz).2
    rw [fderivWithin_of_mem_nhds (hP.mem_nhds hz),
      hωchart _ (hKW (hmaps z hz).2)] at he
    change boundaryAreaDensity form u P z = ω₀ (fderiv ℝ v z 1) (fderiv ℝ v z Complex.I) at he
    rw [hCR' z hz] at he
    simpa only [boundaryAreaDensity, mfderivWithin_univ,
      mfderivWithin_of_mem_nhds (hP.mem_nhds hz)] using he
  obtain ⟨a, _, ha, _, hbound⟩ := exists_boundaryChart_energy_bounds hJ ψ hK hKW
  have htame (z : ℂ) (hz : z ∈ P) (w : V) : a * ‖w‖ ^ 2 ≤ ω₀ w (J' (v z) w) := by
    have h₁ := (hbound _ (hmaps z hz).2 w).1
    rwa [hωchart _ (hKW (hmaps z hz).2)] at h₁
  have henergy : IntegrableOn (fun z ↦ ‖fderiv ℝ v z 1‖ ^ 2) (ball z₀ r) := by
    refine (IntegrableOn.congr_set_ae ?_ (sdiff_null_ae_eq_self (measure_singleton z₀)).symm)
    refine ((harea.mono_set hsub).const_mul a⁻¹).mono'
      ((measurable_fderiv_apply_const ℝ v 1).norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hP.measurableSet] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _), ha' z hz, ← div_eq_inv_mul, le_div_iff₀ ha]
    simpa [mul_comm] using htame z hz (fderiv ℝ v z 1)
  have hJsq (y : V) (hy : y ∈ K) (w : V) : J' y (J' y w) = -w := by
    simpa only [SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using
      (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply ψ.toOpenPartialHomeomorph
        (hKW hy) (ψ.mdifferentiableAt (by simp) (ψ.map_target (hKW hy)))
        (ψ.symm.mdifferentiableAt (by simp) (hKW hy)) w
  obtain ⟨y, hyK, hy, hwK, hw, hwCR⟩ := ω₀.exists_contDiffOn_update_of_finite_energy
    (J₀ := J₀) (ℓ := ⊤) le_top hg ha hr ψ.open_target
    (J.contDiffOn_chartPushforward ψ.contMDiffOn ψ.symm.contMDiffOn)
    hK hKW hJsq hv hCR' (fun z hz ↦ (hmaps z hz).2) htame henergy
  have hyq : y = ψ q := tendsto_nhds_unique hy (hcψ.tendsto.comp hlim)
  let F := Function.update u z₀ q
  let w := Function.update v z₀ y
  have hF : EqOn F (ψ.symm ∘ w) (ball z₀ r) := fun z hz ↦ by
    by_cases hzz : z = z₀
    · subst z
      simp [F, w, hyq, ψ.left_inv hq']
    · simp [F, w, v, Function.update_of_ne hzz, ψ.left_inv (hmaps z ⟨hz, hzz⟩).1]
  have hFnear : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ F (ball z₀ r) :=
    (ψ.symm.contMDiffOn.comp (contMDiffOn_iff_contDiffOn.mpr hw) (hwK.mono_right hKW)).congr hF
  have hFoff : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ F (ball z₀ R \ {z₀}) :=
    (contMDiffOn_of_mfderiv_apply_I_eq J (isOpen_ball.sdiff isClosed_singleton) hu hCR).congr
      fun _ hz ↦ Function.update_of_ne hz.2 _ _
  have hF₀ := hFnear.contMDiffAt (ball_mem_nhds z₀ hr)
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hzz : z = z₀
    · subst z
      exact hF₀.contMDiffWithinAt
    · exact (hFoff.contMDiffAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds
        ⟨hz, hzz⟩)).contMDiffWithinAt
  · by_cases hzz : z = z₀
    · subst z
      have hcomp : ψ ∘ F =ᶠ[𝓝 z₀] w := by
        filter_upwards [ball_mem_nhds z₀ hr] with z hz
        exact (congrArg (fun x : M ↦ ψ x) (hF hz)).trans (ψ.right_inv (hKW (hwK hz)))
      change mfderiv 𝓘(ℝ, ℂ) I F z₀ Complex.I =
        J (F z₀) (mfderiv 𝓘(ℝ, ℂ) I F z₀ (1 : ℂ))
      have hqF : F z₀ = q := by simp [F]
      have hFs : F z₀ ∈ ψ.source := hqF.symm ▸ hq'
      have hD (t : ℂ) : fderiv ℝ w z₀ t =
          mfderiv I 𝓘(ℝ, V) ψ (F z₀) (mfderiv 𝓘(ℝ, ℂ) I F z₀ t) := by
        have hdψ := ψ.mdifferentiableAt (by simp) hFs
        have hdF := (hF₀.mdifferentiableAt (by simp)).hasMFDerivAt
        have hdw := (hdψ.hasMFDerivAt.comp z₀ hdF).congr_of_eventuallyEq_abuse hcomp.symm
        have hd := hdw.mfderiv
        rw [mfderiv_eq_fderiv] at hd
        exact DFunLike.congr_fun hd (show TangentSpace 𝓘(ℝ, ℂ) z₀ from t)
      have hcomm := (J.toContMDiff ⊤).mfderiv_comp_toEndomorphism ψ.toOpenPartialHomeomorph
        hFs (ψ.mdifferentiableAt (by simp) hFs)
        (ψ.symm.mdifferentiableAt (by simp) (ψ.map_source hFs))
      have hcomm' (t : TangentSpace I (F z₀)) :
          mfderiv I 𝓘(ℝ, V) ψ (F z₀) (J (F z₀) t) =
            J' (ψ (F z₀)) (mfderiv I 𝓘(ℝ, V) ψ (F z₀) t) := by
        simp only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply,
          SmoothAlmostComplexStructure.toContMDiff_chartPushforward,
          PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] at hcomm
        exact congrArg
          (fun L : TangentSpace I (F z₀) →L[ℝ] TangentSpace 𝓘(ℝ, V) (ψ (F z₀)) ↦ (L t : V)) hcomm
      have hwval : w z₀ = ψ (F z₀) := by simp [w, hyq, hqF]
      have heq : fderiv ℝ w z₀ Complex.I = J' (w z₀) (fderiv ℝ w z₀ 1) :=
        hwCR z₀ (mem_ball_self hr)
      simp only [hD, hwval] at heq
      apply (ψ.isInvertible_mfderiv (by simp) hFs).injective
      rw [hcomm']
      exact heq
    · have heq : F =ᶠ[𝓝 z] u :=
        (eventually_ne_nhds hzz).mono fun _ hw ↦ Function.update_of_ne hw _ _
      have hzP : z ∈ ball z₀ R \ {z₀} := ⟨hz, hzz⟩
      have hcu := hu.contMDiffAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hzP)
      have hdu := (hcu.mdifferentiableAt (by norm_num)).hasMFDerivAt
      have hDF := (hdu.congr_of_eventuallyEq_abuse heq).mfderiv
      have hval : F z = u z := Function.update_of_ne hzz _ _
      change mfderiv 𝓘(ℝ, ℂ) I F z Complex.I = J (F z) (mfderiv 𝓘(ℝ, ℂ) I F z (1 : ℂ))
      rw [hDF, hval]
      exact hCR z hzP

end JainFirst
