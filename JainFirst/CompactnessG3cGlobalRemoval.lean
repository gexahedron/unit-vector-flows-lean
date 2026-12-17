module

public import JainFirst.CompactnessG3cBoundaryAction
public import JainFirst.CompactnessG3cBoundaryChartRemoval
public import JainFirst.CompactnessG3cPunctureGradient
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Removal of a boundary puncture on a compact symplectic target

The uniform small-area gradient estimate places every sufficiently small half-circle
in a prescribed neighbourhood of the Lagrangian. A relative primitive gives a radial
Euler inequality there. The resulting continuous filling can be localized in an
adapted chart, where the equation holds weakly with an exponent above two.
-/

public noncomputable section

open Complex Filter Manifold MeasureTheory Metric Module Set TauCeti TopologicalSpace Topology
open scoped ContDiff Manifold Topology

namespace JainFirst

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F G}
  [I.Boundaryless] [I'.Boundaryless]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold I' ∞ N] [CompactSpace N]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {u : ℂ → M} {x₀ : ℂ} {R : ℝ}

/-- Continuous removal on a compact tame target given a relative primitive near
the image of a smooth embedding into a normed space. Its exterior derivative pulls
back to the ambient two-form, and it vanishes as a tensor on the embedded Lagrangian. -/
theorem exists_continuousOn_update_lagrangian_boundary_of_relativePrimitive
    (hω : form.IsNondegenerate) (hJ : form.Tames J) {i : N → M}
    (hL : hω.IsLagrangianEmbedding I' i)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {e : M → V}
    (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, V) ∞ e)
    (hPrimitive : ∃ (U : Opens M) (W : Set V) (θ : V → V [⋀^Fin 1]→L[ℝ] ℝ),
      range i ⊆ U ∧ IsOpen W ∧ MapsTo e U W ∧ ContDiffOn ℝ ∞ θ W ∧
      (∀ x ∈ range i, θ (e x) = 0) ∧
      (∀ (x : M) (_ : x ∈ U) (v w : TangentSpace I x),
        extDeriv θ (e x) ![mfderiv I 𝓘(ℝ, V) e x v, mfderiv I 𝓘(ℝ, V) e x w] =
          form.eval₂ x v w)) (hx₀ : x₀.im = 0) (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ boundaryHalfPlane ∩ (ball x₀ R \ {x₀}),
      mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
        J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ)))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ range i)
    (henergy : IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane)
      (boundaryHalfPlane ∩ ball x₀ R)) :
    ∃ q ∈ range i, Tendsto u (𝓝[boundaryHalfPlane \ {x₀}] x₀) (𝓝 q) ∧
      ContinuousOn (Function.update u x₀ q) (boundaryHalfPlane ∩ ball x₀ R) := by
  classical
  obtain ⟨U, W, θ, hLU, hW, heW, hθ, hθL, hdθ⟩ := hPrimitive
  have hcompact : IsCompact (e '' range i) :=
    (isCompact_range hL.isImmersion.contMDiff.continuous).image he.continuous
  have hCW : (e '' range i) ⊆ W :=
    image_subset_iff.2 (fun x hx ↦ heW (hLU hx))
  have hθD := hθ.continuousOn_fderiv_of_isOpen hW (by simp)
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn (hθD.mono hCW)
  let B' := |B| + 1
  let W₀ := W ∩ (fun v ↦ ‖fderiv ℝ θ v‖) ⁻¹' Iio B'
  have hW₀ : IsOpen W₀ := hθD.norm.isOpen_inter_preimage hW isOpen_Iio
  let U₀ := (U : Set M) ∩ e ⁻¹' W₀
  have hU₀ : IsOpen U₀ := U.isOpen.inter (hW₀.preimage he.continuous)
  have hL₀ : range i ⊆ U₀ := fun x hx ↦ ⟨hLU hx, heW (hLU hx),
    (hB _ (mem_image_of_mem e hx)).trans_lt (by dsimp [B']; linarith [le_abs_self B])⟩
  have hnear := eventually_boundaryPuncture_mem_lagrangianNeighborhood hJ hL hx₀ hR
    hu hCR huL henergy hU₀ hL₀
  rw [eventually_nhdsWithin_iff] at hnear
  obtain ⟨s, hs, hsmall⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  let r := min s R
  have hr : r ∈ Ioc 0 R := ⟨lt_min hs hR, min_le_right _ _⟩
  let O := ball x₀ r \ {x₀}
  let S := boundaryHalfPlane ∩ O
  have hO : IsOpen O := isOpen_ball.sdiff isClosed_singleton
  have hsub : S ⊆ boundaryHalfPlane ∩ (ball x₀ R \ {x₀}) :=
    inter_subset_inter_right _ (sdiff_subset_sdiff_left (ball_subset_ball hr.2))
  have hmap (z : ℂ) (hz : z ∈ S) : u z ∈ U₀ :=
    hsmall z (ball_subset_ball (min_le_left _ _) hz.2.1) ⟨hz.1, hz.2.2⟩
  let f := e ∘ u
  let g := boundaryAreaDensity form u boundaryHalfPlane
  have huS := hu.mono hsub
  have hf : ContDiffOn ℝ 2 f S :=
    contMDiffOn_iff_contDiffOn.mp
      ((he.of_le (by simp)).comp_contMDiffOn (huS.of_le (by norm_num)))
  have hg := continuousOn_boundaryAreaDensity_of_punctured_map (form := form)
    hO huS (fun z hz ↦ hCR z (hsub hz))
  have hfW : MapsTo f S W := fun z hz ↦ (hmap z hz).2.1
  have hηD (z : ℂ) (hz : z ∈ S) : ‖fderiv ℝ θ (f z)‖ ≤ B' :=
    (mem_Iio.1 (hmap z hz).2.2).le
  have hg0 (z : ℂ) (hz : z ∈ S) : 0 ≤ g z := by
    dsimp [g]
    rw [boundaryAreaDensity, hCR z (hsub hz)]
    by_cases hv : mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ) = 0
    · simp [hv]
    · exact ((SmoothTwoForm.tames_iff.mp hJ) _ _ hv).le
  have hgeq (z : ℂ) (hz : z ∈ S) :
      extDeriv θ (f z) ![fderivWithin ℝ f boundaryHalfPlane z 1,
        fderivWithin ℝ f boundaryHalfPlane z Complex.I] = g z := by
    have huniq : UniqueDiffOn ℝ S := (uniqueDiffOn_setOfPred_le_im 0).inter hO
    have hd := mfderivWithin_comp (u := univ) z
      (he.mdifferentiableAt (by simp)).mdifferentiableWithinAt
      (huS.mdifferentiableOn (by norm_num) z hz) (mapsTo_univ _ _)
      (huniq.uniqueMDiffOn z hz)
    rw [mfderivWithin_univ, mfderivWithin_eq_fderivWithin,
      fderivWithin_inter (hO.mem_nhds hz.2), mfderivWithin_inter (hO.mem_nhds hz.2)] at hd
    have hd' (v : ℂ) : fderivWithin ℝ f boundaryHalfPlane z v =
        mfderiv I 𝓘(ℝ, V) e (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z v) :=
      DFunLike.congr_fun hd (show TangentSpace 𝓘(ℝ, ℂ) z from v)
    rw [hd', hd']
    exact hdθ _ (hmap z hz).1 _ _
  obtain ⟨D, hD, hcompare⟩ :=
    exists_boundaryAmbient_deriv_sq_le_areaDensity hJ hemb he
  have hL' (z : ℂ) (hz : z ∈ O) (him : z.im = 0) : θ (f z) = 0 :=
    hθL _ (huL z ⟨ball_subset_ball hr.2 hz.1, hz.2⟩ him)
  have hcompare' := hcompare hO huS (fun z hz ↦ hCR z (hsub hz))
  have hH : {z : ℂ | x₀.im ≤ z.im} = boundaryHalfPlane := by simp [boundaryHalfPlane, hx₀]
  have hB' : 0 ≤ B' := by dsimp [B']; positivity
  obtain ⟨α, hα, hEuler⟩ := exists_boundaryHalfDisc_areaEuler_of_relativePrimitive
    (x₀ := x₀) (f := f) (η := θ) (g := g) hB' hD.le hW
    (by simpa only [hH, S, O] using hf) (hθ.of_le (by simp))
    (by simpa only [hH, S, O] using hfW) (by simpa only [hH, S, O, g] using hg)
    (by simpa only [hH, g] using
      henergy.mono_set (inter_subset_inter_right _ (ball_subset_ball hr.2)))
    (by simpa only [hH, S, O] using hg0)
    (fun z hz _ ↦ by simpa only [hH] using hgeq z (by simpa only [hH] using hz))
    (fun z hz hiz ↦ hL' z hz (hiz.trans hx₀))
    (by simpa only [hH, S, O] using hηD) (by simpa only [hH, S, O, g, f] using hcompare')
  refine exists_continuousOn_update_lagrangian_boundary_of_areaEuler hJ hL hx₀ hR
    hu hCR huL henergy ⟨r, hr, α, hα, ?_⟩
  simpa only [hH, g] using hEuler

omit [CompactSpace M] [T2Space M] [CompactSpace N] in
/-- The continuous filling of a finite-area boundary puncture solves the equation
weakly in an adapted Lagrangian chart, with a finite Sobolev exponent above two. -/
theorem exists_weak_lagrangian_boundary_filling_above_two_of_tendsto
    (hω : form.IsNondegenerate) (hJ : form.Tames J) {i : N → M}
    (hL : hω.IsLagrangianEmbedding I' i) (hx₀ : x₀.im = 0) (hR : 0 < R)
    {q₀ : M} (hq₀ : q₀ ∈ range i)
    (hlim : Tendsto u (𝓝[boundaryHalfPlane \ {x₀}] x₀) (𝓝 q₀))
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ boundaryHalfPlane ∩ (ball x₀ R \ {x₀}),
      mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
        J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ)))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ range i)
    (henergy : IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane)
      (boundaryHalfPlane ∩ ball x₀ R)) :
    ∃ q ∈ range i, Tendsto u (𝓝[boundaryHalfPlane \ {x₀}] x₀) (𝓝 q) ∧
      ContinuousOn (Function.update u x₀ q) (boundaryHalfPlane ∩ ball x₀ R) ∧
      ∃ (ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates (finrank ℝ F))
          M (BoundaryCoordinates (finrank ℝ F)) ∞) (r : ℝ) (p : ENNReal),
        r ∈ Ioo 0 R ∧ 2 < p ∧ p < ⊤ ∧
        (∀ ⦃x : M⦄, x ∈ ψ.source →
          (ψ x ∈ boundaryPlane (finrank ℝ F) ↔ x ∈ range i)) ∧
        (∀ x ∈ ψ.target ∩ boundaryPlane (finrank ℝ F),
          J.chartPushforward ψ.toOpenPartialHomeomorph x = boundaryStandardComplex (finrank ℝ F)) ∧
        MapsTo (Function.update u x₀ q) (boundaryHalfPlane ∩ ball x₀ r) ψ.source ∧
        IsWeakCauchyRiemannOn p (boundaryHalfPlane ∩ ball x₀ r)
          (fun _ ↦ J.chartPushforward ψ.toOpenPartialHomeomorph) 0
          (ψ ∘ Function.update u x₀ q) := by
  classical
  obtain ⟨y, rfl⟩ := hq₀
  obtain ⟨ψ, ρ, hy, hcenter, hρ, -, hψL, hstd, hlocal⟩ :=
    exists_lagrangianBoundaryChart_continuousRemoval hω hJ hL y
  let U := ψ.source ∩ ψ ⁻¹' ball 0 ρ
  have hU : IsOpen U :=
    ψ.contMDiffOn.continuousOn.isOpen_inter_preimage ψ.open_source isOpen_ball
  have hUy : i y ∈ U := ⟨hy, by change ψ (i y) ∈ ball 0 ρ; rw [hcenter]; exact mem_ball_self hρ⟩
  have hnear := hlim.eventually (hU.mem_nhds hUy)
  rw [eventually_nhdsWithin_iff] at hnear
  obtain ⟨s, hs, hsnear⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  let r := min s R
  have hr : 0 < r := lt_min hs hR
  have hball : ball x₀ r ⊆ ball x₀ R := ball_subset_ball (min_le_right _ _)
  have hsub : boundaryHalfPlane ∩ (ball x₀ r \ {x₀}) ⊆
      boundaryHalfPlane ∩ (ball x₀ R \ {x₀}) :=
    inter_subset_inter_right _ (sdiff_subset_sdiff_left hball)
  have hmap (z : ℂ) (hz : z ∈ boundaryHalfPlane ∩ (ball x₀ r \ {x₀})) : u z ∈ U :=
    hsnear z (ball_subset_ball (min_le_left _ _) hz.2.1) ⟨hz.1, hz.2.2⟩
  obtain ⟨q', hq', hqsource, hlim', -, r', hr', p, hp, hpTop, hweak⟩ :=
    hlocal hx₀ hr (hu.mono hsub) (fun z hz ↦ hCR z (hsub hz))
      (fun z hz hiz ↦ huL z ⟨hball hz.1, hz.2⟩ hiz)
      (fun z hz ↦ (hmap z hz).1) (fun z hz ↦ ball_subset_closedBall (hmap z hz).2)
      (henergy.mono_set (inter_subset_inter_right _ hball))
  refine ⟨q', hq', hlim', continuousOn_update_iff.2 ⟨?_, ?_⟩, ψ, r', p,
    ⟨hr'.1, hr'.2.trans_le (min_le_right _ _)⟩, hp, hpTop, hψL, hstd, ?_, hweak⟩
  · rw [inter_sdiff_assoc]
    exact hu.continuousOn
  · intro _
    exact hlim'.mono_left (nhdsWithin_mono _ fun _ hz ↦ ⟨hz.1.1, hz.2⟩)
  · intro z hz
    rcases eq_or_ne z x₀ with rfl | hne
    · simpa using hqsource
    · rw [Function.update_of_ne hne]
      exact (hmap z ⟨hz.1, ball_subset_ball hr'.2.le hz.2, hne⟩).1

end JainFirst
