module

public import JainFirst.Floer.V4.PolygonCharts.ConformalEndIntegrability
public import JainFirst.Native.CompactnessEnergy
public import JainFirst.StableExtraction2Area
public import JainFirst.StripRelativeClassSmooth
import JainFirst.Floer.PolygonCalculus
import all JainFirst.Native.CompactnessEnergy
import all JainFirst.StripRelativeClassSmooth
import all JainFirst.LagrangianBoundaryEnergy
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import all Mathlib.Analysis.Complex.Basic
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! Symplectic area in the actual conformal end coordinates of a polygon. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "C" => 𝓘(ℝ, ℂ)

private def complexMultiplier (a : ℂ) : ℂ →L[ℝ] ℂ :=
  (a • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ

private theorem det_complexMultiplier (a : ℂ) :
    (complexMultiplier a).toLinearMap.det = Complex.normSq a := by
  change ((a • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).restrictScalars ℝ).det = _
  rw [LinearMap.det_restrictScalars_eq_normSq, LinearMap.det_smul, LinearMap.det_id]
  simp

private theorem integral_stripConformal_pullback {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f : ℝ × ℝ → ℂ} (hf : ∀ q ∈ U, DifferentiableAt ℝ f q)
    (hconf : ∀ q ∈ U, fderiv ℝ f q (0, 1) = Complex.I * fderiv ℝ f q (1, 0))
    (hinj : InjOn f U) (g : ℂ → ℝ) :
    (∫ z in f '' U, g z) =
      ∫ q in U, Complex.normSq (fderiv ℝ f q (1, 0)) * g (f q) := by
  let L := Complex.equivRealProdCLM
  let V := L ⁻¹' U
  let F := f ∘ L
  let D (z : ℂ) := complexMultiplier (fderiv ℝ f (L z) (1, 0))
  have hV : MeasurableSet V := hU.measurableSet.preimage L.continuous.measurable
  have hF (z : ℂ) (hz : z ∈ V) : HasFDerivWithinAt F (D z) V z := by
    have hd := (hf (L z) hz).hasFDerivAt.comp z L.hasFDerivAt
    rw [stripConformalDerivative_complex (hconf (L z) hz)] at hd
    exact hd.hasFDerivWithinAt
  have hFinj : InjOn F V := fun x hx y hy h ↦ L.injective (hinj hx hy h)
  have hImage : F '' V = f '' U := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨L q, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨L.symm q, by simpa [V], by simp [F]⟩
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume hV hF hFinj g
  simp only [hImage, ContinuousLinearMap.det, D, det_complexMultiplier,
    abs_of_nonneg (Complex.normSq_nonneg _), smul_eq_mul] at h
  rw [h]
  exact Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    L.toHomeomorph.measurableEmbedding
    (fun q : ℝ × ℝ ↦ Complex.normSq (fderiv ℝ f q (1, 0)) * g (f q)) U

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (form : SmoothTwoForm I M)

private theorem planeAreaDensity_comp_conformal {f : ℝ × ℝ → ℂ} {u : ℂ → M}
    {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q)
    (hconf : fderiv ℝ f q (0, 1) = Complex.I * fderiv ℝ f q (1, 0))
    (hu : MDifferentiableAt C I u (f q)) :
    planeAreaDensity form.val (u ∘ f) q =
      Complex.normSq (fderiv ℝ f q (1, 0)) * NativeCompactness.areaDensity form u (f q) := by
  let D := fderiv ℝ f q
  let B : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
    (form.val (u (f q))).compContinuousLinearMap (mfderiv C I u (f q))
  let A := complexMultiplier (D (1, 0))
  have hA : D.comp Complex.equivRealProdCLM.toContinuousLinearMap = A :=
    stripConformalDerivative_complex hconf
  have h₀ : A 1 = D (1, 0) := by
    rw [← hA]
    simp
  have h₁ : A Complex.I = D (0, 1) := by
    rw [← hA]
    simp
  have hB := B.compContinuousLinearMap_apply_basis Complex.basisOneI A
  have hvec : (fun j ↦ A (Complex.basisOneI j)) = ![A 1, A Complex.I] := by
    funext j
    fin_cases j <;> simp [Complex.coe_basisOneI]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    show A.toLinearMap.det = Complex.normSq (D (1, 0)) from det_complexMultiplier _] at hB
  change B (fun j ↦ A (Complex.basisOneI j)) = _ at hB
  rw [hvec, h₀, h₁] at hB
  rw [planeAreaDensity, mfderiv_comp q hu hf.mdifferentiableAt, mfderiv_eq_fderiv]
  change form.val (u (f q))
    ![mfderiv C I u (f q) (D (1, 0)), mfderiv C I u (f q) (D (0, 1))] = _
  rw [NativeCompactness.areaDensity, SmoothBundleForm.eval₂_apply]
  have hPair (v w : ℂ) : B ![v, w] =
      form.val (u (f q)) ![mfderiv C I u (f q) v, mfderiv C I u (f q) w] := by
    change form.val (u (f q)) ((mfderiv C I u (f q)) ∘ ![v, w]) = _
    apply congrArg (form.val (u (f q)))
    funext j
    fin_cases j <;> rfl
  rw [← hPair (D (1, 0)) (D (0, 1)), ← hPair (1 : ℂ) Complex.I]
  simpa only [Complex.coe_basisOneI] using hB

variable {n : ℕ} {d : PolygonDomain n} {i : Fin (n + 1)}

/-- Integrability on a tail is unchanged by reading the actual conformal chart. -/
theorem integrableOn_areaDensity_end_iff (e : StripLikeEnd d i)
    {u : ℂ → M} (hu : ContMDiffOn C I ∞ u d.surface)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsub : U ⊆ interior (endHalfStrip (decide (i = 0)))) :
    IntegrableOn (NativeCompactness.areaDensity form u) (e.toFun '' U) ↔
      IntegrableOn (planeAreaDensity form.val (u ∘ e.toFun)) U := by
  have hf (q : ℝ × ℝ) (hq : q ∈ U) : DifferentiableAt ℝ e.toFun q :=
    (e.smooth.contDiffAt (mem_interior_iff_mem_nhds.mp (hsub hq))).differentiableAt (by simp)
  have hconf (q : ℝ × ℝ) (hq : q ∈ U) := e.conformal q (hsub hq)
  have hEq : EqOn (planeAreaDensity form.val (u ∘ e.toFun))
      (fun q ↦ Complex.normSq (fderiv ℝ e.toFun q (1, 0)) *
        NativeCompactness.areaDensity form u (e.toFun q)) U := by
    intro q hq
    have he := e.mapsTo_interior q (hsub hq)
    have hnhds := (isOpen_ball.mem_nhds he : Floer.openDisc ∈ 𝓝 (e.toFun q))
    exact planeAreaDensity_comp_conformal form (hf q hq) (hconf q hq)
      ((hu.mono (DiscBoundaryExpansion.openDisc_subset_surface d)).contMDiffAt hnhds |>.mdifferentiableAt
        (by simp))
  have hInj := e.inj.mono (hsub.trans interior_subset)
  exact (integrableOn_stripConformal_iff hU hf hconf hInj _).trans
    ⟨fun h ↦ h.congr_fun hEq.symm hU.measurableSet,
      fun h ↦ h.congr_fun hEq hU.measurableSet⟩

/-- The area integral on a physical tail equals its integral in the original strip coordinates. -/
theorem integral_areaDensity_end (e : StripLikeEnd d i)
    {u : ℂ → M} (hu : ContMDiffOn C I ∞ u d.surface)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsub : U ⊆ interior (endHalfStrip (decide (i = 0)))) :
    (∫ z in e.toFun '' U, NativeCompactness.areaDensity form u z) =
      ∫ q in U, planeAreaDensity form.val (u ∘ e.toFun) q := by
  have hf (q : ℝ × ℝ) (hq : q ∈ U) : DifferentiableAt ℝ e.toFun q :=
    (e.smooth.contDiffAt (mem_interior_iff_mem_nhds.mp (hsub hq))).differentiableAt (by simp)
  have hconf (q : ℝ × ℝ) (hq : q ∈ U) := e.conformal q (hsub hq)
  rw [integral_stripConformal_pullback hU hf hconf (e.inj.mono (hsub.trans interior_subset))]
  refine setIntegral_congr_fun hU.measurableSet fun q hq ↦ ?_
  have he := e.mapsTo_interior q (hsub hq)
  exact (planeAreaDensity_comp_conformal form (hf q hq) (hconf q hq)
    (((hu.mono (DiscBoundaryExpansion.openDisc_subset_surface d)).contMDiffAt
      (isOpen_ball.mem_nhds he)).mdifferentiableAt (by simp))).symm

/-- On a compact core the within derivative gives a continuous density up to the boundary. -/
theorem integrableOn_areaDensity_compactCore {u : ℂ → M} {K : Set ℂ}
    (hu : ContMDiffOn C I ∞ u d.surface) (hK : IsCompact K) (hKs : K ⊆ d.surface) :
    IntegrableOn (NativeCompactness.areaDensity form u) (K ∩ openDisc) := by
  have hc := (StableExtraction.continuousOn_boundaryAreaDensity form d.uniqueDiffOn_surface
    (hu.of_le (by simp))).mono hKs
  apply ((hc.integrableOn_compact hK).mono_set inter_subset_left).congr_fun
  · intro z hz
    have hD : mfderivWithin C I u d.surface z = mfderiv C I u z :=
      mfderivWithin_eq_mfderiv (d.uniqueDiffOn_surface _ (hKs hz.1)).uniqueMDiffWithinAt
        (((hu.mono (DiscBoundaryExpansion.openDisc_subset_surface d)).contMDiffAt
          (isOpen_ball.mem_nhds hz.2)).mdifferentiableAt (by simp))
    rw [boundaryAreaDensity, NativeCompactness.areaDensity, hD]
  · exact hK.isClosed.measurableSet.inter isOpen_ball.measurableSet

end JainFirst.Unconditional.Extraction.EnergyArea
