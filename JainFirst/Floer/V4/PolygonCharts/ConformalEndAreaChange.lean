module

public import JainFirst.Floer.V4.PolygonCharts.ConformalEndEnergy
import all Mathlib.Analysis.Complex.Basic

/-! The actual two-dimensional Jacobian on real strip coordinates. -/

public noncomputable section

open Complex Function MeasureTheory Set

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- A conformal real-strip derivative becomes complex scalar multiplication
after the standard measure-preserving real/complex identification. -/
theorem stripConformalDerivative_complex {D : (ℝ × ℝ) →L[ℝ] ℂ}
    (hD : D (0, 1) = Complex.I * D (1, 0)) :
    D.comp Complex.equivRealProdCLM.toContinuousLinearMap =
      ((D (1, 0) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) := by
  ext w
  change D (w.re, w.im) = D (1, 0) * w
  have hw : (w.re, w.im) = w.re • ((1, 0) : ℝ × ℝ) + w.im • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [hw, map_add, map_smul, map_smul, hD]
  calc
    w.re • D (1, 0) + w.im • (Complex.I * D (1, 0)) =
        D (1, 0) * ((w.re : ℂ) + (w.im : ℂ) * Complex.I) := by
      simp only [Complex.real_smul]
      ring
    _ = _ := congrArg (fun z : ℂ ↦ D (1, 0) * z) (Complex.re_add_im w)

/-- Original finite area in the complex source pulls back to the literal
Lebesgue measure on the real half-strip, with its exact conformal Jacobian. -/
theorem integrableOn_stripConformal_pullback {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f : ℝ × ℝ → ℂ} (hf : ∀ q ∈ U, DifferentiableAt ℝ f q)
    (hconf : ∀ q ∈ U, fderiv ℝ f q (0, 1) = Complex.I * fderiv ℝ f q (1, 0))
    (hinj : InjOn f U) {g : ℂ → ℝ} (hg : IntegrableOn g (f '' U)) :
    IntegrableOn (fun q ↦ Complex.normSq (fderiv ℝ f q (1, 0)) * g (f q)) U := by
  let L := Complex.equivRealProdCLM
  let V := L ⁻¹' U
  let F := f ∘ L
  have hV : MeasurableSet V := hU.measurableSet.preimage L.continuous.measurable
  have hF : ∀ z ∈ V, HasFDerivWithinAt F
      ((fderiv ℝ f (L z) (1, 0) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) V z := by
    intro z hz
    have hd := (hf (L z) hz).hasFDerivAt.comp z L.hasFDerivAt
    rw [stripConformalDerivative_complex (hconf (L z) hz)] at hd
    exact hd.hasFDerivWithinAt
  have hFinj : InjOn F V := fun x hx y hy h ↦ L.injective (hinj hx hy h)
  have hImage : F '' V = f '' U := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨L z, hz, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨L.symm q, ?_, ?_⟩
      · simpa only [V, mem_preimage, L.apply_symm_apply] using hq
      · simp only [F, Function.comp_apply, L.apply_symm_apply]
  have hI := integrableOn_complexConformal_pullback hV hF hFinj (hImage.symm ▸ hg)
  have hmp : MeasurePreserving L := Complex.volume_preserving_equiv_real_prod
  have hmeas : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  exact (hmp.integrableOn_comp_preimage hmeas).mp hI

end JainFirst.Floer
