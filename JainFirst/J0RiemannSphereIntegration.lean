/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Parametrization
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.Measure
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# Affine integration on the Riemann sphere

This is a focused backport from Tau Ceti's `Integration.RiemannSphere` to the pinned
Lean 4.36 library. The affine chart misses one null point, so integration of a top
form is the ordinary planar integral of its coefficient. The Fubini--Study form
has total integral one. These source statements are used for native sphere areas.
-/

public noncomputable section

open Set Filter MeasureTheory Module TauCeti
open scoped Manifold TauCeti.ComplexManifold

namespace OnePoint

attribute [local instance] Complex.finrank_real_complex_fact

/-- The affine inclusion has identity real derivative in the preferred sphere chart. -/
theorem hasMFDerivAt_coe (z : ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℂ → OnePoint ℂ) z
      (ContinuousLinearMap.id ℝ ℂ) := by
  refine ⟨continuous_coe.continuousAt, ?_⟩
  have h : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z ((↑) : ℂ → OnePoint ℂ) = id :=
    funext fun _ ↦ by simp [writtenInExtChartAt]
  rw [h]
  exact (hasFDerivAt_id _).hasFDerivWithinAt

private theorem orientationAt_reindex_complexManifoldOrientation_complex
    (h : 2 * finrank ℂ ℂ = 2) (x : OnePoint ℂ) :
    ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex (finCongr h)).orientationAt x =
      Complex.orientation := by
  rw [Manifold.Orientation.orientationAt_reindex,
    orientationAt_complexManifoldOrientation_eq_complexOrientation]
  exact reindex_complexOrientation_complex

/-- On the oriented basis `(1, i)` of `ℂ`, the Fubini–Study form at a finite point `z` takes the
value `ρ(z)` of the Fubini–Study density. -/
private theorem fubiniStudyForm_coe_basisOneI (z : ℂ) :
    fubiniStudyForm.val (z : OnePoint ℂ) Complex.basisOneI = fubiniStudyDensity z := by
  have hz := (SmoothBundleForm.eval₂_apply fubiniStudyForm (z : OnePoint ℂ) (1 : ℂ)
    Complex.I).symm.trans (eval₂_fubiniStudyForm_coe z 1 Complex.I)
  simp only [map_one, one_mul, Complex.I_im, mul_one] at hz
  refine (congrArg _ (funext fun i ↦ ?_)).trans hz
  fin_cases i <;> simp

/-- The inclusion `ℂ → OnePoint ℂ`, with the identity as derivative, parametrizes the sphere minus
the null set `{∞}` and is positively oriented for the complex orientation. So an integrable top
form `φ` has integrable coefficient `z ↦ φ z ![1, i]` on the plane, and its integral is the
integral of that coefficient. -/
private theorem integrable_and_integralTopForm_eq_integral {φ : RoughForm 𝓘(ℝ, ℂ) (OnePoint ℂ) ℝ 2}
    (hφ : IntegrableTopForm φ) :
    Integrable (fun z : ℂ ↦ φ (z : OnePoint ℂ) ![(1 : ℂ), Complex.I]) ∧
      integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) φ =
        ∫ z : ℂ, φ (z : OnePoint ℂ) ![(1 : ℂ), Complex.I] := by
  obtain ⟨l, hl⟩ := ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
    (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))).exists_lift
  have hrefl : (ContinuousLinearEquiv.refl ℝ ℂ).toLinearEquiv = LinearEquiv.refl ℝ ℂ :=
    LinearEquiv.ext fun _ ↦ rfl
  have h := integralTopForm_eq_oriented_parametrization l Complex.basisOneI φ hφ
    MeasurableSet.univ (Set.countable_singleton (∞ : OnePoint ℂ)).isNullSet
    (by rw [Set.image_univ, compl_infty]) coe_injective.injOn
    (fun _ ↦ ContinuousLinearEquiv.refl ℝ ℂ) (fun z _ ↦ hasMFDerivAt_coe z)
    (fun z _ ↦ by
      rw [← Manifold.Orientation.orientationAt_mk, hl,
        orientationAt_reindex_complexManifoldOrientation_complex]
      exact (congrArg (fun f ↦ Orientation.map (Fin 2) f Complex.basisOneI.orientation)
        hrefl).trans (by rw [Orientation.map_refl, Equiv.refl_apply, Complex.orientation]))
  rw [← hl]
  simp only [Measure.restrict_univ, Complex.addHaar_basisOneI, integrableOn_univ,
    Complex.coe_basisOneI] at h
  -- The identity of `ℂ` carries the basis `(1, i)` to the tangent vectors `![1, i]`. Here
  -- `ContinuousLinearEquiv.refl ℝ ℂ` is applied as a map into `TangentSpace 𝓘(ℝ, ℂ) z`, which is
  -- `ℂ` only by definition, so `simp` cannot use `ContinuousLinearEquiv.refl_apply` on it; `h` is
  -- the claim after that rewrite, which holds definitionally.
  exact h

/-- **Integrals over the Riemann sphere in the affine coordinate.** The coefficient
`z ↦ φ z ![1, i]` of an integrable top form `φ` on the Riemann sphere in the affine coordinate is
integrable over the plane. -/
theorem integrable_apply_coe {φ : RoughForm 𝓘(ℝ, ℂ) (OnePoint ℂ) ℝ 2}
    (hφ : IntegrableTopForm φ) :
    Integrable (fun z : ℂ ↦ φ (z : OnePoint ℂ) ![(1 : ℂ), Complex.I]) :=
  (integrable_and_integralTopForm_eq_integral hφ).1

/-- **Integrals over the Riemann sphere in the affine coordinate.** Over the Riemann sphere with
the canonical orientation of its complex structure, reindexed from `Fin (2 * finrank ℂ ℂ)` to
`Fin 2`, the integral of an integrable top form `φ` is the planar integral of its coefficient
`z ↦ φ z ![1, i]` in the affine coordinate. The point `∞` missed by the affine coordinate is a
null set. -/
theorem integralTopForm_eq_integral_apply_coe {φ : RoughForm 𝓘(ℝ, ℂ) (OnePoint ℂ) ℝ 2}
    (hφ : IntegrableTopForm φ) :
    integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) φ =
      ∫ z : ℂ, φ (z : OnePoint ℂ) ![(1 : ℂ), Complex.I] :=
  (integrable_and_integralTopForm_eq_integral hφ).2

/-- **The Fubini–Study form has total integral one.** Over the Riemann sphere with the canonical
orientation of its complex structure, reindexed from `Fin (2 * finrank ℂ ℂ)` to `Fin 2`, the
Fubini–Study form `ω_FS` integrates to `1`. -/
theorem integralTopForm_fubiniStudyForm :
    integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      fubiniStudyForm.val = 1 := by
  have hc : IsCompact (_root_.tsupport (α := ℂ [⋀^Fin 2]→L[ℝ] ℝ) fubiniStudyForm.val) :=
    isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _)
  rw [integralTopForm_eq_integral_apply_coe
    (fubiniStudyForm.isSmoothForm.integrableTopForm hc Complex.basisOneI)]
  -- On the basis `(1, i)` the form is the Fubini–Study density.
  refine (integral_congr_ae (ae_of_all _ fun z ↦ ?_)).trans integral_fubiniStudyDensity
  have h := fubiniStudyForm_coe_basisOneI z
  rw [Complex.coe_basisOneI] at h
  exact h


end OnePoint
