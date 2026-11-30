module

public import JainFirst.Native.BlockF2CompatibleHilbertFibre
import all JainFirst.Native.BlockF2CompatibleHilbertFibre
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
public import TauCeti.Geometry.Symplectic.Finrank

/-! A compatible finite fibre is identified with the genuine complex Euclidean model. -/

public noncomputable section

open Complex Module TauCeti
open scoped RealInnerProductSpace

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : AlmostComplexStructure V}

/-- The same bounded finite-dimensional change of fibre intertwines the actual complex
structure and represents the actual symplectic form by the imaginary Hermitian pairing. -/
theorem exists_compatible_euclidean_complex_equiv (h : ω.Compatible J)
    {n : ℕ} (hn : finrank ℝ V = 2 * n) :
    ∃ e : V ≃L[ℝ] EuclideanSpace ℂ (Fin n),
      (∀ v, e (J v) = Complex.I • e v) ∧
      (∀ v w, (inner ℂ (e v) (e w)).im = ω v w) := by
  let H := CompatibleHilbertFibre V ω J h
  let C := CompatibleHilbertFibre.toHilbert h
  let σ := CompatibleHilbertFibre.symplecticForm h
  let K := CompatibleHilbertFibre.complexStructure h
  have hσ : σ.Compatible K := h.transport (CompatibleHilbertFibre.linearEquiv h)
  have hMetric (v w : H) : ⟪v, w⟫ = σ v (K w) :=
    CompatibleHilbertFibre.inner_eq_symplecticForm h v w
  have hOrth (v w : H) : ⟪K v, K w⟫ = ⟪v, w⟫ := by
    rw [hMetric, hMetric]
    exact hσ.invariant_apply v (K w)
  have hNorm (v : H) : ‖K v‖ = ‖v‖ := K.norm_apply hOrth v
  let : InnerProductSpace ℂ H := K.complexInnerProductSpace hNorm
  let := K.complexInnerProductSpace_isScalarTower hNorm
  have : FiniteDimensional ℂ H := .of_restrictScalars_finite ℝ ℂ H
  have hRC : finrank ℝ H = 2 * finrank ℂ H := finrank_real_eq_two_mul_finrank_complex
  have hRH : finrank ℝ H = 2 * n := C.toLinearEquiv.finrank_eq.symm.trans hn
  have hCH : finrank ℂ H = n := by omega
  let b : OrthonormalBasis (Fin n) ℂ H :=
    (stdOrthonormalBasis ℂ H).reindex (finCongr hCH)
  let e : H ≃L[ℝ] EuclideanSpace ℂ (Fin n) :=
    (b.repr.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv
  have hC (v : V) : C (J v) = K (C v) := by
    change CompatibleHilbertFibre.linearEquiv h (J v) =
      (J.transport (CompatibleHilbertFibre.linearEquiv h)) (CompatibleHilbertFibre.linearEquiv h v)
    rw [AlmostComplexStructure.transport_apply, LinearEquiv.symm_apply_apply]
  have hForm (v w : V) : σ (C v) (C w) = ω v w := by
    change (ω.transport (CompatibleHilbertFibre.linearEquiv h))
      (CompatibleHilbertFibre.linearEquiv h v) (CompatibleHilbertFibre.linearEquiv h w) = _
    rw [SymplecticForm.transport_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  have hSmul (v : H) : Complex.I • v = K v := by
    rw [K.complexInnerProductSpace_smul_def hNorm, Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_add]
  refine ⟨C.trans e, ?_, ?_⟩
  · intro v
    change b.repr (C (J v)) = Complex.I • b.repr (C v)
    rw [hC, ← hSmul, map_smul]
  · intro v w
    change (inner ℂ (b.repr (C v)) (b.repr (C w))).im = ω v w
    rw [b.repr.inner_map_map, K.complexInnerProductSpace_inner hNorm,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_add, hMetric,
      hσ.invariant_apply, hForm]

end JainFirst.Native.StripAnalysis

