module

public import JainFirst.Native.StripAnalysis.StripEigenmodeWeightGap
public import JainFirst.Native.StripAnalysis.StripUnitaryBoundaryIndex
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The true transverse modes in a simultaneous diagonal boundary pair. -/

public noncomputable section

open Complex Function Matrix Set
open scoped ContDiff ENNReal

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

local notation "Vec" n => (Fin n → ℂ)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A mode of the actual diagonal angle pair is supported in its exact coordinate line. -/
def stripDiagonalEndMode {n : ℕ} (q : Fin n → ℝ) (i : Fin n) (k : ℤ) (t : ℝ) : Vec n :=
  Pi.single i (scalarStripAngleVector ((scalarStripModeRate k + q i) * t))

theorem contDiff_stripDiagonalEndMode {n : ℕ} (q : Fin n → ℝ) (i : Fin n) (k : ℤ) :
    ContDiff ℝ ∞ (stripDiagonalEndMode q i k) := by
  exact (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ ℂ) i).contDiff.comp
    (contDiff_scalarStripAngleVector.comp (contDiff_const.mul contDiff_id))

theorem stripDiagonalEndMode_ne_zero {n : ℕ}
    (q : Fin n → ℝ) (i : Fin n) (k : ℤ) (t : ℝ) : stripDiagonalEndMode q i k t ≠ 0 := by
  intro h
  have h' := congrFun h i
  simp only [stripDiagonalEndMode, Pi.single_eq_same, Pi.zero_apply] at h'
  exact Complex.exp_ne_zero _ h'

/-- Applying the genuine constant transverse principal part gives the signed mode rate. -/
theorem stripDiagonalEndMode_eigen {n : ℕ}
    (q : Fin n → ℝ) (i : Fin n) (k : ℤ) (t : ℝ) :
    scalarStripDiagonalPrincipal (deriv (stripDiagonalEndMode q i k) t) =
      (scalarStripModeRate k + q i) • stripDiagonalEndMode q i k t := by
  let μ := scalarStripModeRate k + q i
  let f (s : ℝ) := scalarStripAngleVector (μ * s)
  have hf : HasDerivAt f (f t * ((-μ : ℝ) * Complex.I)) t := by
    have hμ : HasDerivAt (fun s : ℝ ↦ -μ * s) (-μ) t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-μ)
    have h := ((hμ.ofReal_comp).mul_const Complex.I).cexp
    simpa only [f, scalarStripAngleVector, neg_mul, mul_neg, mul_comm] using h
  have hmode := ((ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ ℂ) i).hasFDerivAt).comp_hasDerivAt t hf
  have hD : deriv (stripDiagonalEndMode q i k) t = Pi.single i (f t * ((-μ : ℝ) * Complex.I)) :=
    hmode.deriv
  rw [hD, scalarStripDiagonalPrincipal_apply]
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Pi.smul_apply, smul_eq_mul, stripDiagonalEndMode, Pi.single_eq_same,
      Complex.real_smul, Complex.ofReal_neg]
    linear_combination -(μ : ℂ) * f t * Complex.I_mul_I
  · simp only [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, stripDiagonalEndMode]

/-- Both boundaries are exactly the real lower plane and the angle-rotated upper plane. -/
theorem stripDiagonalEndMode_boundary {n : ℕ}
    (q : Fin n → ℝ) (i : Fin n) (k : ℤ) :
    stripDiagonalEndMode q i k 0 ∈ stripRealProduct n ∧
      stripDiagonalEndMode q i k 1 ∈
        (stripRealProduct n).map
          (stripMatrixOperator (diagonal fun j ↦ scalarStripAngleVector (q j))).toLinearMap := by
  have hReal (a : ℝ) : (Pi.single i (a : ℂ)) ∈ stripRealProduct n := by
    apply Submodule.mem_pi.mpr
    intro j _
    exact mem_scalarStripRealLine.mpr (by by_cases hj : j = i <;> simp [hj])
  constructor
  · simpa [stripDiagonalEndMode, scalarStripAngleVector] using hReal 1
  · let a : ℝ := (-1 : ℝ) ^ (-k)
    refine ⟨Pi.single i (a : ℂ), hReal a, ?_⟩
    change stripMatrixOperator (diagonal fun j ↦ scalarStripAngleVector (q j))
      (Pi.single i (a : ℂ)) = stripDiagonalEndMode q i k 1
    rw [stripMatrixOperator_apply]
    funext j
    rw [Matrix.mulVec_diagonal]
    by_cases hj : j = i
    · subst j
      simp only [stripDiagonalEndMode, Pi.single_eq_same, mul_one]
      have hangle : scalarStripAngleVector (scalarStripModeRate k + q i) =
          scalarStripAngleVector (q i) * scalarStripMode k 1 := by
        unfold scalarStripAngleVector scalarStripMode
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hangle, scalarStripMode_one]
    · simp [stripDiagonalEndMode, Pi.single_eq_of_ne hj]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The original signed-weight invertibility interval bounds the rates of every diagonal
mode, after an exact linear identification of the original transverse boundary planes. -/
theorem le_abs_stripDiagonalEndMode_of_strip_invertible_weights
    {n : ℕ} (J : V →L[ℝ] V) (L U : Submodule ℝ V) {ε : ℝ}
    (hInv : ∀ η : ℝ, |η| < ε →
      (JainFirst.Native.Slice.Block.stripConstantPrincipal J η (fun b _ ↦ if b then U else L) 4).IsInvertible)
    (e : V ≃L[ℝ] (Vec n)) (hJ : ∀ v, e (J v) = scalarStripDiagonalPrincipal (e v))
    (q : Fin n → ℝ)
    (hL : L.map e.toLinearMap = stripRealProduct n)
    (hU : U.map e.toLinearMap =
      (stripRealProduct n).map (stripMatrixOperator (diagonal fun j ↦ scalarStripAngleVector (q j))).toLinearMap)
    (i : Fin n) (k : ℤ) : ε ≤ |scalarStripModeRate k + q i| := by
  let f := stripDiagonalEndMode q i k
  let v := e.symm ∘ f
  have hf : ContDiff ℝ ∞ f := contDiff_stripDiagonalEndMode q i k
  have hv : ContDiff ℝ ∞ v := e.symm.contDiff.comp hf
  have hTrace := stripDiagonalEndMode_boundary q i k
  have hPull (P : Submodule ℝ V) {w : Vec n} (hw : w ∈ P.map e.toLinearMap) : e.symm w ∈ P := by
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hw
    change e.symm (e x) ∈ P
    rwa [e.symm_apply_apply]
  have hvL : v 0 ∈ L := hPull L (hL.symm ▸ hTrace.1)
  have hvU : v 1 ∈ U := hPull U (hU.symm ▸ hTrace.2)
  have hNe : ∃ t ∈ Ioo (0 : ℝ) 1, v t ≠ 0 := by
    refine ⟨1 / 2, by norm_num, fun h ↦ stripDiagonalEndMode_ne_zero q i k (1 / 2) ?_⟩
    exact e.symm.injective (h.trans e.symm.map_zero.symm)
  refine le_abs_transverseEigenvalue_of_strip_invertible_weights J L U hInv v hv hvL hvU hNe ?_
  intro t _
  have hd : deriv v t = e.symm (deriv f t) :=
    (e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((hf.differentiable (by simp) t).hasDerivAt)).deriv
  apply e.injective
  rw [hJ, hd, e.apply_symm_apply, map_smul]
  change scalarStripDiagonalPrincipal (deriv f t) = (scalarStripModeRate k + q i) • e (e.symm (f t))
  rw [e.apply_symm_apply]
  exact stripDiagonalEndMode_eigen q i k t

end JainFirst.Native.StripAnalysis

