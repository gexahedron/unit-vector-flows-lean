module

public import JainFirst.PaperFaithful.Pearl2.DiagonalFieldChain
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveField
import all JainFirst.PaperFaithful.Pearl2.DiagonalProjectiveRates
import all JainFirst.PaperFaithful.Pearl2.DiagonalProjectiveFlow

/-! Exact coordinate derivatives of the specified field and its diagonal region. -/

public noncomputable section

open Function Matrix Projectivization Set TauCeti
open scoped ContDiff LinearAlgebra.Projectivization Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)

private theorem frozen_affine_hasDerivAt (k : Fin 4) (q : ProjectiveTrine) :
    HasDerivAt (fun t : ℝ ↦ affineChart k (frozenRateAction t q))
      (fun j ↦ (projectiveRate q k - projectiveRate q (k.succAbove j)) * affineChart k q j) 0 := by
  refine hasDerivAt_pi.2 fun j ↦ ?_
  let c := projectiveRate q k - projectiveRate q (k.succAbove j)
  have he := ((hasDerivAt_id (0 : ℝ)).const_mul c).exp
  have h := he.mul_const (affineChart k q j)
  have heq : (fun t : ℝ ↦ affineChart k (frozenRateAction t q) j) =
      fun t ↦ Real.exp (c * t) * affineChart k q j :=
    funext fun t ↦ frozenRateAction_chart k t q j
  rw [heq]
  simpa [c] using h

theorem adaptiveField_affine (k : Fin 4) (q : ProjectiveTrine) (hq : q ∈ affineOpen k) :
    mfderiv 𝕀 𝕀 (affineChart k) q (adaptiveField q) =
      fun j ↦ (projectiveRate q k - projectiveRate q (k.succAbove j)) * affineChart k q j := by
  have hChart : MDifferentiableAt 𝕀 𝕀 (affineChart k) q :=
    ((contMDiffOn_affineChart k ∞).contMDiffAt
      ((isOpen_affineOpen k).mem_nhds hq)).mdifferentiableAt (by simp)
  rw [← adaptiveField_chain_at_zero hChart, mfderiv_eq_fderiv,
    (frozen_affine_hasDerivAt k q).hasFDerivAt.fderiv]
  simp [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_symm_apply]

/-- At any point away from every patch, the whole frozen action there
is precisely the actual diagonal action. -/
theorem frozenRateAction_eq_diagonal {q : ProjectiveTrine}
    (hq : ∀ i, projectiveMass q i ≤ 100 / 101) (t : ℝ) :
    frozenRateAction t q = diagonalFlow t q := by
  induction q using Projectivization.ind with
  | h v hv =>
    change frozenRateAction t (Projectivization.mk ℝ v hv) =
      diagonalAction t (Projectivization.mk ℝ v hv)
    rw [frozenRateAction_mk, diagonalAction_mk, mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    ext j
    simp [rateLinearMap, diagonalMap, projectiveRate_outside _ hq]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse
