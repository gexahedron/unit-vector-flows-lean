module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryMorseMinimumMoves
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Algebra.Polynomial.Roots

/-! One nearby triple of projective Morse frames with every four distinct
rows independent. The choice uses the actual determinants of a polynomial
interpolation from the identity to three disjoint Vandermonde frames. -/

public noncomputable section

open Function Matrix Set Projectivization TauCeti Polynomial
open scoped BigOperators ContDiff Manifold LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryMorse

open MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev FrameRow := Fin 3 × Fin 4

local notation "V" => (Fin 4 → ℝ)

private def rowNode (r : FrameRow) : ℝ := ((4 * r.1.val + r.2.val : ℕ) : ℝ)

private theorem rowNode_injective : Injective rowNode := by
  intro r s h
  change ((4 * r.1.val + r.2.val : ℕ) : ℝ) = ((4 * s.1.val + s.2.val : ℕ) : ℝ) at h
  have hn : 4 * r.1.val + r.2.val = 4 * s.1.val + s.2.val := by exact_mod_cast h
  have hr := r.2.isLt
  have hs := s.2.isLt
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- At zero each row is from the identity frame. At one it is a row of
a Vandermonde matrix, with distinct nodes for all twelve rows. -/
def interpolatedRow (t : ℝ) (r : FrameRow) (k : Fin 4) : ℝ :=
  (1 - t) * (if r.2 = k then 1 else 0) + t * rowNode r ^ k.val

/-- The square matrix of any four distinct selected rows. -/
def rowMatrix (t : ℝ) (σ : Fin 4 ↪ FrameRow) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun j k ↦ interpolatedRow t (σ j) k

def IndependentFrames (t : ℝ) : Prop :=
  ∀ σ : Fin 4 ↪ FrameRow, (rowMatrix t σ).det ≠ 0

private def rowMatrixPolynomial (σ : Fin 4 ↪ FrameRow) :
    Matrix (Fin 4) (Fin 4) (Polynomial ℝ) :=
  Matrix.of fun j k ↦
    (1 - X) * C (if (σ j).2 = k then 1 else 0) + X * C (rowNode (σ j) ^ k.val)

private theorem eval_rowMatrixDet (σ : Fin 4 ↪ FrameRow) (t : ℝ) :
    (rowMatrixPolynomial σ).det.eval t = (rowMatrix t σ).det := by
  change (Polynomial.evalRingHom t) (rowMatrixPolynomial σ).det = _
  rw [RingHom.map_det]
  congr 1
  ext j k
  by_cases h : (σ j).2 = k <;>
    simp [rowMatrixPolynomial, rowMatrix, interpolatedRow, RingHom.mapMatrix, h]

private theorem rowMatrix_det_ne_zero_at_one (σ : Fin 4 ↪ FrameRow) :
    (rowMatrix 1 σ).det ≠ 0 := by
  have he : rowMatrix 1 σ = Matrix.vandermonde (rowNode ∘ σ) := by
    ext j k
    simp [rowMatrix, interpolatedRow, Matrix.vandermonde_apply]
  rw [he, Matrix.det_vandermonde_ne_zero_iff]
  exact rowNode_injective.comp σ.injective

/-- All the incidences use one triple. Any open restriction on the scale
containing zero still permits a positive choice of this triple. -/
theorem exists_independentFrames (ε : ℝ) (hε : 0 < ε) :
    ∃ t ∈ Ioo 0 ε, IndependentFrames t := by
  classical
  let p : Polynomial ℝ := ∏ σ : Fin 4 ↪ FrameRow, (rowMatrixPolynomial σ).det
  have hp (t : ℝ) : p.eval t = ∏ σ : Fin 4 ↪ FrameRow, (rowMatrix t σ).det := by
    simp only [p, Polynomial.eval_prod, eval_rowMatrixDet]
  have h1 : p.eval 1 ≠ 0 := by
    rw [hp]
    exact Finset.prod_ne_zero_iff.2 fun σ _ ↦ rowMatrix_det_ne_zero_at_one σ
  have hn : p ≠ 0 := by
    intro h
    exact h1 (by simp [h])
  obtain ⟨t, ht, hNot⟩ := (Set.Ioo_infinite hε).exists_notMem_finite
    (Polynomial.finite_setOfPred_isRoot hn)
  refine ⟨t, ht, fun σ ↦ ?_⟩
  have hp' : p.eval t ≠ 0 := hNot
  rw [hp, Finset.prod_ne_zero_iff] at hp'
  exact hp' σ (Finset.mem_univ σ)

/-- Label the four rows of a single model. -/
def modelRows (a : Fin 3) : Fin 4 ↪ FrameRow where
  toFun k := (a, k)
  inj' _ _ h := congrArg Prod.snd h

/-- The actual linear coordinate change for a square row selection. -/
def rowEquiv (t : ℝ) (h : IndependentFrames t) (σ : Fin 4 ↪ FrameRow) : V ≃ₗ[ℝ] V :=
  (rowMatrix t σ).toLinearEquiv (Pi.basisFun ℝ (Fin 4)) (isUnit_iff_ne_zero.2 (h σ))

theorem rowEquiv_apply (t : ℝ) (h : IndependentFrames t) (σ : Fin 4 ↪ FrameRow)
    (v : V) (j : Fin 4) :
    rowEquiv t h σ v j = ∑ k : Fin 4, interpolatedRow t (σ j) k * v k := by
  unfold rowEquiv
  rw [Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin', Matrix.toLin'_apply]
  rfl

/-- One set of actual smooth model coordinates on each selected Morse datum. -/
def frameModels (t : ℝ) (h : IndependentFrames t) (a : Fin 3) : ProjectiveDiffeomorph :=
  mapDiffeomorph (rowEquiv t h (modelRows a)) ∞

theorem rowEquiv_apply_eq_model (t : ℝ) (h : IndependentFrames t) (σ : Fin 4 ↪ FrameRow)
    (v : V) (j : Fin 4) :
    rowEquiv t h σ v j = rowEquiv t h (modelRows (σ j).1) v (σ j).2 := by
  rw [rowEquiv_apply, rowEquiv_apply]
  rfl

end JainFirst.PaperFaithful.Pearl2.OrdinaryMorse
