module
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.Fintype.BigOperators

/-! The four disjoint types of ends, with the original input-column convention. -/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.MovingTotalHomotopy

set_option autoImplicit false

variable {A B R : Type} [CommRing R]

/-- Row is the negative longitudinal end, column the positive end. -/
def count (C : A → B → Type) [∀ i o, Fintype (C i o)]
    (w : ∀ {i o}, C i o → R) : Matrix B A R := fun o i ↦ ∑ z : C i o, w z

variable (D : A → A → Type) (F : A → B → Type) (G : B → A → Type) (H : A → A → Type)

/-- The variables are complete chords. Only the identity end requires their equality. -/
abbrev Ends (i o : A) :=
  PLift (o = i) ⊕ (Σ g : B, G g o × F i g) ⊕
    (Σ z : A, H i z × D z o) ⊕ (Σ z : A, H z o × D i z)

variable (wd : ∀ {i o}, D i o → R) (wf : ∀ {i o}, F i o → R)
  (wg : ∀ {i o}, G i o → R) (wh : ∀ {i o}, H i o → R)

def endWeight (i o : A) : Ends D F G H i o → R
  | .inl _ => 1
  | .inr (.inl ⟨_,u,v⟩) => wg u * wf v
  | .inr (.inr (.inl ⟨_,h,d⟩)) => wd d * wh h
  | .inr (.inr (.inr ⟨_,h,d⟩)) => wh h * wd d

variable [Fintype A] [DecidableEq A] [Fintype B]
  [∀ i o, Fintype (D i o)] [∀ i o, Fintype (F i o)]
  [∀ i o, Fintype (G i o)] [∀ i o, Fintype (H i o)]

theorem sum_ends (i o : A) :
    (∑ e : Ends D F G H i o, endWeight D F G H wd wf wg wh i o e) =
      (1 : Matrix A A R) o i + ((count G wg * count F wf) o i +
        ((count D wd * count H wh) o i + (count H wh * count D wd) o i)) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type, endWeight,
    Matrix.mul_apply, count]
  congr 1
  · rw [Matrix.one_apply]
    by_cases h : o = i
    · subst o
      simp
    · let : IsEmpty (PLift (o = i)) := ⟨fun z ↦ h z.down⟩
      simp [h]
  congr 1
  · simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
  congr 1
  · simp only [Finset.mul_sum, Finset.sum_mul]
  · simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]

theorem homotopy_of_end_sum [CharP R 2]
    (hs : ∀ i o, ∑ e : Ends D F G H i o, endWeight D F G H wd wf wg wh i o e = 0)
    (x : A → R) :
    x = (count G wg).mulVecLin ((count F wf).mulVecLin x) +
      ((count D wd).mulVecLin ((count H wh).mulVecLin x) +
       (count H wh).mulVecLin ((count D wd).mulVecLin x)) := by
  have he : (1 : Matrix A A R) = count G wg * count F wf +
      (count D wd * count H wh + count H wh * count D wd) := by
    ext o i
    rw [Matrix.add_apply, Matrix.add_apply]
    exact CharTwo.add_eq_zero.mp ((sum_ends D F G H wd wf wg wh i o).symm.trans (hs i o))
  have h := congrArg (fun M : Matrix A A R ↦ M.mulVec x) he
  simpa only [Matrix.one_mulVec, Matrix.add_mulVec, Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec] using h

end JainFirst.Unconditional.MovingTotalHomotopy
