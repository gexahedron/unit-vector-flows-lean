module
public import JainFirst.Unconditional.MovingTotalHomotopy.Ends

/-! The two possible breakings of a continuation of index one and the induced map on columns. -/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.MovingChainMaps

open JainFirst.Unconditional.MovingTotalHomotopy

set_option autoImplicit false

variable {A B R : Type} [CommRing R]
  (D : A → A → Type) (E : B → B → Type) (K : A → B → Type)

/-- The first kind breaks at the negative end and the second at the positive end. -/
abbrev Breaks (i : A) (o : B) :=
  (Σ z : B, K i z × E z o) ⊕ (Σ z : A, K z o × D i z)

variable (wd : ∀ {i o}, D i o → R) (we : ∀ {i o}, E i o → R) (wk : ∀ {i o}, K i o → R)

def weight (i : A) (o : B) : Breaks D E K i o → R
  | .inl ⟨_,u,v⟩ => we v * wk u
  | .inr ⟨_,u,v⟩ => wk u * wd v

variable [Fintype A] [Fintype B]
  [∀ i o, Fintype (D i o)] [∀ i o, Fintype (E i o)] [∀ i o, Fintype (K i o)]

theorem sum_breaks (i : A) (o : B) :
    (∑ e : Breaks D E K i o, weight D E K wd we wk i o e) =
      (count E we * count K wk) o i + (count K wk * count D wd) o i := by
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type, weight,
    Matrix.mul_apply, count]
  congr 1
  · simp only [Finset.mul_sum, Finset.sum_mul]
  · simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]

theorem chain_map_of_sum [CharP R 2]
    (hs : ∀ i o, ∑ e : Breaks D E K i o, weight D E K wd we wk i o e = 0)
    (x : A → R) :
    (count K wk).mulVecLin ((count D wd).mulVecLin x) =
      (count E we).mulVecLin ((count K wk).mulVecLin x) := by
  have he : count K wk * count D wd = count E we * count K wk := by
    ext o i
    exact (CharTwo.add_eq_zero.mp ((sum_breaks D E K wd we wk i o).symm.trans (hs i o))).symm
  have h := congrArg (fun M : Matrix B A R ↦ M.mulVec x) he
  simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using h

end JainFirst.Unconditional.MovingChainMaps
