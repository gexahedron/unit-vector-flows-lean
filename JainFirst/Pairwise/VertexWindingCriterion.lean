module

public import JainFirst.Pairwise.VertexCounts
public import JainFirst.Pairwise.WindingDeformation

/-! The four-generator cancellation criterion with the ordinary
Laurent-valued curved-square identity as input. The marked commutation
identity is derived by first-order specialization. The reversal input is
only the scalar relation actually used by the cancellation argument. -/

@[expose] public noncomputable section

open scoped BigOperators LaurentPolynomial

namespace JainFirst.Pairwise.VertexStrips

open ReversalCancellation WindingDeformation
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [CharP K 2] {f : Fin 3 → Kˣ}
  (S : VertexStrips f)

/-- The same finite strips, with one Laurent monomial recording their
integral winding. No additional moduli type is introduced. -/
def windingMatrix (n : ∀ {x y}, S.Strip x y → ℤ) :
    Matrix (Fin 4) (Fin 4) K[T;T⁻¹] := fun y x ↦
  windingCount (fun u : S.Strip x y ↦ (stripWeight f (S.exponent u) : K)) n

omit [CharP K 2] in
/-- Monodromy one recovers the original finite weighted matrix. -/
theorem constant_windingMatrix (n : ∀ {x y}, S.Strip x y → ℤ) :
    constantMatrix (S.windingMatrix n)=S.count := by
  apply Matrix.ext
  intro i j
  exact firstJet_windingCount_fst _ _

/-- The first-order coefficient is the original odd-winding matrix. -/
theorem linear_windingMatrix (n : ∀ {x y}, S.Strip x y → ℤ)
    (hn : ∀ {x y} (u : S.Strip x y), S.mark u=decide ((n u : ZMod 2)=1)) :
    linearMatrix (S.windingMatrix n)=S.odd := by
  apply Matrix.ext
  intro i j
  change (firstJet (windingCount
    (fun u : S.Strip j i ↦ (stripWeight f (S.exponent u) : K)) n)).snd=_
  rw [firstJet_windingCount_odd]
  simp only [odd,ParityMarkedCounts.oddPart,hn]

omit [CharP K 2] in
/-- The diagonal gauge of the reversed count gives the scalar relation (38)
by taking the coordinate from the positive maximum to the negative maximum. -/
theorem scalar_reversal_of_diagonal_gauge
    (ePos eNeg s₁ s₂ s₃ s₄ : K)
    (hshape : S.count = differential ePos eNeg s₁ s₂ s₃ s₄)
    (g : Fin 4 → Kˣ)
    (hgauge : S.count * Matrix.diagonal (fun i ↦ (g i : K)) =
      Matrix.diagonal (fun i ↦ (g i : K)) * reversal S.count) :
    (g 0 : K) * s₂ = (g 2 : K) * s₃ := by
  rw [hshape] at hgauge
  refine relation_of_reversal_continuation ePos eNeg s₁ s₂ s₃ s₄ (g 0) (g 2) _ ?_ ?_ hgauge
  · intro i
    by_cases hi : i = 0 <;> simp [hi]
  · intro i
    by_cases hi : i = 2 <;> simp [hi]

/-- The vertex differential vanishes from the ordinary deformed square,
the two local nonzero odd counts, and the scalar reversal relation. Neither
a marked compactification identity nor a continuation matrix is an input. -/
theorem count_zero_of_winding_curvature
    (n : ∀ {x y}, S.Strip x y → ℤ)
    (hn : ∀ {x y} (u : S.Strip x y), S.mark u=decide ((n u : ZMod 2)=1))
    (W : K[T;T⁻¹]) (hW : firstJet W=0)
    (ePos eNeg s₁ s₂ s₃ s₄ : K)
    (hshape : S.count=differential ePos eNeg s₁ s₂ s₃ s₄)
    (hcurve : S.windingMatrix n*S.windingMatrix n=
      Matrix.scalar (Fin 4) W)
    (cPos cNeg : Kˣ) (hrev : (cPos : K)*s₂=(cNeg : K)*s₃)
    (hPos : S.odd 1 0 ≠ 0) (hNeg : S.odd 3 2 ≠ 0) : S.count=0 := by
  have h := square_and_commute_of_curved_square (S.windingMatrix n) W hW hcurve
  rw [S.constant_windingMatrix n,S.linear_windingMatrix n hn] at h
  rw [hshape] at h ⊢
  exact differential_eq_zero ePos eNeg s₁ s₂ s₃ s₄ cPos cNeg S.odd
    h.1 h.2 hrev cPos.ne_zero cNeg.ne_zero hPos hNeg

end JainFirst.Pairwise.VertexStrips
