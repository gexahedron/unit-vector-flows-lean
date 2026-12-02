module

public import JainFirst.Pairwise.VertexWindingCriterion

/-!
# Vertex cancellation through ordinary continuation

Reversal may change the almost-complex datum. An ordinary continuation map
between the two complexes suffices, provided it fixes the two maximum
generators. The remaining columns are unrestricted. Combining continuation
with the endpoint weight gauge gives the scalar relation used by the vertex
cancellation argument.
-/

@[expose] public noncomputable section

open scoped BigOperators LaurentPolynomial

namespace JainFirst.Pairwise.ReversalCancellation

variable {R : Type*} [CommRing R]

/-- Only the maximum-to-opposite-maximum entry of the chain-map identity
is used in the reversal relation. -/
theorem relation_of_reversal_continuation_entry
    (ePos eNeg s₁ s₂ s₃ s₄ cPos cNeg : R)
    (F : Matrix (Fin 4) (Fin 4) R)
    (hPos : ∀ i, F i 0 = if i = 0 then cPos else 0)
    (hNeg : ∀ i, F i 2 = if i = 2 then cNeg else 0)
    (hentry : (differential ePos eNeg s₁ s₂ s₃ s₄ * F) 2 0 =
      (F * reversal (differential ePos eNeg s₁ s₂ s₃ s₄)) 2 0) :
    cPos * s₂ = cNeg * s₃ := by
  rw [reversal_differential] at hentry
  simpa [differential, Matrix.mul_apply, Fin.sum_univ_succ, hPos, hNeg, mul_comm]
    using hentry

/-- Composing a chain map with the endpoint gauge gives a comparison with
the transpose-and-relabel reversal of the original differential. -/
theorem ordinaryContinuation_comp_gauge
    (D Dρ C : Matrix (Fin 4) (Fin 4) R) (g : Fin 4 → Rˣ)
    (hC : D * C = C * Dρ)
    (hG : Dρ * Matrix.diagonal (fun i ↦ (g i : R)) =
      Matrix.diagonal (fun i ↦ (g i : R)) * reversal D) :
    D * (C * Matrix.diagonal (fun i ↦ (g i : R))) =
      (C * Matrix.diagonal (fun i ↦ (g i : R))) * reversal D := by
  rw [← Matrix.mul_assoc, hC, Matrix.mul_assoc, hG, ← Matrix.mul_assoc]

/-- A fixed maximum column becomes its endpoint gauge unit after composition.
No assertion is made about the other columns. -/
theorem ordinaryContinuation_comp_gauge_column
    (C : Matrix (Fin 4) (Fin 4) R) (g : Fin 4 → Rˣ) (j : Fin 4)
    (hj : ∀ i, C i j = if i = j then 1 else 0) :
    ∀ i, (C * Matrix.diagonal (fun i ↦ (g i : R))) i j =
      if i = j then (g j : R) else 0 := by
  intro i
  rw [Matrix.mul_diagonal, hj]
  by_cases h : i = j <;> simp [h]

/-- Ordinary continuation between distinct data supplies the reversal relation.
Only its two maximum columns need to be identified. -/
theorem relation_of_ordinaryContinuation_and_gauge
    (ePos eNeg s₁ s₂ s₃ s₄ : R)
    (Dρ C : Matrix (Fin 4) (Fin 4) R) (g : Fin 4 → Rˣ)
    (hPos : ∀ i, C i 0 = if i = 0 then 1 else 0)
    (hNeg : ∀ i, C i 2 = if i = 2 then 1 else 0)
    (hC : differential ePos eNeg s₁ s₂ s₃ s₄ * C = C * Dρ)
    (hG : Dρ * Matrix.diagonal (fun i ↦ (g i : R)) =
      Matrix.diagonal (fun i ↦ (g i : R)) *
        reversal (differential ePos eNeg s₁ s₂ s₃ s₄)) :
    (g 0 : R) * s₂ = (g 2 : R) * s₃ :=
  relation_of_reversal_continuation ePos eNeg s₁ s₂ s₃ s₄ (g 0) (g 2)
    (C * Matrix.diagonal (fun i ↦ (g i : R)))
    (ordinaryContinuation_comp_gauge_column C g 0 hPos)
    (ordinaryContinuation_comp_gauge_column C g 2 hNeg)
    (ordinaryContinuation_comp_gauge _ Dρ C g hC hG)

/-- A single entry of the ordinary chain-map identity suffices after the
endpoint gauge. The other entries of that identity are not assumed. -/
theorem relation_of_ordinaryContinuation_entry_and_gauge
    (ePos eNeg s₁ s₂ s₃ s₄ : R)
    (Dρ C : Matrix (Fin 4) (Fin 4) R) (g : Fin 4 → Rˣ)
    (hPos : ∀ i, C i 0 = if i = 0 then 1 else 0)
    (hNeg : ∀ i, C i 2 = if i = 2 then 1 else 0)
    (hentry : (differential ePos eNeg s₁ s₂ s₃ s₄ * C) 2 0 = (C * Dρ) 2 0)
    (hG : Dρ * Matrix.diagonal (fun i ↦ (g i : R)) =
      Matrix.diagonal (fun i ↦ (g i : R)) *
        reversal (differential ePos eNeg s₁ s₂ s₃ s₄)) :
    (g 0 : R) * s₂ = (g 2 : R) * s₃ := by
  apply relation_of_reversal_continuation_entry ePos eNeg s₁ s₂ s₃ s₄ (g 0) (g 2)
    (C * Matrix.diagonal (fun i ↦ (g i : R)))
    (ordinaryContinuation_comp_gauge_column C g 0 hPos)
    (ordinaryContinuation_comp_gauge_column C g 2 hNeg)
  calc
    _ = ((differential ePos eNeg s₁ s₂ s₃ s₄ * C) *
        Matrix.diagonal (fun i ↦ (g i : R))) 2 0 := by rw [Matrix.mul_assoc]
    _ = ((C * Dρ) * Matrix.diagonal (fun i ↦ (g i : R))) 2 0 := by
      simp only [Matrix.mul_diagonal]
      rw [hentry]
    _ = _ := by rw [Matrix.mul_assoc, hG, ← Matrix.mul_assoc]

end JainFirst.Pairwise.ReversalCancellation

namespace JainFirst.Pairwise.VertexStrips

open ReversalCancellation WindingDeformation

variable {K : Type} [Field K] [CharP K 2] {f : Fin 3 → Kˣ}
  (S : VertexStrips f)

/-- The selected chain-map entry, the ordinary Laurent curvature identity,
and the two local winding coefficients imply vertex cancellation. -/
theorem count_zero_of_winding_curvature_and_selectedContinuation
    (n : ∀ {x y}, S.Strip x y → ℤ)
    (hn : ∀ {x y} (u : S.Strip x y), S.mark u = decide ((n u : ZMod 2) = 1))
    (W : K[T;T⁻¹]) (hW : firstJet W = 0)
    (ePos eNeg s₁ s₂ s₃ s₄ : K)
    (hshape : S.count = differential ePos eNeg s₁ s₂ s₃ s₄)
    (hcurve : S.windingMatrix n * S.windingMatrix n = Matrix.scalar (Fin 4) W)
    (Dρ C : Matrix (Fin 4) (Fin 4) K) (g : Fin 4 → Kˣ)
    (hPos : ∀ i, C i 0 = if i = 0 then 1 else 0)
    (hNeg : ∀ i, C i 2 = if i = 2 then 1 else 0)
    (hentry : (S.count * C) 2 0 = (C * Dρ) 2 0)
    (hG : Dρ * Matrix.diagonal (fun i ↦ (g i : K)) =
      Matrix.diagonal (fun i ↦ (g i : K)) * reversal S.count)
    (hmarkedPos : S.odd 1 0 ≠ 0) (hmarkedNeg : S.odd 3 2 ≠ 0) :
    S.count = 0 := by
  have hrev : (g 0 : K) * s₂ = (g 2 : K) * s₃ := by
    apply relation_of_ordinaryContinuation_entry_and_gauge ePos eNeg s₁ s₂ s₃ s₄
      Dρ C g hPos hNeg
    · simpa only [hshape] using hentry
    · simpa only [hshape] using hG
  exact S.count_zero_of_winding_curvature n hn W hW ePos eNeg s₁ s₂ s₃ s₄
    hshape hcurve (g 0) (g 2) hrev hmarkedPos hmarkedNeg

/-- The winding-curvature criterion requires ordinary continuation between
the two data related by reversal, not a regular invariant datum or an
identification of their differentials. -/
theorem count_zero_of_winding_curvature_and_ordinaryContinuation
    (n : ∀ {x y}, S.Strip x y → ℤ)
    (hn : ∀ {x y} (u : S.Strip x y), S.mark u = decide ((n u : ZMod 2) = 1))
    (W : K[T;T⁻¹]) (hW : firstJet W = 0)
    (ePos eNeg s₁ s₂ s₃ s₄ : K)
    (hshape : S.count = differential ePos eNeg s₁ s₂ s₃ s₄)
    (hcurve : S.windingMatrix n * S.windingMatrix n = Matrix.scalar (Fin 4) W)
    (Dρ C : Matrix (Fin 4) (Fin 4) K) (g : Fin 4 → Kˣ)
    (hPos : ∀ i, C i 0 = if i = 0 then 1 else 0)
    (hNeg : ∀ i, C i 2 = if i = 2 then 1 else 0)
    (hC : S.count * C = C * Dρ)
    (hG : Dρ * Matrix.diagonal (fun i ↦ (g i : K)) =
      Matrix.diagonal (fun i ↦ (g i : K)) * reversal S.count)
    (hmarkedPos : S.odd 1 0 ≠ 0) (hmarkedNeg : S.odd 3 2 ≠ 0) :
    S.count = 0 := by
  have hrev : (g 0 : K) * s₂ = (g 2 : K) * s₃ := by
    apply relation_of_ordinaryContinuation_and_gauge ePos eNeg s₁ s₂ s₃ s₄
      Dρ C g hPos hNeg
    · simpa only [hshape] using hC
    · simpa only [hshape] using hG
  exact S.count_zero_of_winding_curvature n hn W hW ePos eNeg s₁ s₂ s₃ s₄
    hshape hcurve (g 0) (g 2) hrev hmarkedPos hmarkedNeg

end JainFirst.Pairwise.VertexStrips
