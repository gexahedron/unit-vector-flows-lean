module

public import JainFirst.PolygonFredholmExcision

/-!
# The algebra of the linear gluing (excision) formula

Seidel, *Fukaya categories and Picard–Lefschetz theory*, equation (11.9):
`index (∂̄₁ #_l ∂̄₂) = index ∂̄₁ + index ∂̄₂`. Here the formula is obtained by excision: two broken
problems `D₁ : X₁ → Y₁`, `D₂ : X₂ → Y₂` (pieces with an end each) and two glued problems
`D₃ : X₃ → Y₃` (the glued surface) and `D₄ : X₄ → Y₄` (the full strip) are related by the rotation
`e (x₁, x₂) = (a₁₃ x₁ + a₂₃ x₂, a₂₄ x₂ - a₁₄ x₁)` on the neck. In applications `aⱼₖ` are "multiply by
`cos θ` or `sin θ` of the neck coordinate and transplant", and `bₖⱼ` the transposed transplants.

* `ExcisionMaps`: the eight bounded maps with the eight identities that make `e` a linear
  homeomorphism (`cos² + sin² = 1` on each space, `cos · sin` agreement on the neck).
* `ExcisionMaps.equiv`: the bounded isomorphism `X₁ × X₂ ≃L X₃ × X₄` with the explicit inverse.
* `ExcisionMaps.commutator_isCompact`: the excision commutator is compact as soon as the four
  local commutators `cⱼₖ ∘ Dⱼ - Dₖ ∘ aⱼₖ` are compact.
* `index_add_of_excision`: the gluing formula `ind D₁ + ind D₂ = ind D₃ + ind D₄`, with Fredholmness of
  both broken pieces as a conclusion (`PolygonFredholm.fredholm_index_cancel_cap`).

No analytic statement is assumed: all premises are identities between the given bounded maps and
compactness of the given commutators.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Caps

open ContinuousLinearMap

variable {X₁ X₂ X₃ X₄ : Type*}
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [NormedAddCommGroup X₄] [NormedSpace ℝ X₄]

/-- **Rotation data on a neck.** The eight transplant maps of an excision and the identities
saying that the rotation and its transpose are mutually inverse. -/
structure ExcisionMaps (X₁ X₂ X₃ X₄ : Type*)
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [NormedAddCommGroup X₄] [NormedSpace ℝ X₄] where
  /-- First piece to the glued surface. -/
  a₁₃ : X₁ →L[ℝ] X₃
  /-- First piece to the strip. -/
  a₁₄ : X₁ →L[ℝ] X₄
  /-- Second piece to the glued surface. -/
  a₂₃ : X₂ →L[ℝ] X₃
  /-- Second piece to the strip. -/
  a₂₄ : X₂ →L[ℝ] X₄
  /-- Glued surface back to the first piece. -/
  b₃₁ : X₃ →L[ℝ] X₁
  /-- Strip back to the first piece. -/
  b₄₁ : X₄ →L[ℝ] X₁
  /-- Glued surface back to the second piece. -/
  b₃₂ : X₃ →L[ℝ] X₂
  /-- Strip back to the second piece. -/
  b₄₂ : X₄ →L[ℝ] X₂
  /-- Partition of unity on the first piece. -/
  one₁ : b₃₁.comp a₁₃ + b₄₁.comp a₁₄ = ContinuousLinearMap.id ℝ X₁
  /-- Partition of unity on the second piece. -/
  one₂ : b₃₂.comp a₂₃ + b₄₂.comp a₂₄ = ContinuousLinearMap.id ℝ X₂
  /-- The two routes from the second piece to the first agree. -/
  cross₁ : b₃₁.comp a₂₃ = b₄₁.comp a₂₄
  /-- The two routes from the first piece to the second agree. -/
  cross₂ : b₃₂.comp a₁₃ = b₄₂.comp a₁₄
  /-- Partition of unity on the glued surface. -/
  one₃ : a₁₃.comp b₃₁ + a₂₃.comp b₃₂ = ContinuousLinearMap.id ℝ X₃
  /-- Partition of unity on the strip. -/
  one₄ : a₁₄.comp b₄₁ + a₂₄.comp b₄₂ = ContinuousLinearMap.id ℝ X₄
  /-- The two routes from the strip to the glued surface agree. -/
  cross₃ : a₁₃.comp b₄₁ = a₂₃.comp b₄₂
  /-- The two routes from the glued surface to the strip agree. -/
  cross₄ : a₁₄.comp b₃₁ = a₂₄.comp b₃₂

namespace ExcisionMaps

variable (R : ExcisionMaps X₁ X₂ X₃ X₄)

/-- The rotation `(x₁, x₂) ↦ (a₁₃ x₁ + a₂₃ x₂, a₂₄ x₂ - a₁₄ x₁)`. -/
def forward : (X₁ × X₂) →L[ℝ] (X₃ × X₄) :=
  (R.a₁₃.coprod R.a₂₃).prod ((-R.a₁₄).coprod R.a₂₄)

/-- The transposed rotation `(y, w) ↦ (b₃₁ y - b₄₁ w, b₃₂ y + b₄₂ w)`. -/
def backward : (X₃ × X₄) →L[ℝ] (X₁ × X₂) :=
  (R.b₃₁.coprod (-R.b₄₁)).prod (R.b₃₂.coprod R.b₄₂)

@[simp] theorem forward_apply (x : X₁ × X₂) :
    R.forward x = (R.a₁₃ x.1 + R.a₂₃ x.2, R.a₂₄ x.2 - R.a₁₄ x.1) := by
  simp [forward, sub_eq_add_neg, add_comm]

@[simp] theorem backward_apply (y : X₃ × X₄) :
    R.backward y = (R.b₃₁ y.1 - R.b₄₁ y.2, R.b₃₂ y.1 + R.b₄₂ y.2) := by
  simp [backward, sub_eq_add_neg]

theorem backward_forward (x : X₁ × X₂) : R.backward (R.forward x) = x := by
  obtain ⟨x₁, x₂⟩ := x
  have h1 := congrArg (fun T ↦ T x₁) R.one₁
  have h2 := congrArg (fun T ↦ T x₂) R.one₂
  have h3 := congrArg (fun T ↦ T x₂) R.cross₁
  have h4 := congrArg (fun T ↦ T x₁) R.cross₂
  simp only [add_apply, comp_apply, id_apply] at h1 h2 h3 h4
  simp only [backward_apply, forward_apply, map_add, map_sub, Prod.mk.injEq]
  constructor
  · rw [h3]
    convert h1 using 1
    abel
  · rw [h4]
    convert h2 using 1
    abel

theorem forward_backward (y : X₃ × X₄) : R.forward (R.backward y) = y := by
  obtain ⟨y, w⟩ := y
  have h1 := congrArg (fun T ↦ T y) R.one₃
  have h2 := congrArg (fun T ↦ T w) R.one₄
  have h3 := congrArg (fun T ↦ T w) R.cross₃
  have h4 := congrArg (fun T ↦ T y) R.cross₄
  simp only [add_apply, comp_apply, id_apply] at h1 h2 h3 h4
  simp only [backward_apply, forward_apply, map_add, map_sub, Prod.mk.injEq]
  constructor
  · rw [h3]
    convert h1 using 1
    abel
  · rw [h4]
    convert h2 using 1
    abel

/-- **The excision isomorphism** with its explicit inverse. -/
def equiv : (X₁ × X₂) ≃L[ℝ] (X₃ × X₄) :=
  ContinuousLinearEquiv.equivOfInverse R.forward R.backward R.backward_forward R.forward_backward

@[simp] theorem equiv_apply (x : X₁ × X₂) : R.equiv x = R.forward x := rfl

@[simp] theorem coe_equiv : (R.equiv : (X₁ × X₂) →L[ℝ] (X₃ × X₄)) = R.forward := rfl

end ExcisionMaps

variable {Y₁ Y₂ Y₃ Y₄ : Type*}
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
  [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃] [NormedAddCommGroup Y₄] [NormedSpace ℝ Y₄]

/-- The excision commutator splits into the four local commutators. -/
theorem ExcisionMaps.commutator_eq (R : ExcisionMaps X₁ X₂ X₃ X₄) (Q : ExcisionMaps Y₁ Y₂ Y₃ Y₄)
    (D₁ : X₁ →L[ℝ] Y₁) (D₂ : X₂ →L[ℝ] Y₂) (D₃ : X₃ →L[ℝ] Y₃) (D₄ : X₄ →L[ℝ] Y₄) :
    Q.forward.comp (D₁.prodMap D₂) - (D₃.prodMap D₄).comp R.forward =
      ((Q.a₁₃.comp D₁ - D₃.comp R.a₁₃).coprod (Q.a₂₃.comp D₂ - D₃.comp R.a₂₃)).prod
        ((-(Q.a₁₄.comp D₁ - D₄.comp R.a₁₄)).coprod (Q.a₂₄.comp D₂ - D₄.comp R.a₂₄)) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  obtain ⟨x₁, x₂⟩ := x
  refine Prod.ext ?_ ?_
  · simp only [sub_apply, comp_apply, ExcisionMaps.forward_apply, coe_prodMap', Prod.map_apply,
      ContinuousLinearMap.prod_apply, coprod_apply, map_add, Prod.fst_sub]
    abel
  · simp only [sub_apply, comp_apply, ExcisionMaps.forward_apply, coe_prodMap', Prod.map_apply,
      ContinuousLinearMap.prod_apply, coprod_apply, map_sub, Prod.snd_sub, neg_apply]
    abel

/-- **Compactness of the excision commutator** from the four local commutators. -/
theorem ExcisionMaps.commutator_isCompact (R : ExcisionMaps X₁ X₂ X₃ X₄)
    (Q : ExcisionMaps Y₁ Y₂ Y₃ Y₄)
    (D₁ : X₁ →L[ℝ] Y₁) (D₂ : X₂ →L[ℝ] Y₂) (D₃ : X₃ →L[ℝ] Y₃) (D₄ : X₄ →L[ℝ] Y₄)
    (h₁₃ : IsCompactOperator (Q.a₁₃.comp D₁ - D₃.comp R.a₁₃))
    (h₂₃ : IsCompactOperator (Q.a₂₃.comp D₂ - D₃.comp R.a₂₃))
    (h₁₄ : IsCompactOperator (Q.a₁₄.comp D₁ - D₄.comp R.a₁₄))
    (h₂₄ : IsCompactOperator (Q.a₂₄.comp D₂ - D₄.comp R.a₂₄)) :
    IsCompactOperator (Q.forward.comp (D₁.prodMap D₂) - (D₃.prodMap D₄).comp R.forward) := by
  rw [R.commutator_eq Q]
  have hfst (K₁ : X₁ →L[ℝ] Y₃) (K₂ : X₂ →L[ℝ] Y₃) (hK₁ : IsCompactOperator K₁)
      (hK₂ : IsCompactOperator K₂) : IsCompactOperator (K₁.coprod K₂) := by
    have he : K₁.coprod K₂ = K₁.comp (fst ℝ X₁ X₂) + K₂.comp (snd ℝ X₁ X₂) := by
      ext x <;> simp
    rw [he]
    exact (hK₁.comp_clm _).add (hK₂.comp_clm _)
  have hsnd (K₁ : X₁ →L[ℝ] Y₄) (K₂ : X₂ →L[ℝ] Y₄) (hK₁ : IsCompactOperator K₁)
      (hK₂ : IsCompactOperator K₂) : IsCompactOperator (K₁.coprod K₂) := by
    have he : K₁.coprod K₂ = K₁.comp (fst ℝ X₁ X₂) + K₂.comp (snd ℝ X₁ X₂) := by
      ext x <;> simp
    rw [he]
    exact (hK₁.comp_clm _).add (hK₂.comp_clm _)
  have hprod (K : (X₁ × X₂) →L[ℝ] Y₃) (L : (X₁ × X₂) →L[ℝ] Y₄) (hK : IsCompactOperator K)
      (hL : IsCompactOperator L) : IsCompactOperator (K.prod L) := by
    have he : K.prod L = (inl ℝ Y₃ Y₄).comp K + (inr ℝ Y₃ Y₄).comp L := by
      ext x <;> simp
    rw [he]
    exact (hK.clm_comp (inl ℝ Y₃ Y₄)).add (hL.clm_comp (inr ℝ Y₃ Y₄))
  exact hprod _ _ (hfst _ _ h₁₃ h₂₃) (hsnd _ _ h₁₄.neg h₂₄)

variable [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace Y₂] [CompleteSpace Y₃]
  [CompleteSpace Y₄]

/-- **The gluing formula (Seidel (11.9)) by excision.** If the glued problems are Fredholm and the four
local commutators are compact, both broken problems are Fredholm and
`ind D₁ + ind D₂ = ind D₃ + ind D₄`. -/
theorem index_add_of_excision (R : ExcisionMaps X₁ X₂ X₃ X₄) (Q : ExcisionMaps Y₁ Y₂ Y₃ Y₄)
    (D₁ : X₁ →L[ℝ] Y₁) (D₂ : X₂ →L[ℝ] Y₂) (D₃ : X₃ →L[ℝ] Y₃) (D₄ : X₄ →L[ℝ] Y₄)
    (hD₃ : D₃.IsFredholm) (hD₄ : D₄.IsFredholm)
    (h₁₃ : IsCompactOperator (Q.a₁₃.comp D₁ - D₃.comp R.a₁₃))
    (h₂₃ : IsCompactOperator (Q.a₂₃.comp D₂ - D₃.comp R.a₂₃))
    (h₁₄ : IsCompactOperator (Q.a₁₄.comp D₁ - D₄.comp R.a₁₄))
    (h₂₄ : IsCompactOperator (Q.a₂₄.comp D₂ - D₄.comp R.a₂₄)) :
    D₁.IsFredholm ∧ D₂.IsFredholm ∧ D₁.index + D₂.index = D₃.index + D₄.index := by
  have hT : (D₃.prodMap D₄).IsFredholm := hD₃.prodMap hD₄
  have := hD₃.finite_ker
  have := hD₃.finite_coker
  have := hD₄.finite_ker
  have := hD₄.finite_coker
  obtain ⟨h₁, h₂, hi⟩ := PolygonFredholm.fredholm_index_cancel_cap D₁ D₂ (D₃.prodMap D₄)
    R.equiv Q.equiv hT (by simpa using R.commutator_isCompact Q D₁ D₂ D₃ D₄ h₁₃ h₂₃ h₁₄ h₂₄)
  rw [ContinuousLinearMap.index_prodMap] at hi
  exact ⟨h₁, h₂, by omega⟩

end JainFirst.Unconditional.Polygon.Caps
