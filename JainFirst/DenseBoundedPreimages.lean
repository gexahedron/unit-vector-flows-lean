module

public import Mathlib.Analysis.Normed.Operator.Extend

/-! Bounded inverse construction from densely defined preimages. -/

public noncomputable section

open Function Set Topology

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A bounded injective map has full range when a dense linear core has preimages
with a common norm bound. Uniqueness of these preimages provides their linearity,
and completion extends the inverse. -/
theorem surjective_of_bounded_preimages_on_dense_submodule
    (T : X →L[ℝ] Y) (hT : Injective T) (S : Submodule ℝ Y) (hS : Dense (S : Set Y))
    {C : ℝ} (hC : ∀ y : S, ∃ x, T x = y.val ∧ ‖x‖ ≤ C * ‖y.val‖) :
    Surjective T := by
  classical
  let b (y : S) : X := (hC y).choose
  have hB (y : S) : T (b y) = y.val ∧ ‖b y‖ ≤ C * ‖y.val‖ := (hC y).choose_spec
  let B : S →ₗ[ℝ] X :=
    { toFun := b
      map_add' := fun u v ↦ hT (by
        rw [map_add, (hB u).1, (hB v).1, (hB (u + v)).1]
        rfl)
      map_smul' := fun c u ↦ hT (by
        rw [RingHom.id_apply, map_smul, (hB u).1, (hB (c • u)).1]
        rfl) }
  let C₀ : Y →L[ℝ] X := B.extendOfNorm S.subtype
  have hDense : DenseRange S.subtype := by
    have he : range (S.subtype : S → Y) = (S : Set Y) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact x.property
      · exact fun hy ↦ ⟨⟨y, hy⟩, rfl⟩
    change Dense (range (S.subtype : S → Y))
    rwa [he]
  have hC₀ (y : S) : C₀ y.val = b y :=
    LinearMap.extendOfNorm_eq hDense ⟨C, fun y ↦ (hB y).2⟩ y
  have hEq : (T : X → Y) ∘ (C₀ : Y → X) = (id : Y → Y) := by
    refine Continuous.ext_on hS (T.continuous.comp C₀.continuous) continuous_id ?_
    intro y hy
    let v : S := ⟨y, hy⟩
    change T (C₀ v.val) = v.val
    rw [hC₀ v, (hB v).1]
  exact fun y ↦ ⟨C₀ y, congrFun hEq y⟩

end JainFirst
