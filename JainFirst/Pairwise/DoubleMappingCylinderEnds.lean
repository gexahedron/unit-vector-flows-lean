module

public import JainFirst.Pairwise.DoubleMappingCylinder

@[expose] public section

/-! # The actual embedded ends of the attached handle domain -/

namespace JainFirst.Pairwise.DoubleMappingCylinder
noncomputable section
open Set Topology
open scoped unitInterval

universe u v w
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {A : Type w} [TopologicalSpace A] {f : C(A, X)} {g : C(A, Y)}

@[simp] theorem right_ne_left (y : Y) (x : X) : right f g y ≠ left f g x :=
  (left_ne_right x y).symm

theorem left_injective : Function.Injective (left f g) := fun _ _ h => left_inj.mp h
theorem right_injective : Function.Injective (right f g) := fun _ _ h => right_inj.mp h

/-- The complete left end is embedded as a closed subspace. -/
theorem isClosedEmbedding_left : IsClosedEmbedding (left f g) := by
  refine .of_continuous_injective_isClosedMap (left f g).continuous left_injective
    fun K hK => isClosed_of_preimages ?_ ?_ ?_
  · rwa [left_injective.preimage_image]
  · have he : handle f g ⁻¹' (left f g '' K) =
        (Prod.fst : I × A → I) ⁻¹' {0} ∩ (fun p : I × A => f p.2) ⁻¹' K := by
      ext ⟨s,a⟩
      simp [eq_comm (b := handle f g _), and_comm]
    rw [he]
    exact (isClosed_singleton.preimage continuous_fst).inter
      (hK.preimage (f.continuous.comp continuous_snd))
  · convert isClosed_empty using 1
    ext y
    simp

/-- The complete right end, including any caps, is embedded as a closed subspace. -/
theorem isClosedEmbedding_right : IsClosedEmbedding (right f g) := by
  refine .of_continuous_injective_isClosedMap (right f g).continuous right_injective
    fun K hK => isClosed_of_preimages ?_ ?_ ?_
  · convert isClosed_empty using 1
    ext x
    simp
  · have he : handle f g ⁻¹' (right f g '' K) =
        (Prod.fst : I × A → I) ⁻¹' {1} ∩ (fun p : I × A => g p.2) ⁻¹' K := by
      ext ⟨s,a⟩
      simp [eq_comm (b := handle f g _), and_comm]
    rw [he]
    exact (isClosed_singleton.preimage continuous_fst).inter
      (hK.preimage (g.continuous.comp continuous_snd))
  · rwa [right_injective.preimage_image]

def leftHomeomorph (f : C(A, X)) (g : C(A, Y)) : X ≃ₜ range (left f g) :=
  isClosedEmbedding_left.isEmbedding.toHomeomorph

def rightHomeomorph (f : C(A, X)) (g : C(A, Y)) : Y ≃ₜ range (right f g) :=
  isClosedEmbedding_right.isEmbedding.toHomeomorph

@[simp] theorem leftHomeomorph_coe (x : X) :
    (leftHomeomorph f g x : DoubleMappingCylinder f g) = left f g x := rfl

@[simp] theorem rightHomeomorph_coe (y : Y) :
    (rightHomeomorph f g y : DoubleMappingCylinder f g) = right f g y := rfl

/-- Height zero is exactly the actual left end, not just part of it. -/
theorem height_eq_zero_iff (q : DoubleMappingCylinder f g) :
    height f g q = 0 ↔ q ∈ range (left f g) := by
  constructor
  · induction q using ind with
    | hl x => intro _; exact mem_range_self x
    | hh p =>
      rcases p with ⟨s,a⟩
      intro hs
      change s = 0 at hs
      subst s
      exact ⟨f a, (handle_zero a).symm⟩
    | hr y => simp
  · rintro ⟨x,rfl⟩
    rfl

/-- Height one is exactly the actual right end. -/
theorem height_eq_one_iff (q : DoubleMappingCylinder f g) :
    height f g q = 1 ↔ q ∈ range (right f g) := by
  constructor
  · induction q using ind with
    | hl x => simp
    | hh p =>
      rcases p with ⟨s,a⟩
      intro hs
      change s = 1 at hs
      subst s
      exact ⟨g a, (handle_one a).symm⟩
    | hr y => intro _; exact mem_range_self y
  · rintro ⟨y,rfl⟩
    rfl

end
end JainFirst.Pairwise.DoubleMappingCylinder
