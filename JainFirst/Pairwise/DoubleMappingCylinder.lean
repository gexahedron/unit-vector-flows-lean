module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Tactic

@[expose] public section

/-!
# The actual two-ended handle attachment

This constructs the quotient of two end spaces and a cylinder, identifying
its two faces by the specified continuous attaching maps. For surgery it is
the collar-shortened core; the full collared domain is constructed separately.
The construction follows the normalization presentation of Tau Ceti's
one-ended mapping cylinder, with two distinct attached end spaces.
-/

namespace JainFirst.Pairwise

noncomputable section
open Set Topology
open scoped unitInterval

universe u v w
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {A : Type w} [TopologicalSpace A]

abbrev HandleRaw (X : Type u) (Y : Type v) (A : Type w) := X ⊕ ((I × A) ⊕ Y)

def handleNormalize (f : C(A, X)) (g : C(A, Y)) :
    HandleRaw X Y A → HandleRaw X Y A
  | .inl x => .inl x
  | .inr (.inr y) => .inr (.inr y)
  | .inr (.inl p) => if p.1 = 0 then .inl (f p.2)
      else if p.1 = 1 then .inr (.inr (g p.2)) else .inr (.inl p)

/-- The actual quotient with the two cylinder faces attached. -/
def DoubleMappingCylinder (f : C(A, X)) (g : C(A, Y)) :=
  Quotient (Setoid.ker (handleNormalize f g))

namespace DoubleMappingCylinder

variable {f : C(A, X)} {g : C(A, Y)}

instance instTopologicalSpace : TopologicalSpace (DoubleMappingCylinder f g) :=
  inferInstanceAs (TopologicalSpace (Quotient (Setoid.ker (handleNormalize f g))))

/-- The left end of the attached handle. -/
def left (f : C(A, X)) (g : C(A, Y)) : C(X, DoubleMappingCylinder f g) :=
  ⟨fun x => Quotient.mk (Setoid.ker (handleNormalize f g)) (.inl x), continuous_quot_mk.comp continuous_inl⟩

/-- The right end of the attached handle. -/
def right (f : C(A, X)) (g : C(A, Y)) : C(Y, DoubleMappingCylinder f g) :=
  ⟨fun y => Quotient.mk (Setoid.ker (handleNormalize f g)) (.inr (.inr y)),
    continuous_quot_mk.comp (continuous_inr.comp continuous_inr)⟩

/-- The actual handle, including its attached boundary faces. -/
def handle (f : C(A, X)) (g : C(A, Y)) : C(I × A, DoubleMappingCylinder f g) :=
  ⟨fun p => Quotient.mk (Setoid.ker (handleNormalize f g)) (.inr (.inl p)),
    continuous_quot_mk.comp (continuous_inr.comp continuous_inl)⟩

@[simp] theorem handle_zero (a : A) : handle f g (0, a) = left f g (f a) :=
  Quotient.sound (by simp [handleNormalize])

@[simp] theorem handle_one (a : A) : handle f g (1, a) = right f g (g a) :=
  Quotient.sound (by simp [handleNormalize])

@[simp] theorem left_inj {x x' : X} : left f g x = left f g x' ↔ x = x' := by
  change Quotient.mk (Setoid.ker (handleNormalize f g)) (.inl x) = Quotient.mk (Setoid.ker (handleNormalize f g)) (.inl x') ↔ _
  rw [Quotient.eq]
  simp [handleNormalize]

@[simp] theorem right_inj {y y' : Y} : right f g y = right f g y' ↔ y = y' := by
  change Quotient.mk (Setoid.ker (handleNormalize f g)) (.inr (.inr y)) = Quotient.mk (Setoid.ker (handleNormalize f g)) (.inr (.inr y')) ↔ _
  rw [Quotient.eq]
  simp [handleNormalize]

@[simp] theorem left_ne_right (x : X) (y : Y) : left f g x ≠ right f g y := by
  intro h
  have h' := Quotient.exact h
  simp [handleNormalize] at h'

@[simp] theorem handle_eq_left_iff {t : I} {a : A} {x : X} :
    handle f g (t, a) = left f g x ↔ t = 0 ∧ f a = x := by
  change Quotient.mk (Setoid.ker (handleNormalize f g)) (.inr (.inl (t, a))) = Quotient.mk (Setoid.ker (handleNormalize f g)) (.inl x) ↔ _
  rw [Quotient.eq]
  change handleNormalize f g (.inr (.inl (t, a))) =
    handleNormalize f g (.inl x) ↔ _
  simp only [handleNormalize]
  split_ifs with h0 h1 <;> simp [h0]

@[simp] theorem handle_eq_right_iff {t : I} {a : A} {y : Y} :
    handle f g (t, a) = right f g y ↔ t = 1 ∧ g a = y := by
  change Quotient.mk (Setoid.ker (handleNormalize f g)) (.inr (.inl (t, a))) = Quotient.mk (Setoid.ker (handleNormalize f g)) (.inr (.inr y)) ↔ _
  rw [Quotient.eq]
  change handleNormalize f g (.inr (.inl (t, a))) =
    handleNormalize f g (.inr (.inr y)) ↔ _
  simp only [handleNormalize]
  split_ifs with h0 h1
  · simp [h0]
  · simp [h1]
  · simp [h1]

/-- Every actual domain point belongs to an end or to the handle. -/
@[elab_as_elim] theorem ind {P : DoubleMappingCylinder f g → Prop}
    (hl : ∀ x, P (left f g x)) (hh : ∀ p, P (handle f g p))
    (hr : ∀ y, P (right f g y)) (q : DoubleMappingCylinder f g) : P q := by
  induction q using Quotient.ind with
  | _ a => cases a with
    | inl x => exact hl x
    | inr b => cases b with
      | inl p => exact hh p
      | inr y => exact hr y

/-- The displayed pieces give the actual quotient topology. -/
theorem isQuotientMap_presentation :
    IsQuotientMap (Sum.elim (left f g) (Sum.elim (handle f g) (right f g))) := by
  have he : Sum.elim (left f g) (Sum.elim (handle f g) (right f g)) =
      Quotient.mk (Setoid.ker (handleNormalize f g)) := by
    funext a
    cases a with
    | inl x => rfl
    | inr b => cases b <;> rfl
  rw [he]
  exact isQuotientMap_quot_mk

/-- Closedness can be checked on the actual three attaching pieces. -/
theorem isClosed_of_preimages {S : Set (DoubleMappingCylinder f g)}
    (hl : IsClosed (left f g ⁻¹' S)) (hh : IsClosed (handle f g ⁻¹' S))
    (hr : IsClosed (right f g ⁻¹' S)) : IsClosed S := by
  rw [← isQuotientMap_presentation.isClosed_preimage, isClosed_sum_iff, isClosed_sum_iff]
  exact ⟨hl, hh, hr⟩

section Lift
variable {Z : Type*} [TopologicalSpace Z]

private theorem normalize_compatible (l : C(X, Z)) (h : C(I × A, Z)) (r : C(Y, Z))
    (h0 : ∀ a, h (0, a) = l (f a)) (h1 : ∀ a, h (1, a) = r (g a))
    (q : HandleRaw X Y A) :
    Sum.elim l (Sum.elim h r) (handleNormalize f g q) = Sum.elim l (Sum.elim h r) q := by
  cases q with
  | inl x => rfl
  | inr b => cases b with
    | inr y => rfl
    | inl p =>
      simp only [handleNormalize, Sum.elim_inr, Sum.elim_inl]
      split_ifs with hp hq
      · rw [Sum.elim_inl, ← h0 p.2, ← hp]
      · rw [Sum.elim_inr, Sum.elim_inr, ← h1 p.2, ← hq]
      · rfl

/-- Compatible maps on the actual pieces descend to the attached domain. -/
def lift (l : C(X, Z)) (h : C(I × A, Z)) (r : C(Y, Z))
    (h0 : ∀ a, h (0, a) = l (f a)) (h1 : ∀ a, h (1, a) = r (g a)) :
    C(DoubleMappingCylinder f g, Z) :=
  ⟨Quotient.lift (Sum.elim l (Sum.elim h r)) (fun a b hab => by
      rw [← normalize_compatible l h r h0 h1 a, ← normalize_compatible l h r h0 h1 b, hab]),
    Continuous.quotient_lift (l.continuous.sumElim (h.continuous.sumElim r.continuous)) _⟩

@[simp] theorem lift_left (l : C(X, Z)) (h : C(I × A, Z)) (r : C(Y, Z))
    (h0 : ∀ a, h (0, a) = l (f a)) (h1 : ∀ a, h (1, a) = r (g a)) (x : X) :
    lift l h r h0 h1 (left f g x) = l x := rfl

@[simp] theorem lift_handle (l : C(X, Z)) (h : C(I × A, Z)) (r : C(Y, Z))
    (h0 : ∀ a, h (0, a) = l (f a)) (h1 : ∀ a, h (1, a) = r (g a)) (p : I × A) :
    lift l h r h0 h1 (handle f g p) = h p := rfl

@[simp] theorem lift_right (l : C(X, Z)) (h : C(I × A, Z)) (r : C(Y, Z))
    (h0 : ∀ a, h (0, a) = l (f a)) (h1 : ∀ a, h (1, a) = r (g a)) (y : Y) :
    lift l h r h0 h1 (right f g y) = r y := rfl

end Lift

/-- The actual handle coordinate, extended constantly over its attached ends. -/
def height (f : C(A, X)) (g : C(A, Y)) : C(DoubleMappingCylinder f g, I) :=
  lift (ContinuousMap.const X 0) ⟨Prod.fst, continuous_fst⟩ (ContinuousMap.const Y 1)
    (fun _ => rfl) (fun _ => rfl)

@[simp] theorem height_left (x : X) : height f g (left f g x) = 0 := rfl
@[simp] theorem height_right (y : Y) : height f g (right f g y) = 1 := rfl
@[simp] theorem height_handle (p : I × A) : height f g (handle f g p) = p.1 := rfl

end DoubleMappingCylinder
end
end JainFirst.Pairwise
