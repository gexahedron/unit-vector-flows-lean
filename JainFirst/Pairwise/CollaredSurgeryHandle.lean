module

public import JainFirst.Pairwise.DoubleMappingCylinderTopology

@[expose] public section

/-!
# The actual collar shortening of the attached surgery domain

The collared domain has end pieces `X × I`, `Y × I` and a handle `I × A`.
The latter attaches at collar coordinate one. Sliding the collar coordinate
linearly to one, while fixing the whole handle, is a constructed relative
strong deformation onto the collar-shortened domain. No collapse map or
homotopy equivalence is supplied as a hypothesis.
-/

namespace JainFirst.Pairwise.DoubleMappingCylinder
noncomputable section
open Set Topology
open scoped unitInterval ContinuousMap

universe u v w
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {A : Type w} [TopologicalSpace A] {f : C(A, X)} {g : C(A, Y)}

/-- Glue an actual continuous family over the three pieces. -/
def familyLift {Z : Type*} [TopologicalSpace Z]
    (l : C(I × X, Z)) (h : C(I × (I × A), Z)) (r : C(I × Y, Z))
    (h0 : ∀ t a, h (t,(0,a)) = l (t,f a))
    (h1 : ∀ t a, h (t,(1,a)) = r (t,g a)) :
    C(I × DoubleMappingCylinder f g, Z) :=
  ((lift (l.comp ContinuousMap.prodSwap).curry
    (h.comp ContinuousMap.prodSwap).curry (r.comp ContinuousMap.prodSwap).curry
    (fun a => ContinuousMap.ext fun t => h0 t a)
    (fun a => ContinuousMap.ext fun t => h1 t a)).uncurry).comp ContinuousMap.prodSwap

@[simp] theorem familyLift_left {Z : Type*} [TopologicalSpace Z]
    (l : C(I × X, Z)) (h : C(I × (I × A), Z)) (r : C(I × Y, Z))
    (h0 : ∀ t a, h (t,(0,a)) = l (t,f a))
    (h1 : ∀ t a, h (t,(1,a)) = r (t,g a)) (t : I) (x : X) :
    familyLift l h r h0 h1 (t,left f g x) = l (t,x) := rfl

@[simp] theorem familyLift_handle {Z : Type*} [TopologicalSpace Z]
    (l : C(I × X, Z)) (h : C(I × (I × A), Z)) (r : C(I × Y, Z))
    (h0 : ∀ t a, h (t,(0,a)) = l (t,f a))
    (h1 : ∀ t a, h (t,(1,a)) = r (t,g a)) (t : I) (p : I × A) :
    familyLift l h r h0 h1 (t,handle f g p) = h (t,p) := rfl

@[simp] theorem familyLift_right {Z : Type*} [TopologicalSpace Z]
    (l : C(I × X, Z)) (h : C(I × (I × A), Z)) (r : C(I × Y, Z))
    (h0 : ∀ t a, h (t,(0,a)) = l (t,f a))
    (h1 : ∀ t a, h (t,(1,a)) = r (t,g a)) (t : I) (y : Y) :
    familyLift l h r h0 h1 (t,right f g y) = r (t,y) := rfl

/-- The actual attaching map into the end of a product collar. -/
def collarAttach (f : C(A, X)) : C(A, X × I) :=
  ⟨fun a => (f a,1), by fun_prop⟩

/-- The topological domain with three-dimensional end collars when `X,Y`
are surfaces and `A` is the attaching annulus. -/
abbrev Collared (f : C(A, X)) (g : C(A, Y)) :=
  DoubleMappingCylinder (collarAttach f) (collarAttach g)

/-- Forget only the external product-collar coordinate. -/
def collarCollapse (f : C(A, X)) (g : C(A, Y)) : C(Collared f g, DoubleMappingCylinder f g) :=
  lift ⟨fun p : X × I => left f g p.1, by fun_prop⟩ (handle f g)
    ⟨fun p : Y × I => right f g p.1, by fun_prop⟩
    (fun a => handle_zero a) (fun a => handle_one a)

/-- Embed the shortened domain using collar coordinate one. -/
def collarSection (f : C(A, X)) (g : C(A, Y)) : C(DoubleMappingCylinder f g, Collared f g) :=
  lift ⟨fun x => left (collarAttach f) (collarAttach g) (x,1), by fun_prop⟩
    (handle (collarAttach f) (collarAttach g))
    ⟨fun y => right (collarAttach f) (collarAttach g) (y,1), by fun_prop⟩
    (fun a => handle_zero a) (fun a => handle_one a)

@[simp] theorem collapse_left (p : X × I) :
    collarCollapse f g (left (collarAttach f) (collarAttach g) p) = left f g p.1 := rfl
@[simp] theorem collapse_right (p : Y × I) :
    collarCollapse f g (right (collarAttach f) (collarAttach g) p) = right f g p.1 := rfl
@[simp] theorem collapse_handle (p : I × A) :
    collarCollapse f g (handle (collarAttach f) (collarAttach g) p) = handle f g p := rfl
@[simp] theorem section_left (x : X) :
    collarSection f g (left f g x) = left (collarAttach f) (collarAttach g) (x,1) := rfl
@[simp] theorem section_right (y : Y) :
    collarSection f g (right f g y) = right (collarAttach f) (collarAttach g) (y,1) := rfl
@[simp] theorem section_handle (p : I × A) :
    collarSection f g (handle f g p) = handle (collarAttach f) (collarAttach g) p := rfl

theorem collapse_section (q : DoubleMappingCylinder f g) :
    collarCollapse f g (collarSection f g q) = q := by
  induction q using ind with
  | hl x => rfl
  | hh p => rfl
  | hr y => rfl

/-- The explicit interval contraction used on both product collars. -/
def collarTime : C(I × I, I) :=
  ⟨fun p => Icc.convexComb p.2 1 p.1,
    (Icc.continuous_convexComb_prod (a := 0) (b := 1)).comp
      (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))⟩

@[simp] theorem collarTime_start (s : I) : collarTime (0,s) = s := by simp [collarTime]
@[simp] theorem collarTime_finish (s : I) : collarTime (1,s) = 1 := by simp [collarTime]
@[simp] theorem collarTime_attached (t : I) : collarTime (t,1) = 1 := by simp [collarTime]

/-- Actual collar shortening, glued continuously across both handle faces. -/
def collarDeformationMap (f : C(A, X)) (g : C(A, Y)) : C(I × Collared f g, Collared f g) :=
  familyLift
    ⟨fun p : I × (X × I) => left (collarAttach f) (collarAttach g)
      (p.2.1,collarTime (p.1,p.2.2)), by fun_prop⟩
    ⟨fun p => handle (collarAttach f) (collarAttach g) p.2, by fun_prop⟩
    ⟨fun p : I × (Y × I) => right (collarAttach f) (collarAttach g)
      (p.2.1,collarTime (p.1,p.2.2)), by fun_prop⟩
    (fun t a => by
      change handle (collarAttach f) (collarAttach g) (0,a) =
        left (collarAttach f) (collarAttach g) (f a,collarTime (t,1))
      rw [collarTime_attached,handle_zero]; rfl)
    (fun t a => by
      change handle (collarAttach f) (collarAttach g) (1,a) =
        right (collarAttach f) (collarAttach g) (g a,collarTime (t,1))
      rw [collarTime_attached,handle_one]; rfl)

@[simp] theorem collarDeformation_left (t : I) (p : X × I) :
    collarDeformationMap f g (t,left (collarAttach f) (collarAttach g) p) =
      left (collarAttach f) (collarAttach g) (p.1,collarTime (t,p.2)) := rfl
@[simp] theorem collarDeformation_right (t : I) (p : Y × I) :
    collarDeformationMap f g (t,right (collarAttach f) (collarAttach g) p) =
      right (collarAttach f) (collarAttach g) (p.1,collarTime (t,p.2)) := rfl
@[simp] theorem collarDeformation_handle (t : I) (p : I × A) :
    collarDeformationMap f g (t,handle (collarAttach f) (collarAttach g) p) =
      handle (collarAttach f) (collarAttach g) p := rfl

/-- The constructed collar shortening is strong and relative to the complete
shortened domain, including the complete attached sphere end. -/
def collarDeformation (f : C(A, X)) (g : C(A, Y)) :
    (ContinuousMap.id (Collared f g)).HomotopyRel
      ((collarSection f g).comp (collarCollapse f g)) (range (collarSection f g)) where
  toContinuousMap := collarDeformationMap f g
  map_zero_left q := by
    induction q using ind with
    | hl p => simp
    | hh p => rfl
    | hr p => simp
  map_one_left q := by
    induction q using ind with
    | hl p => simp
    | hh p => rfl
    | hr p => simp
  prop' t q hq := by
    obtain ⟨z,rfl⟩ := hq
    induction z using ind with
    | hl x => simp
    | hh p => rfl
    | hr y => simp

/-- The actual collared domain and shortened domain are homotopy equivalent. -/
def collarEquiv (f : C(A, X)) (g : C(A, Y)) : Collared f g ≃ₕ DoubleMappingCylinder f g where
  toFun := collarCollapse f g
  invFun := collarSection f g
  left_inv := ⟨(collarDeformation f g).toHomotopy.symm⟩
  right_inv := by
    have he : (collarCollapse f g).comp (collarSection f g) =
        ContinuousMap.id (DoubleMappingCylinder f g) := ContinuousMap.ext collapse_section
    rw [he]

end
end JainFirst.Pairwise.DoubleMappingCylinder
