module

public import JainFirst.AInfinityCohomology
public import Mathlib.CategoryTheory.Idempotents.FunctorExtension

/-!
# Parity-graded A∞ functors and their cohomology

The functor equations use consecutive nonempty blocks in path order. The first two equations
are written in their expanded form. In characteristic two the chain homotopy in the second
equation gives preservation of composition on cohomology in both parities.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Idempotents

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory

universe u v u' v' w

variable {R : Type w} [CommRing R] [CharP R 2]
  {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} R O} {Q' : ParityLinearQuiver.{u', v', w} R O'}
  {C : AInfinityCategory Q} {D : AInfinityCategory Q'}

/-- The components of a functor with the given object map. The nullary component is unused. -/
abbrev FunctorComponents (f : O → O') :=
  ∀ (n : ℕ) (X : Fin (n + 1) → O),
    MultilinearMap (RingHom.id R) (fun i : Fin n ↦ Q.hom (X i.castSucc) (X i.succ))
      (Q'.hom (f (X 0)) (f (X (Fin.last n))))

namespace FunctorComponents

variable {f : O → O'} (F : FunctorComponents (Q := Q) (Q' := Q') f)

/-- The unary component, as a linear map. -/
@[expose]
def first (X Y : O) : Q.hom X Y →ₗ[R] Q'.hom (f X) (f Y) :=
  (F 1 ![X, Y]).curryRight (fun i ↦ i.elim0)

omit [CharP R 2] in
private theorem first_apply (X Y : O) (x : Q.hom X Y) :
    F.first X Y x = F 1 ![X, Y] (Fin.snoc (fun i ↦ i.elim0) x) :=
  MultilinearMap.curryRight_apply (F 1 ![X, Y]) (fun i ↦ i.elim0) x

/-- The binary component evaluated on two successive morphisms. -/
@[expose]
def second {X Y Z : O} (x : Q.hom X Y) (y : Q.hom Y Z) : Q'.hom (f X) (f Z) :=
  F 2 ![X, Y, Z] (Fin.cons x (Fin.snoc (fun i ↦ i.elim0) y))

/-- The component acting between the two ambient modules. -/
def extend {n : ℕ} (X : Fin (n + 1) → O) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ Q.ambient) Q'.ambient :=
  (Q'.ι (f (X 0)) (f (X (Fin.last n)))).compMultilinearMap
    ((F n X).compLinearMap fun i ↦ Q.π (X i.castSucc) (X i.succ))

omit [CharP R 2] in
/-- A component on included cochains is the included value of the pathwise component. -/
theorem extend_included {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, Q.hom (X i.castSucc) (X i.succ)) :
    F.extend X (fun i ↦ Q.ι (X i.castSucc) (X i.succ) (x i)) =
      Q'.ι (f (X 0)) (f (X (Fin.last n))) (F n X x) := by
  simp only [extend, LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply, Q.π_ι]

/-- The sum of insertions of one positive-arity source operation into a functor component. -/
def sourceSum (C : AInfinityCategory Q) {n : ℕ} (X : Fin (n + 1) → O)
    (x : Fin n → Q.ambient) : Q'.ambient :=
  ∑ s : Fin n, ∑ p : Fin (n - (s.succ : ℕ) + 1),
    let b : AInfinityBlock n := ⟨s.succ, p⟩
    F.extend (b.outerPath X)
      (b.replaceInputs x (C.m.extend (b.innerPath X) (b.innerInputs x)))

/-- The cuts of a partition into k consecutive nonempty blocks. -/
abbrev Cuts (n k : ℕ) :=
  {c : Fin (k + 1) → Fin (n + 1) //
    StrictMono c ∧ c 0 = 0 ∧ c (Fin.last k) = Fin.last n}

private def block {n k : ℕ} (c : Cuts n k) (i : Fin k) : AInfinityBlock n :=
  ⟨⟨(c.val i.succ : ℕ) - c.val i.castSucc, by
    have := (c.val i.succ).isLt
    omega⟩, ⟨c.val i.castSucc, by
    change (c.val i.castSucc : ℕ) < n - ((c.val i.succ : ℕ) - c.val i.castSucc) + 1
    have h₁ := (c.val i.succ).isLt
    have h₂ := (c.val i.castSucc).isLt
    omega⟩⟩

/-- The sum of target operations applied to all consecutive nonempty block decompositions. -/
def targetSum (D : AInfinityCategory Q') {n : ℕ} (X : Fin (n + 1) → O)
    (x : Fin n → Q.ambient) : Q'.ambient := by
  classical
  exact ∑ k : Fin n, ∑ c : Cuts n (k.val + 1),
    D.m.extend (f ∘ X ∘ c.val) (fun i ↦
      F.extend ((block c i).innerPath X) ((block c i).innerInputs x))

end FunctorComponents

/-- An uncurved parity-graded A∞ functor. Its components have degree `1 - n`. The
arity-one and arity-two equations are expanded, and the higher equations are expressed
by insertion in the source and consecutive block decomposition in the target. -/
structure ParityFunctor (C : AInfinityCategory Q) (D : AInfinityCategory Q') where
  /-- The map on objects. -/
  obj : O → O'
  /-- The multilinear maps on composable paths. -/
  component : FunctorComponents (Q := Q) (Q' := Q') obj
  /-- The degree of each positive-arity component. -/
  degree {n : ℕ} (hn : 0 < n) (X : Fin (n + 1) → O) (p : Fin n → ZMod 2)
    (x : ∀ i : Fin n, Q.hom (X i.castSucc) (X i.succ))
    (hx : ∀ i, x i ∈ (Q.grading (X i.castSucc) (X i.succ)).piece (p i)) :
    component n X x ∈ (Q'.grading (obj (X 0)) (obj (X (Fin.last n)))).piece
      ((∑ i, p i) + (1 - n : ZMod 2))
  /-- The unary component is a chain map. -/
  chain (X Y : O) (x : Q.hom X Y) :
    component.first X Y (C.m.differential X Y x) =
      D.m.differential (obj X) (obj Y) (component.first X Y x)
  /-- The binary component is a chain homotopy for preservation of composition. -/
  binary (X Y Z : O) (x : Q.hom X Y) (y : Q.hom Y Z) :
    component.first X Z (C.m.comp X Y Z x y) +
      component.second (C.m.differential X Y x) y +
      component.second x (C.m.differential Y Z y) =
      D.m.differential (obj X) (obj Z) (component.second x y) +
        D.m.comp (obj X) (obj Y) (obj Z) (component.first X Y x) (component.first Y Z y)
  /-- The A∞ functor equation in every higher arity. -/
  higher {n : ℕ} (hn : 3 ≤ n) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, Q.hom (X i.castSucc) (X i.succ)) :
    let a := fun i ↦ Q.ι (X i.castSucc) (X i.succ) (x i)
    component.sourceSum C X a = component.targetSum D X a

namespace ParityFunctor

variable (F : ParityFunctor C D)

/-- The map on total Hom cohomology induced by the unary component. -/
def cohomologyMap (X Y : O) : C.HomCohomology X Y →ₗ[R] D.HomCohomology (F.obj X) (F.obj Y) :=
  LinearMap.homologyMap (F.component.first X Y) (C.differential_sq X Y)
    (D.differential_sq (F.obj X) (F.obj Y)) (LinearMap.ext (F.chain X Y))

/-- The unary component applied to a cycle is a cycle. -/
def mapCycle {X Y : O} (x : C.Cycles X Y) : D.Cycles (F.obj X) (F.obj Y) :=
  ⟨F.component.first X Y x, LinearMap.mem_ker.mpr <| by
    rw [← F.chain, LinearMap.mem_ker.mp x.property, map_zero]⟩

/-- The cohomology map sends the class of a cycle to the class of its image. -/
@[simp]
theorem cohomologyMap_class {X Y : O} (x : C.Cycles X Y) :
    F.cohomologyMap X Y (C.cohomologyClass X Y x) =
      D.cohomologyClass (F.obj X) (F.obj Y) (F.mapCycle x) := by
  simp only [cohomologyMap, LinearMap.homologyπ_apply, LinearMap.homologyMap_mk, mapCycle]

/-- The cohomology map preserves both parities. -/
theorem cohomologyMap_mem_grade {X Y : O} {p : ZMod 2} {x : C.HomCohomology X Y}
    (hx : x ∈ (C.cohomologyGrading X Y).piece p) :
    F.cohomologyMap X Y x ∈ (D.cohomologyGrading (F.obj X) (F.obj Y)).piece p := by
  obtain ⟨z, hz, rfl⟩ := C.mem_cohomologyGrading_iff.mp hx
  rw [cohomologyMap_class, D.mem_cohomologyGrading_iff]
  refine ⟨F.mapCycle z, ?_, rfl⟩
  let t : ∀ i : Fin 1, Q.hom (![X, Y] i.castSucc) (![X, Y] i.succ) :=
    Fin.snoc (fun i ↦ i.elim0) (z : Q.hom X Y)
  have ht : ∀ i : Fin 1, t i ∈ (Q.grading (![X, Y] i.castSucc) (![X, Y] i.succ)).piece p := by
    intro i
    obtain rfl := Fin.fin_one_eq_zero i
    exact hz
  change F.component.first X Y z ∈ _
  rw [FunctorComponents.first_apply]
  have h := F.degree (Nat.zero_lt_succ 0) ![X, Y] (fun _ ↦ p) t ht
  simp only [Fin.sum_univ_one, Nat.cast_one, sub_self, add_zero] at h
  exact h

/-- The restriction of the comparison to a single cohomological parity. -/
def cohomologyMapAt (X Y : O) (p : ZMod 2) :
    (C.cohomologyGrading X Y).piece p →ₗ[R]
      (D.cohomologyGrading (F.obj X) (F.obj Y)).piece p :=
  ((F.cohomologyMap X Y).domRestrict _).codRestrict _ fun x ↦ F.cohomologyMap_mem_grade x.2

/-- A bijection on total Hom cohomology is a bijection on each parity. -/
theorem cohomologyMapAt_bijective (X Y : O)
    (h : Function.Bijective (F.cohomologyMap X Y)) (p : ZMod 2) :
    Function.Bijective (F.cohomologyMapAt X Y p) := by
  constructor
  · intro a b hab
    exact Subtype.ext (h.injective (congrArg Subtype.val hab))
  · intro b
    obtain ⟨a, ha⟩ := h.surjective b.val
    let G := C.cohomologyGrading X Y
    let H := D.cohomologyGrading (F.obj X) (F.obj Y)
    have hg : TauCeti.LinearMap.IsHomogeneous (F.cohomologyMap X Y) G.piece H.piece (0 : ZMod 2) :=
      TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hmem ↦ by
        simpa only [add_zero] using F.cohomologyMap_mem_grade hmem
    refine ⟨DirectSum.decompose G.piece a p, Subtype.ext ?_⟩
    change F.cohomologyMap X Y (DirectSum.decompose G.piece a p : C.HomCohomology X Y) = b.val
    rw [hg.map_decompose p a, add_zero, ha]
    exact DirectSum.decompose_of_mem_same H.piece b.property

/-- The comparison preserves composition on cohomology. -/
theorem cohomologyMap_comp {X Y Z : O} (a : C.HomCohomology X Y) (b : C.HomCohomology Y Z) :
    F.cohomologyMap X Z (C.cohomologyComp X Y Z a b) =
      D.cohomologyComp (F.obj X) (F.obj Y) (F.obj Z)
        (F.cohomologyMap X Y a) (F.cohomologyMap Y Z b) := by
  obtain ⟨x, rfl⟩ := C.cohomologyClass_surjective X Y a
  obtain ⟨y, rfl⟩ := C.cohomologyClass_surjective Y Z b
  simp only [cohomologyComp_class, cohomologyMap_class, cohomologyClass_eq_iff]
  refine ⟨F.component.second (x : Q.hom X Y) (y : Q.hom Y Z), ?_⟩
  have hx := LinearMap.mem_ker.mp x.2
  have hy := LinearMap.mem_ker.mp y.2
  have h := F.binary X Y Z x y
  rw [hx, hy] at h
  have h₁ : F.component.second (0 : Q.hom X Y) (y : Q.hom Y Z) = 0 :=
    (F.component 2 ![X, Y, Z]).map_coord_zero 0 rfl
  have h₂ : F.component.second (x : Q.hom X Y) (0 : Q.hom Y Z) = 0 :=
    (F.component 2 ![X, Y, Z]).map_coord_zero 1 rfl
  rw [h₁, h₂, add_zero, add_zero] at h
  change _ = F.component.first X Z (C.cyclesComp X Y Z x y) - _
  rw [coe_cyclesComp, coe_cyclesComp]
  change _ = _ - D.m.comp _ _ _ (F.component.first X Y x) (F.component.first Y Z y)
  rw [h, add_sub_cancel_right]

variable {U : C.CohomologicalUnits} {V : D.CohomologicalUnits}

/-- The functor takes the chosen source unit to the target unit in cohomology. -/
def IsCohomologicallyUnital (U : C.CohomologicalUnits) (V : D.CohomologicalUnits) : Prop :=
  ∀ X, F.cohomologyMap X X (C.cohomologyClass X X (U.cycle X)) =
    D.cohomologyClass (F.obj X) (F.obj X) (V.cycle (F.obj X))

/-- The induced linear functor on even cohomology categories. -/
def cohomologyFunctor (hF : F.IsCohomologicallyUnital U V) :
    C.CohomologyCategory U ⥤ D.CohomologyCategory V where
  obj X := ⟨F.obj X.obj⟩
  map {X Y} x := F.cohomologyMapAt X.obj Y.obj 0 x
  map_id X := Subtype.ext (hF X.obj)
  map_comp {X Y Z} x y := Subtype.ext <| by
    change F.cohomologyMap X.obj Z.obj ((x ≫ y).val) =
      (D.evenComp (F.obj X.obj) (F.obj Y.obj) (F.obj Z.obj)
        (F.cohomologyMapAt X.obj Y.obj 0 x) (F.cohomologyMapAt Y.obj Z.obj 0 y)).val
    rw [cohomologyCategory_comp, coe_evenComp]
    exact F.cohomologyMap_comp x.val y.val

/-- The functor on even cohomology is linear over the common coefficient ring. -/
instance (hF : F.IsCohomologicallyUnital U V) : (F.cohomologyFunctor hF).Linear R where
  map_smul {X Y} f r := (F.cohomologyMapAt X.obj Y.obj 0).map_smul r f

/-- The induced functor on the formal idempotent completions of the cohomology categories. -/
def splitCohomologyFunctor (hF : F.IsCohomologicallyUnital U V) :
    Karoubi (C.CohomologyCategory U) ⥤ Karoubi (D.CohomologyCategory V) :=
  (functorExtension₂ _ _).obj (F.cohomologyFunctor hF)

/-- The functor on idempotent completions restricts to the original cohomology functor. -/
def splitCohomologyFunctorRestriction (hF : F.IsCohomologicallyUnital U V) :
    toKaroubi (C.CohomologyCategory U) ⋙ F.splitCohomologyFunctor hF ≅
      F.cohomologyFunctor hF ⋙ toKaroubi (D.CohomologyCategory V) :=
  (functorExtension₂CompWhiskeringLeftToKaroubiIso _ _).app (F.cohomologyFunctor hF)

end ParityFunctor

end JainFirst.AInfinityCategory
