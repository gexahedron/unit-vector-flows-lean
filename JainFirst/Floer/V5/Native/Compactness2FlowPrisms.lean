module

public import JainFirst.Floer.V5.FlowTails
public import JainFirst.Floer.V5.Cards.ClassInvariantFlows
import all JainFirst.Floer.V5.Cards.ClassInvariantFlows
public import JainFirst.StripCompactnessClass
import all JainFirst.Floer.Cards.ClassInvariant2Chains
import all JainFirst.Floer.Cards.ClassInvariant2Cone
import all JainFirst.Floer.V5.TreedDisks
import all JainFirst.Floer.V5.Counts
import all JainFirst.Floer.StripClass
import all JainFirst.StripRelativeClassSquare
import all JainFirst.RelativeEvaluation

/-!
# Class-preserving prisms for native flow-edge subdivisions

An actual compactified flow path can be cut at any finite list of times.
The difference of its labelled cone representative and the representatives of
the pieces is proved to be the boundary of a degree-three labelled prism.
Contractibility of the source interval constructs the filling; existence of a
prism or equality of classes is not a hypothesis. The two decorated boundary
labels remain separate throughout.

The existing finite-edge collapse and pure-flow breaking theorems are reused.
This file supplies finite subdivision prisms; identifying those subdivisions
with analytically extracted broken limits is still a geometric obligation.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Filter Function
open HomologicalComplex HomologicalComplex.homotopyCofiber Set TauCeti
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace JainFirst.Floer.V5_1.NativeCompactness

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ
local notation "𝔐" f:max => SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ

private theorem rel_three_two : (ComplexShape.down ℕ).Rel 3 2 := rfl

private theorem rel_two_one : (ComplexShape.down ℕ).Rel 2 1 := rfl

/-- The oriented affine subinterval from `a` to `b`, also allowing reversed cuts. -/
def intervalSegment (a b : ChordInterval) : C(ChordInterval, ChordInterval) :=
  ⟨fun t ↦ ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ),
    add_nonneg (mul_nonneg (by linarith [t.property.2]) a.property.1)
      (mul_nonneg t.property.1 b.property.1), by
        nlinarith [mul_nonneg (sub_nonneg.2 t.property.2) (sub_nonneg.2 a.property.2),
          mul_nonneg t.property.1 (sub_nonneg.2 b.property.2)]⟩,
    (by fun_prop : Continuous fun t : ChordInterval ↦
      (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ)).subtype_mk _⟩

/-- A subinterval starts at its prescribed initial cut. -/
@[simp] theorem intervalSegment_zero (a b : ChordInterval) : intervalSegment a b 0 = a := by
  apply Subtype.ext
  simp [intervalSegment]

/-- A subinterval ends at its prescribed final cut. -/
@[simp] theorem intervalSegment_one (a b : ChordInterval) : intervalSegment a b 1 = b := by
  apply Subtype.ext
  simp [intervalSegment]

private theorem sum_adjacent_sub {A : Type*} [AddCommGroup A] {k : ℕ}
    (a : Fin (k + 1) → A) :
    ∑ i : Fin k, (a i.succ - a i.castSucc) = a (Fin.last k) - a 0 := by
  have h₀ := Fin.sum_univ_succ a
  have h₁ := Fin.sum_univ_castSucc a
  rw [Finset.sum_sub_distrib]
  apply sub_eq_sub_iff_add_eq_add.2
  calc
    (∑ i : Fin k, a i.succ) + a 0 = ∑ i, a i := by simpa [add_comm] using h₀.symm
    _ = a (Fin.last k) + ∑ i : Fin k, a i.castSucc := by simpa [add_comm] using h₁

private theorem interval_subdivision_filling {k : ℕ}
    (a : Fin (k + 1) → ChordInterval) (h₀ : a 0 = 0) (h₁ : a (Fin.last k) = 1) :
    ∃ W : (Cₛ (TopCat.of ChordInterval)).X 2,
      (Cₛ (TopCat.of ChordInterval)).d 2 1 W = simplexChain orientedEdge -
        ∑ i : Fin k, simplexChain ((intervalSegment (a i.castSucc) (a i.succ)).comp
          orientedEdge) := by
  let : ContractibleSpace ChordInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hexact : (Cₛ (TopCat.of ChordInterval)).ExactAt 1 := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact isZero_singularHomologyFunctor_of_contractibleSpace Zₘ
      (TopCat.of ChordInterval) (by decide : 1 ≠ 0)
  rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hexact
  apply hexact
  change (Cₛ (TopCat.of ChordInterval)).d 1 0
    (simplexChain orientedEdge - ∑ i : Fin k,
      simplexChain ((intervalSegment (a i.castSucc) (a i.succ)).comp orientedEdge)) = 0
  rw [map_sub, map_sum]
  have hid := d_simplexChain_path (ContinuousMap.id ChordInterval)
  simp only [ContinuousMap.id_comp, ContinuousMap.id_apply] at hid
  rw [hid]
  simp only [d_simplexChain_path, intervalSegment_zero, intervalSegment_one]
  rw [sum_adjacent_sub (fun i ↦ simplexChain (ContinuousMap.const _ (a i))), h₀, h₁,
    sub_self]

section Labelled

variable {κ : Type} {Y : TopCat.{0}} (L : κ → Set Y) (A B : κ)
  (p : C(ChordInterval, Y)) (hp : ∀ t, p t ∈ L A ∩ L B)

private def pathLift (j : κ) (h : ∀ t, p t ∈ L j) :
    TopCat.of ChordInterval ⟶ TopCat.of (L j) :=
  TopCat.ofHom ⟨fun t ↦ ⟨p t, h t⟩, p.continuous.subtype_mk _⟩

private def pathSideMap : (Cₛ (TopCat.of ChordInterval)) ⟶ labelledChains Y L :=
  (𝔐 (pathLift L p B (fun t ↦ (hp t).2)) ≫
    Sigma.ι (fun j : κ ↦ Cₛ (TopCat.of (L j))) B) -
    (𝔐 (pathLift L p A (fun t ↦ (hp t).1)) ≫
      Sigma.ι (fun j : κ ↦ Cₛ (TopCat.of (L j))) A)

private theorem pathSideMap_inclusion :
    pathSideMap L A B p hp ≫ labelledInclusion Y L = 0 := by
  simp only [pathSideMap, Preadditive.sub_comp, Category.assoc,
    labelledInclusion, Sigma.ι_comp_desc]
  change (𝔐 (pathLift L p B _) ≫
    𝔐 (TopCat.ofHom (ContinuousMap.subtypeVal (L B)))) -
    (𝔐 (pathLift L p A _) ≫
      𝔐 (TopCat.ofHom (ContinuousMap.subtypeVal (L A)))) = 0
  simp only [SSet.chainComplexMap, ← Functor.map_comp]
  change 𝔐 (TopCat.ofHom p) - 𝔐 (TopCat.ofHom p) = 0
  exact sub_self _

private theorem pathSideMap_comp (r : C(ChordInterval, ChordInterval)) :
    pathSideMap L A B (p.comp r) (fun t ↦ hp (r t)) =
      𝔐 (TopCat.ofHom r) ≫ pathSideMap L A B p hp := by
  simp only [pathSideMap, Preadditive.comp_sub, ← Category.assoc]
  simp only [SSet.chainComplexMap, ← Functor.map_comp]
  rfl

private theorem pathSideMap_edge :
    (pathSideMap L A B p hp).f 1 (simplexChain orientedEdge) =
      PolygonClass.side L B 1 (simplexChain
        ((pathLift L p B (fun t ↦ (hp t).2)).hom.comp orientedEdge)) -
      PolygonClass.side L A 1 (simplexChain
        ((pathLift L p A (fun t ↦ (hp t).1)).hom.comp orientedEdge)) := by
  simp only [pathSideMap, sub_f_apply, comp_f, ModuleCat.hom_sub,
    LinearMap.sub_apply, ModuleCat.comp_apply]
  rw [V5.map_simplexChain (pathLift L p B (fun t ↦ (hp t).2)) orientedEdge,
    V5.map_simplexChain (pathLift L p A (fun t ↦ (hp t).1)) orientedEdge]
  rfl

/-- The exact labelled degree-two cone representative of an oriented flow path. -/
def flowRepresentative : (polygonComplex Y L).X 2 :=
  -inlX (labelledInclusion Y L) 1 2 rel_two_one
    ((pathSideMap L A B p hp).f 1 (simplexChain orientedEdge))

private theorem sideMap_simplex (r : C(ChordInterval, ChordInterval)) :
    (pathSideMap L A B p hp).f 1 (simplexChain (r.comp orientedEdge)) =
      (pathSideMap L A B (p.comp r) (fun t ↦ hp (r t))).f 1
        (simplexChain orientedEdge) := by
  rw [pathSideMap_comp, comp_f, ModuleCat.comp_apply,
    V5.map_simplexChain]
  rfl

/-- Finite subdivisions of an actual labelled path have a genuine degree-three
prism. The proof constructs the filling from its source interval. -/
theorem exists_flow_subdivision_prism {k : ℕ} (a : Fin (k + 1) → ChordInterval)
    (h₀ : a 0 = 0) (h₁ : a (Fin.last k) = 1) :
    ∃ W : (polygonComplex Y L).X 3,
      flowRepresentative L A B p hp -
        ∑ i : Fin k, flowRepresentative L A B
          (p.comp (intervalSegment (a i.castSucc) (a i.succ)))
          (fun t ↦ hp (intervalSegment (a i.castSucc) (a i.succ) t)) =
        (polygonComplex Y L).d 3 2 W := by
  obtain ⟨W, hW⟩ := interval_subdivision_filling a h₀ h₁
  let P := pathSideMap L A B p hp
  refine ⟨inlX (labelledInclusion Y L) 2 3 rel_three_two (P.f 2 W), ?_⟩
  have hinc : (labelledInclusion Y L).f 2 (P.f 2 W) = 0 := by
    have h := ConcreteCategory.congr_hom
      (congrArg (fun f ↦ f.f 2) (pathSideMap_inclusion L A B p hp)) W
    exact h
  have hd : (labelledChains Y L).d 2 1 (P.f 2 W) =
      P.f 1 (simplexChain orientedEdge - ∑ i : Fin k,
        simplexChain ((intervalSegment (a i.castSucc) (a i.succ)).comp orientedEdge)) := by
    rw [← ModuleCat.comp_apply, P.comm 2 1, ModuleCat.comp_apply, hW]
  have hc : (polygonComplex Y L).d 3 2
      (inlX (labelledInclusion Y L) 2 3 rel_three_two (P.f 2 W)) =
      -inlX (labelledInclusion Y L) 1 2 rel_two_one
        ((labelledChains Y L).d 2 1 (P.f 2 W)) +
        inrX (labelledInclusion Y L) 2 ((labelledInclusion Y L).f 2 (P.f 2 W)) := by
    have hh := ConcreteCategory.congr_hom
      (inlX_d (labelledInclusion Y L) 3 2 1 rel_three_two rel_two_one) (P.f 2 W)
    exact hh
  rw [hc]
  rw [hinc, map_zero, add_zero, hd, map_sub, map_sum, map_sub, map_sum]
  simp only [P, sideMap_simplex, flowRepresentative, Finset.sum_neg_distrib, neg_sub,
    sub_neg_eq_add]
  abel

omit p hp in
/-- The representative of a collapsed flow edge is an actual labelled boundary,
even when its two decorations are distinct. -/
theorem exists_constant_flow_prism (q : Y) (hq : q ∈ L A ∩ L B) :
    ∃ W : (polygonComplex Y L).X 3,
      flowRepresentative L A B (ContinuousMap.const ChordInterval q) (fun _ ↦ hq) =
        (polygonComplex Y L).d 3 2 W := by
  let c := flowRepresentative L A B (ContinuousMap.const ChordInterval q) (fun _ ↦ hq)
  have hrep (r : C(ChordInterval, ChordInterval)) :
      flowRepresentative L A B ((ContinuousMap.const ChordInterval q).comp r)
        (fun _ ↦ hq) = c := rfl
  obtain ⟨W, hW⟩ := exists_flow_subdivision_prism L A B
    (ContinuousMap.const ChordInterval q) (fun _ ↦ hq) ![0, 0, 1] rfl rfl
  simp only [Fin.sum_univ_two, hrep] at hW
  change c - (c + c) = _ at hW
  have hc : -c = (polygonComplex Y L).d 3 2 W := by
    simpa only [sub_add_eq_sub_sub, sub_self, zero_sub] using hW
  refine ⟨-W, ?_⟩
  rw [map_neg, ← hc, neg_neg]

end Labelled

open V5

variable {V E : Type} [Fintype E] {G : Graph V E} {g : TorusPlacement E}

private theorem flowRepresentative_class (X Y : Option V2.Label)
    (p : C(ChordInterval, Dart E → UnitSphere))
    (hp : ∀ t, p t ∈ decoratedLabels G g X ∩ decoratedLabels G g Y) :
    (polygonComplex (TopCat.of (Dart E → UnitSphere)) (decoratedLabels G g)).pOpcycles 2
      (flowRepresentative (Y := TopCat.of (Dart E → UnitSphere))
        (decoratedLabels G g) X Y p hp) = flowClass X Y p hp := by
  rw [flowRepresentative, pathSideMap_edge]
  simp only [flowClass, PolygonClass.ofChains, map_zero, zero_sub, pathLift]
  rfl

/-- The full native flow class equals the sum of the classes of its subdivided
paths. This includes separately decorated copies of the same geometric support. -/
theorem flowClass_eq_sum_subintervals (X Y : Option V2.Label)
    (p : C(ChordInterval, Dart E → UnitSphere))
    (hp : ∀ t, p t ∈ decoratedLabels G g X ∩ decoratedLabels G g Y)
    {k : ℕ} (a : Fin (k + 1) → ChordInterval) (h₀ : a 0 = 0) (h₁ : a (Fin.last k) = 1) :
    flowClass X Y p hp = ∑ i : Fin k,
      flowClass X Y (p.comp (intervalSegment (a i.castSucc) (a i.succ)))
        (fun t ↦ hp (intervalSegment (a i.castSucc) (a i.succ) t)) := by
  obtain ⟨W, hW⟩ := exists_flow_subdivision_prism (Y := TopCat.of (Dart E → UnitSphere))
    (decoratedLabels G g) X Y p hp a h₀ h₁
  have h := congrArg
    ((polygonComplex (TopCat.of (Dart E → UnitSphere)) (decoratedLabels G g)).pOpcycles 2) hW
  rw [map_sub, map_sum] at h
  simp only [flowRepresentative_class] at h
  let C := polygonComplex (TopCat.of (Dart E → UnitSphere)) (decoratedLabels G g)
  have hz : C.pOpcycles 2 (C.d 3 2 W) = 0 :=
    by rw [← ModuleCat.comp_apply, HomologicalComplex.d_pOpcycles]; rfl
  rw [hz] at h
  exact sub_eq_zero.1 h

/-- A collapsed native edge contributes zero to the full decorated flow class. -/
theorem flowClass_const_eq_zero (X Y : Option V2.Label) (q : Dart E → UnitSphere)
    (hq : q ∈ decoratedLabels G g X ∩ decoratedLabels G g Y) :
    flowClass X Y (ContinuousMap.const ChordInterval q) (fun _ ↦ hq) = 0 := by
  obtain ⟨W, hW⟩ := exists_constant_flow_prism (Y := TopCat.of (Dart E → UnitSphere))
    (decoratedLabels G g) X Y q hq
  rw [← flowRepresentative_class, hW, ← ModuleCat.comp_apply,
    HomologicalComplex.d_pOpcycles]
  rfl

end JainFirst.Floer.V5_1.NativeCompactness
