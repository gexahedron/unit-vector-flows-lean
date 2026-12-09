module

public import JainFirst.Floer.V5_1.ClassInvariant
import all JainFirst.Floer.V5.Cards.ClassInvariantFlows
import all JainFirst.Floer.V5.Cards.ClassInvariantChains
import all JainFirst.Floer.Cards.ClassInvariant2Comparison
import all JainFirst.Floer.Cards.ClassInvariant2Chains
import all JainFirst.Floer.StripClass
import all JainFirst.StripRelativeClassSquare
import all JainFirst.Floer.V5_1.Native
import all JainFirst.RelativeEvaluation

/-!
# Actual labelled classes under subdivision of native flow edges

Cutting a compactified native path at any point adds its two actual labelled classes.
The proof uses the contractible interval as a universal source and pushes its chain
identity to the ambient sphere product. The two decorations remain separate even
when their geometric supports agree. A constant edge has class zero, and a native
tree's class is unchanged by replacing one used flow contribution by its two pieces.

These are exact identities for the paths present in native configurations. They do
not assert existence of a glued configuration, a class-preserving disc surgery, or
an exhaustive list of boundary strata.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Convexity Function Set TauCeti
open HomologicalComplex.homotopyCofiber
open scoped BigOperators Classical ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.Floer.V5.NativeGluing

private theorem map_pathSimplex {Y Z : TopCat.{0}} (q : Y ⟶ Z) {n : ℕ}
    (s : C(StdSimplex ℝ (Fin (n + 1)), Y)) :
    (SSet.chainComplexMap (TopCat.toSSet.map q) (ModuleCat.of ℤ ℤ)).f n (simplexChain s) =
      simplexChain (q.hom.comp s) :=
  chainComplexMap_squareSimplexChain q s

private def labelledPathClass {Y O : Type} [TopologicalSpace Y]
    (A : O → Set Y) (a b : O) (p : C(ChordInterval, Y))
    (h : ∀ t, p t ∈ A a ∩ A b) : PolygonClass (TopCat.of Y) A :=
  PolygonClass.ofChains (X := TopCat.of Y) A 0
    (PolygonClass.side (X := TopCat.of Y) A b 1 (simplexChain
      ((⟨fun t ↦ ⟨p t, (h t).2⟩, p.continuous.subtype_mk _⟩ :
        C(ChordInterval, A b)).comp orientedEdge)) -
      PolygonClass.side (X := TopCat.of Y) A a 1 (simplexChain
        ((⟨fun t ↦ ⟨p t, (h t).1⟩, p.continuous.subtype_mk _⟩ :
          C(ChordInterval, A a)).comp orientedEdge)))

private theorem labelledPathClass_boundary {Y O : Type} [TopologicalSpace Y]
    (A : O → Set Y) (a b : O) (p : C(ChordInterval, Y))
    (h : ∀ t, p t ∈ A a ∩ A b) :
    PolygonClass.boundary (X := TopCat.of Y) A (labelledPathClass A a b p h) =
      inlX (labelledInclusion (TopCat.of Y) A) 0 1 rfl
        (PolygonClass.side (X := TopCat.of Y) A b 0
          (simplexChain (ContinuousMap.const _ (⟨p 1, (h 1).2⟩ : A b)) -
            simplexChain (ContinuousMap.const _ (⟨p 0, (h 0).2⟩ : A b))) -
          PolygonClass.side (X := TopCat.of Y) A a 0
          (simplexChain (ContinuousMap.const _ (⟨p 1, (h 1).1⟩ : A a)) -
            simplexChain (ContinuousMap.const _ (⟨p 0, (h 0).1⟩ : A a)))) := by
  let pa : C(ChordInterval, A a) :=
    ⟨fun t ↦ ⟨p t, (h t).1⟩, p.continuous.subtype_mk _⟩
  let pb : C(ChordInterval, A b) :=
    ⟨fun t ↦ ⟨p t, (h t).2⟩, p.continuous.subtype_mk _⟩
  have hia : (labelledInclusion (TopCat.of Y) A).f 1
      (PolygonClass.side (X := TopCat.of Y) A a 1 (simplexChain (pa.comp orientedEdge))) =
        simplexChain (p.comp orientedEdge) := inclusion_side_simplex (Y := Y) A a pa
  have hib : (labelledInclusion (TopCat.of Y) A).f 1
      (PolygonClass.side (X := TopCat.of Y) A b 1 (simplexChain (pb.comp orientedEdge))) =
        simplexChain (p.comp orientedEdge) := inclusion_side_simplex (Y := Y) A b pb
  have hda := side_d (Y := Y) A a (simplexChain (pa.comp orientedEdge))
  have hdb := side_d (Y := Y) A b (simplexChain (pb.comp orientedEdge))
  rw [labelledPathClass, PolygonClass.boundary_ofChains, map_zero]
  change inrX (labelledInclusion (TopCat.of Y) A) 1
    (0 - (labelledInclusion (TopCat.of Y) A).f 1
      (PolygonClass.side (X := TopCat.of Y) A b 1 (simplexChain (pb.comp orientedEdge)) -
        PolygonClass.side (X := TopCat.of Y) A a 1 (simplexChain (pa.comp orientedEdge)))) +
    inlX (labelledInclusion (TopCat.of Y) A) 0 1 rfl
    ((labelledChains (TopCat.of Y) A).d 1 0
      (PolygonClass.side (X := TopCat.of Y) A b 1 (simplexChain (pb.comp orientedEdge)) -
        PolygonClass.side (X := TopCat.of Y) A a 1 (simplexChain (pa.comp orientedEdge)))) = _
  simp only [map_sub, map_zero, hib, hia, hdb, hda, d_simplexChain_path,
    sub_self, zero_add]
  rfl

/-- The first part of an oriented interval, rescaled to the standard interval. -/
def prefixParameter (θ : ChordInterval) : C(ChordInterval, ChordInterval) :=
  ⟨fun t ↦ ⟨(θ : ℝ) * t, mul_nonneg θ.property.1 t.property.1, by
      nlinarith [θ.property.1, θ.property.2, t.property.1, t.property.2]⟩,
    (continuous_const.mul continuous_subtype_val).subtype_mk _⟩

/-- The second part of an oriented interval, with its original direction. -/
def suffixParameter (θ : ChordInterval) : C(ChordInterval, ChordInterval) :=
  ⟨fun t ↦ ⟨(θ : ℝ) + (1 - θ) * t,
      add_nonneg θ.property.1 (mul_nonneg (sub_nonneg.mpr θ.property.2) t.property.1), by
      nlinarith [θ.property.1, θ.property.2, t.property.1, t.property.2]⟩,
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _⟩

private theorem prefixParameter_zero (θ : ChordInterval) : prefixParameter θ 0 = 0 := by
  apply Subtype.ext
  change (θ : ℝ) * 0 = 0
  exact mul_zero _

private theorem prefixParameter_one (θ : ChordInterval) : prefixParameter θ 1 = θ := by
  apply Subtype.ext
  change (θ : ℝ) * 1 = θ
  exact mul_one _

private theorem suffixParameter_zero (θ : ChordInterval) : suffixParameter θ 0 = θ := by
  apply Subtype.ext
  change (θ : ℝ) + (1 - θ) * 0 = θ
  ring

private theorem suffixParameter_one (θ : ChordInterval) : suffixParameter θ 1 = 1 := by
  apply Subtype.ext
  change (θ : ℝ) + (1 - θ) * 1 = 1
  ring

private theorem interval_pathClass_split (θ : ChordInterval) :
    let A : Fin 2 → Set ChordInterval := fun _ ↦ univ
    labelledPathClass A 0 1 (ContinuousMap.id _) (fun _ ↦ by constructor <;> trivial) =
      labelledPathClass A 0 1 (prefixParameter θ) (fun t ↦ ⟨mem_univ _, mem_univ _⟩) +
        labelledPathClass A 0 1 (suffixParameter θ) (fun t ↦ ⟨mem_univ _, mem_univ _⟩) := by
  let A : Fin 2 → Set ChordInterval := fun _ ↦ univ
  let : ContractibleSpace ChordInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  apply @polygonClass_boundary_injective_of_contractibleSpace (Fin 2) inferInstance
    (TopCat.of ChordInterval) inferInstance A
    (fun _ ↦ (Homeomorph.Set.univ _).contractibleSpace)
  rw [map_add, labelledPathClass_boundary, labelledPathClass_boundary,
    labelledPathClass_boundary]
  simp only [ContinuousMap.id_apply,
    prefixParameter_zero, prefixParameter_one, suffixParameter_zero, suffixParameter_one]
  simp only [map_sub]
  abel

private theorem map_interval_pathClass {Y O : Type} [TopologicalSpace Y]
    (A : O → Set Y) (a b : O) (p : C(ChordInterval, Y))
    (hp : ∀ t, p t ∈ A a ∩ A b)
    (s : C(ChordInterval, ChordInterval)) :
    let B : Fin 2 → Set ChordInterval := fun _ ↦ univ
    let label : Fin 2 → O := fun i ↦ if i = 0 then a else b
    ∃ hmap : ∀ i, MapsTo (TopCat.ofHom p) (B i) (A (label i)),
      PolygonClass.map (X := TopCat.of ChordInterval) (Y := TopCat.of Y)
        B A (TopCat.ofHom p) label hmap
        (labelledPathClass B 0 1 s (fun _ ↦ ⟨mem_univ _, mem_univ _⟩)) =
          labelledPathClass A a b (p.comp s) (fun t ↦ hp (s t)) := by
  let B : Fin 2 → Set ChordInterval := fun _ ↦ univ
  let label : Fin 2 → O := fun i ↦ if i = 0 then a else b
  have hmap : ∀ i, MapsTo (TopCat.ofHom p) (B i) (A (label i)) := by
    intro i t _
    fin_cases i
    · exact (hp t).1
    · exact (hp t).2
  refine ⟨hmap, ?_⟩
  rw [labelledPathClass, PolygonClass.map_ofChains, map_zero, map_sub,
    PolygonClass.labelledMap_side B A (TopCat.ofHom p) label hmap 1 1,
    PolygonClass.labelledMap_side B A (TopCat.ofHom p) label hmap 0 1,
    map_pathSimplex
      (PolygonClass.labelRestriction B A (TopCat.ofHom p) label hmap 1),
    map_pathSimplex
      (PolygonClass.labelRestriction B A (TopCat.ofHom p) label hmap 0)]
  rfl

private theorem pathClass_split {Y O : Type} [TopologicalSpace Y]
    (A : O → Set Y) (a b : O) (p : C(ChordInterval, Y))
    (hp : ∀ t, p t ∈ A a ∩ A b) (θ : ChordInterval) :
    labelledPathClass A a b p hp =
      labelledPathClass A a b (p.comp (prefixParameter θ))
          (fun t ↦ hp (prefixParameter θ t)) +
        labelledPathClass A a b (p.comp (suffixParameter θ))
          (fun t ↦ hp (suffixParameter θ t)) := by
  let B : Fin 2 → Set ChordInterval := fun _ ↦ univ
  let label : Fin 2 → O := fun i ↦ if i = 0 then a else b
  obtain ⟨hmap, hid⟩ := map_interval_pathClass A a b p hp (ContinuousMap.id _)
  obtain ⟨_, hpre⟩ := map_interval_pathClass A a b p hp (prefixParameter θ)
  obtain ⟨_, hsuf⟩ := map_interval_pathClass A a b p hp (suffixParameter θ)
  have h := congrArg (PolygonClass.map (X := TopCat.of ChordInterval) (Y := TopCat.of Y)
    B A (TopCat.ofHom p) label hmap)
    (interval_pathClass_split θ)
  rw [map_add, hid, hpre, hsuf] at h
  exact h

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E}

omit [Fintype V] in
/-- Subdivision of an actual oriented compactified flow adds both labelled side classes.
The cut can be at an endpoint, and the two decorations need not be equal. -/
theorem flowClass_split (X Y : Option V2.Label)
    (p : C(ChordInterval, Dart E → UnitSphere))
    (hp : ∀ t, p t ∈ decoratedLabels G g X ∩ decoratedLabels G g Y)
    (θ : ChordInterval) :
    flowClass X Y p hp =
      flowClass X Y (p.comp (prefixParameter θ)) (fun t ↦ hp (prefixParameter θ t)) +
        flowClass X Y (p.comp (suffixParameter θ)) (fun t ↦ hp (suffixParameter θ t)) :=
  pathClass_split (decoratedLabels G g) X Y p hp θ

omit [Fintype V] in
/-- A collapsed native edge has zero actual class even for distinct decorations. -/
theorem flowClass_const (X Y : Option V2.Label) (a : Dart E → UnitSphere)
    (ha : a ∈ decoratedLabels G g X ∩ decoratedLabels G g Y) :
    flowClass X Y (ContinuousMap.const _ a) (fun _ ↦ ha) = 0 := by
  have h := flowClass_split X Y (ContinuousMap.const _ a) (fun _ ↦ ha) 0
  simp only [ContinuousMap.const_comp] at h
  have heq : flowClass X Y (ContinuousMap.const _ a) (fun _ ↦ ha) + 0 =
      flowClass X Y (ContinuousMap.const _ a) (fun _ ↦ ha) +
        flowClass X Y (ContinuousMap.const _ a) (fun _ ↦ ha) := by
    simpa only [add_zero] using h
  exact (add_left_cancel heq).symm

variable (D : HybridFloerGeometry G g) (K : V5_1.InteriorHamiltonians (E := E))
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (F : FlowData (V := V) (E := E))

/-- Every physical path of a native tree lies in its two actual decorated supports. -/
theorem treePath_mem {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u : V5_1.TreeConfiguration D K φ F X x z) (p : u.val.shape.Port)
    (t : ChordInterval) : u.val.path p t ∈
      decoratedLabels G g (u.val.shape.left X p) ∩
        decoratedLabels G g (u.val.shape.right X p) := by
  have h := u.property
  dsimp only [V5_1.IsTreedSolution] at h
  exact h.2.2.2.1 p t

/-- The actual disc contribution of a native tree. Its definition reads the marked
continuous maps and their separately decorated closed side arcs. -/
def treeDiscClass {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u : V5_1.TreeConfiguration D K φ F X x z) : HybridClass (G := G) (g := g) := by
  have hside : TreedOnSides (G := G) (g := g) X u.val := by
    have h := u.property
    dsimp only [V5_1.IsTreedSolution] at h
    exact h.2.1
  exact ∑ v, componentClass (decoratedLabels G g)
    (FloerGeometry.sideLabels (X ∘ u.val.shape.position v)) (u.val.domain v)
      (u.val.map v) (hside v)

/-- The native class decomposes into its actual discs and all used compactified paths. -/
theorem treeClass_eq_disc_add_flows {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u : V5_1.TreeConfiguration D K φ F X x z) :
    V5_1.treeClass D K φ F u = treeDiscClass D K φ F u +
      ∑ p : u.val.shape.Port, if u.val.shape.Used p then
        flowClass (u.val.shape.left X p) (u.val.shape.right X p)
          (u.val.path p) (treePath_mem D K φ F u p) else 0 := by
  rfl

/-- Cutting a specified used native edge replaces precisely its contribution by two
actual path classes. Every other component and edge keeps its original class. -/
theorem treeClass_split_flow {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u : V5_1.TreeConfiguration D K φ F X x z) (p : u.val.shape.Port)
    (hp : u.val.shape.Used p) (θ : ChordInterval) :
    V5_1.treeClass D K φ F u = treeDiscClass D K φ F u +
      (∑ q ∈ Finset.univ.erase p, if u.val.shape.Used q then
        flowClass (u.val.shape.left X q) (u.val.shape.right X q)
          (u.val.path q) (treePath_mem D K φ F u q) else 0) +
      flowClass (u.val.shape.left X p) (u.val.shape.right X p)
        ((u.val.path p).comp (prefixParameter θ))
          (fun t ↦ treePath_mem D K φ F u p (prefixParameter θ t)) +
      flowClass (u.val.shape.left X p) (u.val.shape.right X p)
        ((u.val.path p).comp (suffixParameter θ))
          (fun t ↦ treePath_mem D K φ F u p (suffixParameter θ t)) := by
  classical
  rw [treeClass_eq_disc_add_flows D K φ F u,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
  simp only [hp, ↓reduceIte]
  rw [flowClass_split _ _ (u.val.path p) (treePath_mem D K φ F u p) θ]
  abel

end JainFirst.Floer.V5.NativeGluing
