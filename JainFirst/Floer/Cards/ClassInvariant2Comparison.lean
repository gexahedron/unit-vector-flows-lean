module

public import JainFirst.Floer.Cards.ClassInvariant2Chains
public import JainFirst.Floer.Cards.ClassInvariant2Cone
public import JainFirst.Floer.Cards.ClassInvariant2Map
public import JainFirst.Floer.Cards.ClassInvariant2Sides
import all JainFirst.Floer.Cards.ClassInvariant2Sides
import all JainFirst.Floer.Cards.ClassInvariant2Chains
import all JainFirst.Floer.Cards.ClassInvariant2Map
import all JainFirst.Floer.PolygonFilling
import all JainFirst.Floer.StripClass
import all JainFirst.RelativeEvaluation
import all JainFirst.StripRelativeClassSquare

/-!
# Chain comparison for changes of expanded polygon source

The labelled cone of a disc and its closed side arcs is exact in degree two. Therefore two
coned chains with the same end intervals and labelled endpoints have the same class. This
proves source invariance from a continuous change of source affine on the end intervals and
preserving each labelled side, without constructing a radial homotopy.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Convexity Function Metric Set TauCeti
open HomologicalComplex HomologicalComplex.homotopyCofiber
open scoped BigOperators ContDiff Manifold Simplicial Topology

namespace JainFirst.Floer

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of X)) Zₘ
local notation "𝔐" f:max => SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) Zₘ

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {d e : PolygonDomain n} {form : SmoothTwoForm I M}
  {D : PolygonData d form} {D' : PolygonData e form}

/-- The class of a coned map with separately specified labelled side paths. -/
def PolygonExpansion.conedClass {Y O : Type} [TopologicalSpace Y] (P : PolygonExpansion D)
    (A : O → Set Y) (label : Fin (n + 1) → O) (F : C(closedDisc, Y))
    (side : ∀ i, C(ChordInterval, A (label i))) : PolygonClass (TopCat.of Y) A :=
  PolygonClass.ofChains (X := TopCat.of Y) A ((𝔐 F).f 2 P.fundamentalChain)
    (∑ i, PolygonClass.side (X := TopCat.of Y) A (label i) 1
      (simplexChain ((side i).comp orientedEdge)))

/-- The coned class agrees with the class used in the Floer configuration definition. -/
theorem FilledPolygon.polygonClassWithLabels_eq_conedClass {O : Type} {P : PolygonExpansion D}
    (A : O → Set M) (label : Fin (n + 1) → O)
    {chord : Fin (n + 1) → C(ChordInterval, M)}
    (u : FilledPolygon P (A ∘ label) chord) :
    u.polygonClassWithLabels A label = P.conedClass A label u.map u.sideMap := by
  rw [PolygonExpansion.conedClass, u.ambientChain_eq_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of a coned class, including a possibly noninjective function on labels. -/
theorem PolygonExpansion.map_conedClass {Y Z O V : Type}
    [TopologicalSpace Y] [TopologicalSpace Z] (P : PolygonExpansion D)
    (A : O → Set Y) (B : V → Set Z) (label : Fin (n + 1) → O)
    (F : C(closedDisc, Y)) (side : ∀ i, C(ChordInterval, A (label i)))
    (f : TopCat.of Y ⟶ TopCat.of Z) (ρ : O → V)
    (hf : ∀ i, MapsTo f (A i) (B (ρ i))) :
    PolygonClass.map A B f ρ hf (P.conedClass A label F side) =
      P.conedClass B (ρ ∘ label) (f.hom.comp F) (fun i ↦
        (PolygonClass.labelRestriction A B f ρ hf (label i)).hom.comp (side i)) := by
  simp only [PolygonExpansion.conedClass, PolygonClass.map_ofChains]
  apply congrArg₂ (PolygonClass.ofChains (X := TopCat.of Z) B)
  · have hcomp : 𝔐 F ≫ 𝔐 f.hom = 𝔐 (f.hom.comp F) := by
      simp only [SSet.chainComplexMap, ← Functor.map_comp]
      rfl
    exact (ConcreteCategory.congr_hom (congrArg (fun g ↦ g.f 2) hcomp)
      P.fundamentalChain)
  · simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [PolygonClass.labelledMap_side A B f ρ hf (label i) 1]
    apply congrArg (PolygonClass.side (X := TopCat.of Z) B (ρ (label i)) 1)
    exact chainComplexMap_squareSimplexChain _ _

private theorem side_d {Y O : Type} [TopologicalSpace Y] (A : O → Set Y) (i : O)
    (l : (Cₛ (A i)).X 1) :
    (labelledChains (TopCat.of Y) A).d 1 0 (PolygonClass.side (X := TopCat.of Y) A i 1 l) =
      PolygonClass.side (X := TopCat.of Y) A i 0 ((Cₛ (A i)).d 1 0 l) :=
  ConcreteCategory.congr_hom ((Sigma.ι (fun j ↦ Cₛ (A j)) i).comm 1 0) l

private theorem inclusion_side_simplex {Y O : Type} [TopologicalSpace Y] (A : O → Set Y)
    (i : O) (side : C(ChordInterval, A i)) :
    (labelledInclusion (TopCat.of Y) A).f 1
        (PolygonClass.side (X := TopCat.of Y) A i 1 (simplexChain (side.comp orientedEdge))) =
      simplexChain ((ContinuousMap.subtypeVal (A i)).comp (side.comp orientedEdge)) := by
  rw [← ModuleCat.comp_apply, PolygonClass.side_labelledInclusion]
  exact chainComplexMap_squareSimplexChain _ _

set_option backward.isDefEq.respectTransparency false in
/-- The boundary of a coned class consists of its end chains and labelled side endpoints. -/
theorem PolygonExpansion.boundary_conedClass {Y O : Type} [TopologicalSpace Y]
    (P : PolygonExpansion D) (A : O → Set Y) (label : Fin (n + 1) → O)
    (F : C(closedDisc, Y)) (side : ∀ i, C(ChordInterval, A (label i)))
    (hside : ∀ i t, (side i t : Y) = F (boundaryInclusion (P.sideArc i t))) :
    PolygonClass.boundary (X := TopCat.of Y) A (P.conedClass A label F side) =
      inrX (labelledInclusion (TopCat.of Y) A) 1
          (∑ i, simplexChain (F.comp (boundaryInclusion.comp
            ((boundaryArc (P.beginAngle i) (P.endAngle i)).comp orientedEdge)))) +
        inlX (labelledInclusion (TopCat.of Y) A) 0 1 rfl
          (∑ i, PolygonClass.side (X := TopCat.of Y) A (label i) 0
            (simplexChain (ContinuousMap.const _ (side i 1)) -
              simplexChain (ContinuousMap.const _ (side i 0)))) := by
  have hcomm := ConcreteCategory.congr_hom ((𝔐 F).comm 2 1) P.fundamentalChain
  have hpath (i : Fin (n + 1)) :
      (ContinuousMap.subtypeVal (A (label i))).comp ((side i).comp orientedEdge) =
        F.comp (boundaryInclusion.comp ((P.sideArc i).comp orientedEdge)) := by
    ext t
    exact hside i (orientedEdge t)
  rw [PolygonExpansion.conedClass, PolygonClass.boundary_ofChains]
  rw [show (Cₛ Y).d 2 1 ((𝔐 F).f 2 P.fundamentalChain) =
    (𝔐 F).f 1 ((Cₛ closedDisc).d 2 1 P.fundamentalChain) from hcomm,
    P.d_fundamentalChain]
  simp only [map_sum, map_add]
  have hinc (i : Fin (n + 1)) := inclusion_side_simplex A (label i) (side i)
  have hd (i : Fin (n + 1)) := side_d A (label i)
    (simplexChain ((side i).comp orientedEdge))
  simp only [hinc, hd, d_simplexChain_path, hpath]
  have hmap (a : C(ChordInterval, discBoundary)) :
      (𝔐 F).f 1 (simplexChain (boundaryInclusion.comp (a.comp orientedEdge))) =
        simplexChain (F.comp (boundaryInclusion.comp (a.comp orientedEdge))) :=
    chainComplexMap_squareSimplexChain _ _
  simp only [hmap, Finset.sum_add_distrib, add_sub_cancel_left, map_sum]

/-- A map of expanded sources, with each side landing in the corresponding target side,
defines a source class in the labelled cone of the target disc. -/
def PolygonExpansion.sourceClass (P : PolygonExpansion D) (Q : PolygonExpansion D')
    (φ : C(closedDisc, closedDisc))
    (hside : ∀ i t, φ (boundaryInclusion (P.sideArc i t)) ∈ Q.sideSet i) :
    PolygonClass (TopCat.of closedDisc) Q.sideSet :=
  P.conedClass Q.sideSet id φ (fun i ↦
    ⟨fun t ↦ ⟨φ (boundaryInclusion (P.sideArc i t)), hside i t⟩,
      (φ.continuous.comp (boundaryInclusion.continuous.comp
        (P.sideArc i).continuous)).subtype_mk _⟩)

/-- The coned source class is unchanged by a continuous change of source that is affine
on the end intervals and preserves each side. No homotopy or homology identity is assumed. -/
theorem PolygonExpansion.sourceClass_eq (P : PolygonExpansion D) (Q : PolygonExpansion D')
    (φ : C(closedDisc, closedDisc))
    (hside : ∀ i t, φ (boundaryInclusion (P.sideArc i t)) ∈ Q.sideSet i)
    (hend : ∀ i t, φ (boundaryInclusion (boundaryArc (P.beginAngle i) (P.endAngle i) t)) =
      boundaryInclusion (boundaryArc (Q.beginAngle i) (Q.endAngle i) t)) :
    P.sourceClass Q φ hside =
      Q.sourceClass Q (ContinuousMap.id _) (fun i t ↦ (Q.sideParam i t).property) := by
  apply polygonClass_boundary_injective_of_contractibleSpace (X := TopCat.of closedDisc)
    Q.sideSet
  have hterminal (i : Fin (n + 1)) : φ (boundaryInclusion (P.sideArc i 1)) =
      boundaryInclusion (Q.sideArc i 1) := by
    rw [P.sideArc_one, Q.sideArc_one]
    exact hend i 0
  have hinitial (i : Fin (n + 1)) : φ (boundaryInclusion (P.sideArc i 0)) =
      boundaryInclusion (Q.sideArc i 0) := by
    rw [P.sideArc_zero, Q.sideArc_zero]
    exact hend _ 1
  unfold PolygonExpansion.sourceClass
  rw [P.boundary_conedClass _ _ _ _ (fun _ _ ↦ rfl),
    Q.boundary_conedClass _ _ _ _ (fun _ _ ↦ rfl)]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ext t
    exact congrArg Subtype.val (hend i (orientedEdge t))
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (PolygonClass.side (X := TopCat.of closedDisc) Q.sideSet i 0)
    apply congrArg₂ (· - ·)
    · apply congrArg simplexChain
      exact ContinuousMap.ext (fun _ ↦ Subtype.ext (hterminal i))
    · apply congrArg simplexChain
      exact ContinuousMap.ext (fun _ ↦ Subtype.ext (hinitial i))

/-- **Chain comparison for a change of source.** A continuous change of source affine on
the end intervals and preserving each side identifies the labelled polygon classes whenever
the filled maps are related by composition. The three geometric hypotheses are explicit. -/
theorem FilledPolygon.polygonClassWithLabels_eq_of_sourceChange {O : Type}
    {P : PolygonExpansion D} {Q : PolygonExpansion D'}
    (A : O → Set M) (label : Fin (n + 1) → O)
    {chord : Fin (n + 1) → C(ChordInterval, M)}
    (u : FilledPolygon P (A ∘ label) chord) (v : FilledPolygon Q (A ∘ label) chord)
    (φ : C(closedDisc, closedDisc))
    (hside : ∀ i t, φ (boundaryInclusion (P.sideArc i t)) ∈ Q.sideSet i)
    (hend : ∀ i t, φ (boundaryInclusion (boundaryArc (P.beginAngle i) (P.endAngle i) t)) =
      boundaryInclusion (boundaryArc (Q.beginAngle i) (Q.endAngle i) t))
    (hmap : u.map = v.map.comp φ) :
    u.polygonClassWithLabels A label = v.polygonClassWithLabels A label := by
  have hL : ∀ i, MapsTo (TopCat.ofHom v.map) (Q.sideSet i) (A (label i)) := by
    intro i z hz
    change z ∈ range (boundaryInclusion.comp (Q.sideArc i)) at hz
    obtain ⟨t, rfl⟩ := hz
    exact v.map_side i t
  let push := PolygonClass.map Q.sideSet A (TopCat.ofHom v.map) label hL
  have heq := congrArg push (P.sourceClass_eq Q φ hside hend)
  have hP : push (P.sourceClass Q φ hside) = u.polygonClassWithLabels A label := by
    dsimp only [push]
    rw [PolygonExpansion.sourceClass, P.map_conedClass,
      u.polygonClassWithLabels_eq_conedClass A label]
    change P.conedClass A label (v.map.comp φ) _ =
      P.conedClass A label u.map u.sideMap
    rw [← hmap]
    apply congrArg (P.conedClass A label u.map)
    funext i
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    exact (congrArg (fun F : C(closedDisc, M) ↦ F (boundaryInclusion (P.sideArc i t)))
      hmap).symm
  have hQ : push (Q.sourceClass Q (ContinuousMap.id _) (fun i t ↦ (Q.sideParam i t).property)) =
      v.polygonClassWithLabels A label := by
    change PolygonClass.map Q.sideSet A (TopCat.ofHom v.map) label hL
      (Q.conedClass Q.sideSet id (ContinuousMap.id _) Q.sideParam) = _
    rw [Q.map_conedClass,
      v.polygonClassWithLabels_eq_conedClass A label]
    rfl
  exact hP.symm.trans (heq.trans hQ)

end JainFirst.Floer
