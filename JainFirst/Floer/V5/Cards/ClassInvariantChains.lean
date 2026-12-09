module

public import JainFirst.Floer.V5.TreedDisks
public import JainFirst.Floer.Cards.ClassInvariant2Comparison
import all JainFirst.RelativeEvaluation
import all JainFirst.Floer.Cards.ClassInvariant2Chains
import all JainFirst.Floer.V5.TreedDisks
import all JainFirst.Floer.StripClass
import all JainFirst.StripRelativeClassSquare

/-!
# Labelled chain comparison for raw disc components

Use a separate copy of the interval for each side, rather than the image of that side in
the circle. Its chain complex is exact in degree one even for the once-around side of a
nullary vertex. The cone over these interval maps is exact in degree two. Consequently
its coned classes are determined by their labelled endpoint chains.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Convexity Function Metric Set TauCeti
open HomologicalComplex HomologicalComplex.homotopyCofiber
open scoped BigOperators ContDiff Manifold Simplicial Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace JainFirst.Floer.V5

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" Y => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of Y)) Zₘ
local notation "𝔐" f:max => SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) Zₘ

private theorem map_simplexChain {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (q : C(Y, Z)) {n : ℕ} (s : C(StdSimplex ℝ (Fin (n + 1)), Y)) :
    (𝔐 q).f n (simplexChain s) = simplexChain (q.comp s) :=
  chainComplexMap_squareSimplexChain (TopCat.ofHom q) s

private instance : ContractibleSpace ChordInterval :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

private abbrev sideChains (n : ℕ) := ∐ fun _ : Fin (n + 1) ↦ Cₛ ChordInterval

private def sideInclusion {n : ℕ} (d : PolygonDomain n) : sideChains n ⟶ Cₛ closedDisc :=
  Sigma.desc fun i ↦ 𝔐 (boundaryInclusion.comp (standardSide d i))

private abbrev sourceComplex {n : ℕ} (d : PolygonDomain n) :=
  homotopyCofiber (sideInclusion d)

private def sourceClass {n : ℕ} (d e : PolygonDomain n)
    (f : C(closedDisc, closedDisc)) (r : Fin (n + 1) → C(ChordInterval, ChordInterval)) :
    (sourceComplex e).opcycles 2 :=
  (sourceComplex e).pOpcycles 2
    (inrX (sideInclusion e) 2
      (∑ i, simplexChain (f.comp (boundarySector (standardSide d i)))) -
      inlX (sideInclusion e) 1 2 rfl
        (∑ i, (Sigma.ι (fun _ : Fin (n + 1) ↦ Cₛ ChordInterval) i).f 1
          (simplexChain ((r i).comp orientedEdge))))

private theorem sourceClass_boundary {n : ℕ} (d e : PolygonDomain n)
    (f : C(closedDisc, closedDisc)) (r : Fin (n + 1) → C(ChordInterval, ChordInterval)) :
    (sourceComplex e).fromOpcycles 2 1 (sourceClass d e f r) =
      inrX (sideInclusion e) 1
        ((Cₛ closedDisc).d 2 1
          (∑ i, simplexChain (f.comp (boundarySector (standardSide d i)))) -
          (sideInclusion e).f 1
            (∑ i, (Sigma.ι (fun _ : Fin (n + 1) ↦ Cₛ ChordInterval) i).f 1
              (simplexChain ((r i).comp orientedEdge)))) +
        inlX (sideInclusion e) 0 1 rfl
          ((sideChains n).d 1 0
            (∑ i, (Sigma.ι (fun _ : Fin (n + 1) ↦ Cₛ ChordInterval) i).f 1
              (simplexChain ((r i).comp orientedEdge)))) := by
  rw [sourceClass, ← ModuleCat.comp_apply, p_fromOpcycles]
  exact PolygonClass.cone_d_sub _ _ _

private theorem sourceBoundary_injective {n : ℕ} (e : PolygonDomain n) :
    Injective ((sourceComplex e).fromOpcycles 2 1) := by
  have hA : (sideChains n).ExactAt 1 := by
    apply exactAt_coproduct
    intro i
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact isZero_singularHomologyFunctor_of_contractibleSpace Zₘ
      (TopCat.of ChordInterval) (by decide : 1 ≠ 0)
  have hB : (Cₛ closedDisc).ExactAt 2 := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact isZero_singularHomologyFunctor_of_contractibleSpace Zₘ
      (TopCat.of closedDisc) (by decide : 2 ≠ 0)
  have h := exactAt_two_homotopyCofiber (sideInclusion e) hA hB
  let K := sourceComplex e
  have hs : (K.sc' 3 2 1).Exact :=
    (K.exactAt_iff' 3 2 1 (by simp) (by simp)).mp h
  have : Mono (K.sc' 3 2 1).fromOpcycles := hs.mono_fromOpcycles
  let q := K.opcyclesIsoSc' 3 2 1 (by simp) (by simp)
  have he : q.inv ≫ K.fromOpcycles 2 1 = (K.sc' 3 2 1).fromOpcycles :=
    K.opcyclesIsoSc'_inv_fromOpcycles 3 2 1 (by simp) (by simp)
  have hfac : K.fromOpcycles 2 1 = q.hom ≫ (K.sc' 3 2 1).fromOpcycles := by
    rw [← he, q.hom_inv_id_assoc]
  change Injective (K.fromOpcycles 2 1)
  rw [hfac]
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

private theorem cyclicSides {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    standardSide d i 1 = standardSide d (finRotate (n + 1) i) 0 := by
  apply Subtype.ext
  rw [standardSide, boundaryArc_one, standardSide, boundaryArc_zero]
  by_cases hi : i = Fin.last n
  · subst i
    simp only [finRotate_last, Fin.val_zero, ↓reduceIte]
    exact (exp_sub_two_pi _).symm
  · have hr := coe_finRotate_of_ne_last hi
    have hz : (finRotate (n + 1) i).val ≠ 0 := by omega
    simp only [hz, ↓reduceIte]
    have hi' : (⟨(finRotate (n + 1) i).val - 1, by omega⟩ : Fin (n + 1)) = i := by
      apply Fin.ext
      change (finRotate (n + 1) i).val - 1 = i.val
      omega
    rw [hi']

private theorem sideBoundary {n : ℕ}
    (r : Fin (n + 1) → C(ChordInterval, ChordInterval)) :
    (sideChains n).d 1 0
        (∑ i, (Sigma.ι (fun _ : Fin (n + 1) ↦ Cₛ ChordInterval) i).f 1
          (simplexChain ((r i).comp orientedEdge))) =
      ∑ i, (Sigma.ι (fun _ : Fin (n + 1) ↦ Cₛ ChordInterval) i).f 0
        (simplexChain (ContinuousMap.const _ (r i 1)) -
          simplexChain (ContinuousMap.const _ (r i 0))) := by
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← ModuleCat.comp_apply,
    (Sigma.ι (fun _ : Fin (n + 1) ↦ Cₛ ChordInterval) i).comm 1 0,
    ModuleCat.comp_apply, d_simplexChain_path]

private theorem sourceClass_eq {n : ℕ} (d e : PolygonDomain n)
    (f : C(closedDisc, closedDisc)) (r : Fin (n + 1) → C(ChordInterval, ChordInterval))
    (h₀ : ∀ i, r i 0 = 0) (h₁ : ∀ i, r i 1 = 1)
    (hside : ∀ i t, f (boundaryInclusion (standardSide d i t)) =
      boundaryInclusion (standardSide e i (r i t))) :
    sourceClass d e f r =
      sourceClass e e (ContinuousMap.id _) (fun _ ↦ ContinuousMap.id _) := by
  apply sourceBoundary_injective e
  have hboundary (d : PolygonDomain n) (f : C(closedDisc, closedDisc)) :
      (Cₛ closedDisc).d 2 1
          (∑ i, simplexChain (f.comp (boundarySector (standardSide d i)))) =
        ∑ i, simplexChain
          (f.comp (boundaryInclusion.comp ((standardSide d i).comp orientedEdge))) := by
    have hh := d_sum_boundarySector (standardSide d) (finRotate (n + 1)) (cyclicSides d)
    have hm := ConcreteCategory.congr_hom ((𝔐 f).comm 2 1)
      (∑ i, simplexChain (boundarySector (standardSide d i)))
    simp only [ModuleCat.comp_apply] at hm
    rw [hh] at hm
    simpa only [map_sum, map_simplexChain] using hm
  have hinc (r : Fin (n + 1) → C(ChordInterval, ChordInterval)) :
      (sideInclusion e).f 1
          (∑ i, (Sigma.ι (fun _ : Fin (n + 1) ↦ Cₛ ChordInterval) i).f 1
            (simplexChain ((r i).comp orientedEdge))) =
        ∑ i, simplexChain ((boundaryInclusion.comp (standardSide e i)).comp
          ((r i).comp orientedEdge)) := by
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← ModuleCat.comp_apply, ← comp_f, sideInclusion, Sigma.ι_comp_desc,
      map_simplexChain]
  have hs (i : Fin (n + 1)) :
      f.comp (boundaryInclusion.comp ((standardSide d i).comp orientedEdge)) =
        (boundaryInclusion.comp (standardSide e i)).comp ((r i).comp orientedEdge) := by
    ext t
    exact congrArg Subtype.val (hside i (orientedEdge t))
  rw [sourceClass_boundary d e f r,
    sourceClass_boundary e e (ContinuousMap.id _) (fun _ ↦ ContinuousMap.id _),
    hboundary d f, hboundary e (ContinuousMap.id _), hinc r,
    hinc (fun _ ↦ ContinuousMap.id _), sideBoundary r,
    sideBoundary (fun _ ↦ ContinuousMap.id _)]
  simp only [hs, h₀, h₁, ContinuousMap.id_comp, ContinuousMap.comp_assoc,
    ContinuousMap.id_apply, sub_self, map_zero, zero_add]

/-- The coned class of a raw continuous disc with its separately labelled closed sides. -/
def componentClass {Y O : Type} [TopologicalSpace Y] {n : ℕ}
    (A : O → Set Y) (label : Fin (n + 1) → O) (d : PolygonDomain n)
    (u : C(closedDisc, Y))
    (h : ∀ i t, u (boundaryInclusion (standardSide d i t)) ∈ A (label i)) :
    PolygonClass (TopCat.of Y) A :=
  PolygonClass.ofChains (X := TopCat.of Y) A
    (∑ i, simplexChain (u.comp (boundarySector (standardSide d i))))
    (∑ i, PolygonClass.side (X := TopCat.of Y) A (label i) 1
      (simplexChain ((⟨fun t ↦ ⟨u (boundaryInclusion (standardSide d i t)), h i t⟩,
        (u.continuous.comp (boundaryInclusion.continuous.comp
          (standardSide d i).continuous)).subtype_mk _⟩ :
            C(ChordInterval, A (label i))).comp orientedEdge)))

private def componentSide {Y O : Type} [TopologicalSpace Y] {n : ℕ}
    (A : O → Set Y) (label : Fin (n + 1) → O) (e : PolygonDomain n)
    (v : C(closedDisc, Y))
    (hv : ∀ i t, v (boundaryInclusion (standardSide e i t)) ∈ A (label i))
    (i : Fin (n + 1)) : C(ChordInterval, A (label i)) :=
  ⟨fun t ↦ ⟨v (boundaryInclusion (standardSide e i t)), hv i t⟩,
    (v.continuous.comp (boundaryInclusion.continuous.comp
      (standardSide e i).continuous)).subtype_mk _⟩

private def sidePush {Y O : Type} [TopologicalSpace Y] {n : ℕ}
    (A : O → Set Y) (label : Fin (n + 1) → O) (e : PolygonDomain n)
    (v : C(closedDisc, Y))
    (hv : ∀ i t, v (boundaryInclusion (standardSide e i t)) ∈ A (label i)) :
    sideChains n ⟶ labelledChains (TopCat.of Y) A :=
  Sigma.desc fun i ↦ 𝔐 (componentSide A label e v hv i) ≫
    Sigma.ι (fun j ↦ Cₛ (A j)) (label i)

private theorem sidePush_comm {Y O : Type} [TopologicalSpace Y] {n : ℕ}
    (A : O → Set Y) (label : Fin (n + 1) → O) (e : PolygonDomain n)
    (v : C(closedDisc, Y))
    (hv : ∀ i t, v (boundaryInclusion (standardSide e i t)) ∈ A (label i)) :
    sidePush A label e v hv ≫ labelledInclusion (TopCat.of Y) A =
      sideInclusion e ≫ 𝔐 v := by
  apply Sigma.hom_ext
  intro i
  simp only [sidePush, sideInclusion, labelledInclusion, Sigma.ι_comp_desc_assoc,
    Category.assoc, Sigma.ι_comp_desc]
  change 𝔐 (componentSide A label e v hv i) ≫ 𝔐 (ContinuousMap.subtypeVal (A (label i))) =
    𝔐 (boundaryInclusion.comp (standardSide e i)) ≫ 𝔐 v
  simp only [SSet.chainComplexMap, ← Functor.map_comp]
  rfl

private def componentPush {Y O : Type} [TopologicalSpace Y] {n : ℕ}
    (A : O → Set Y) (label : Fin (n + 1) → O) (e : PolygonDomain n)
    (v : C(closedDisc, Y))
    (hv : ∀ i t, v (boundaryInclusion (standardSide e i t)) ∈ A (label i)) :
    sourceComplex e ⟶ polygonComplex (TopCat.of Y) A :=
  mapArrowHom (sideInclusion e) (labelledInclusion (TopCat.of Y) A)
    (fun j ↦ ⟨j + 1, rfl⟩)
    (Arrow.homMk' (sidePush A label e v hv) (𝔐 v) (sidePush_comm A label e v hv))

private theorem push_sourceClass {Y O : Type} [TopologicalSpace Y] {n : ℕ}
    (A : O → Set Y) (label : Fin (n + 1) → O) (d e : PolygonDomain n)
    (v : C(closedDisc, Y))
    (hv : ∀ i t, v (boundaryInclusion (standardSide e i t)) ∈ A (label i))
    (f : C(closedDisc, closedDisc)) (r : Fin (n + 1) → C(ChordInterval, ChordInterval))
    (hside : ∀ i t, f (boundaryInclusion (standardSide d i t)) =
      boundaryInclusion (standardSide e i (r i t))) :
    opcyclesMap (componentPush A label e v hv) 2 (sourceClass d e f r) =
      componentClass A label d (v.comp f) (fun i t ↦ by
        change v (f (boundaryInclusion (standardSide d i t))) ∈ A (label i)
        rw [hside]
        exact hv i (r i t)) := by
  let q := componentPush A label e v hv
  let a := sideInclusion e
  let b := labelledInclusion (TopCat.of Y) A
  have hi : inrX a 2 ≫ q.f 2 = (𝔐 v).f 2 ≫ inrX b 2 :=
    inrX_mapArrowHom_f _ _ _ _ 2
  have hl : inlX a 1 2 rfl ≫ q.f 2 = (sidePush A label e v hv).f 1 ≫ inlX b 1 2 rfl :=
    inlX_mapArrowHom_f _ _ _ _ 1 2 rfl
  have hi' (c : (Cₛ closedDisc).X 2) :
      q.f 2 (inrX a 2 c) = inrX b 2 ((𝔐 v).f 2 c) :=
    ConcreteCategory.congr_hom hi c
  have hl' (l : (sideChains n).X 1) :
      q.f 2 (inlX a 1 2 rfl l) = inlX b 1 2 rfl ((sidePush A label e v hv).f 1 l) :=
    ConcreteCategory.congr_hom hl l
  rw [sourceClass, ← ModuleCat.comp_apply, p_opcyclesMap, ModuleCat.comp_apply]
  change (polygonComplex (TopCat.of Y) A).pOpcycles 2
    (q.f 2 (inrX a 2 _ - inlX a 1 2 rfl _)) = _
  unfold componentClass PolygonClass.ofChains
  apply congrArg ((polygonComplex (TopCat.of Y) A).pOpcycles 2)
  rw [map_sub, hi', hl']
  apply congrArg₂ (· - ·)
  · apply congrArg (inrX b 2)
    simp only [map_sum, map_simplexChain]
    rfl
  · apply congrArg (inlX b 1 2 rfl)
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← ModuleCat.comp_apply, ← comp_f, sidePush, Sigma.ι_comp_desc]
    change PolygonClass.side (X := TopCat.of Y) A (label i) 1
      ((𝔐 (componentSide A label e v hv i)).f 1 (simplexChain ((r i).comp orientedEdge))) = _
    rw [map_simplexChain]
    congr 2
    ext t
    exact congrArg v (hside i (orientedEdge t)).symm

/-- A continuous source change preserving each oriented side up to endpoint-preserving
interval reparametrization preserves the actual labelled coned disc class. -/
theorem componentClass_eq_of_sourceChange {Y O : Type} [TopologicalSpace Y] {n : ℕ}
    (A : O → Set Y) (label : Fin (n + 1) → O) (d e : PolygonDomain n)
    (u v : C(closedDisc, Y))
    (hu : ∀ i t, u (boundaryInclusion (standardSide d i t)) ∈ A (label i))
    (hv : ∀ i t, v (boundaryInclusion (standardSide e i t)) ∈ A (label i))
    (f : C(closedDisc, closedDisc)) (r : Fin (n + 1) → C(ChordInterval, ChordInterval))
    (h₀ : ∀ i, r i 0 = 0) (h₁ : ∀ i, r i 1 = 1)
    (hside : ∀ i t, f (boundaryInclusion (standardSide d i t)) =
      boundaryInclusion (standardSide e i (r i t))) (hmap : u = v.comp f) :
    componentClass A label d u hu = componentClass A label e v hv := by
  have heq := congrArg (opcyclesMap (componentPush A label e v hv) 2)
    (sourceClass_eq d e f r h₀ h₁ hside)
  rw [push_sourceClass A label d e v hv f r hside,
    push_sourceClass A label e e v hv (ContinuousMap.id _)
    (fun _ ↦ ContinuousMap.id _) (fun _ _ ↦ rfl)] at heq
  subst u
  exact heq

end JainFirst.Floer.V5
