module

import JainFirst.Floer.Cards.ClassInvariant2Sides
import JainFirst.NativeInterface.V2.BlockPolygonSourceTransport
import JainFirst.PinchedStripHomotopySource
import JainFirst.Unconditional.Polygon.Recover.ValueEndDecay
import Mathlib.Topology.MetricSpace.HausdorffDistance
import all JainFirst.Floer.Cards.ClassInvariant3Collars
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Unconditional.Polygon.Chart.NativeChart
public import JainFirst.Floer.Cards.ClassInvariant2Comparison
public import JainFirst.Floer.NormalizedPolygonClass
public import JainFirst.Floer.PolygonExpandedFamily
public import JainFirst.NativeInterface.PolygonValueEndLimit
public import JainFirst.Unconditional.Polygon.Capping.SelectedLocalModel
public import JainFirst.Unconditional.Polygon.Index.CentreParity
public import JainFirst.Unconditional.Polygon.Orbit.SelectedTube
public import JainFirst.Unconditional.Polygon.Regular.Node

/-!
# The relative class and fixed-domain index on the native polygon cover

The displacement in a native chart gives a labelled homotopy fixing the full
end arcs of the expanded disc. The exact end coordinates align the expanded
sources. The representative and the native centre consequently have the same
normalized integral class, and the good-region Fredholm comparison gives
integer index equality at every zero.
-/

public noncomputable section

/-!
# Homotopy of filled polygon classes

A homotopy preserving the labelled sides and fixing the end arcs factors
through a contractible source with literally shared end arcs.
-/

open CategoryTheory Function Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private abbrev Tapered {X : Type} (r : X → ℝ) :=
  {q : X × ℝ // 0 ≤ q.2 ∧ q.2 ≤ r q.1}

private theorem tapered_contractible {X : Type} [TopologicalSpace X] [ContractibleSpace X]
    (r : X → ℝ) (hr : ∀ x, 0 ≤ r x) :
    ContractibleSpace (Tapered r) := by
  let pr : C(Tapered r, X) :=
    ⟨fun q ↦ q.val.1, continuous_fst.comp continuous_subtype_val⟩
  let z : C(X, Tapered r) := ⟨fun x ↦ ⟨(x, 0), le_rfl, hr x⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩
  let H : (z.comp pr).Homotopy (ContinuousMap.id (Tapered r)) :=
    { toFun := fun p ↦ ⟨(p.2.val.1, (p.1 : ℝ) * p.2.val.2),
        mul_nonneg p.1.property.1 p.2.property.1,
        (mul_le_of_le_one_left p.2.property.1 p.1.property.2).trans p.2.property.2⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        fun_prop
      map_zero_left := by
        intro q
        apply Subtype.ext
        apply Prod.ext
        · rfl
        change (0 : ℝ) * q.val.2 = 0
        exact zero_mul _
      map_one_left := by
        intro q
        apply Subtype.ext
        apply Prod.ext
        · rfl
        change (1 : ℝ) * q.val.2 = q.val.2
        exact one_mul _ }
  exact ContinuousMap.HomotopyEquiv.contractibleSpace
    { toFun := pr
      invFun := z
      left_inv := ⟨H⟩
      right_inv := by
        have h : pr.comp z = ContinuousMap.id X := ContinuousMap.ext fun _ ↦ rfl
        rw [h] }

private def taperedSide {X : Type} {r : X → ℝ} (S : Set X) : Set (Tapered r) :=
  {q | q.val.1 ∈ S}

private def taperedSideHomeomorph {X : Type} [TopologicalSpace X]
    (r : X → ℝ) (S : Set X) : taperedSide (r := r) S ≃ₜ Tapered (r ∘ (Subtype.val : S → X)) where
  toFun q := ⟨(⟨q.val.val.1, q.property⟩, q.val.val.2), q.val.property⟩
  invFun q := ⟨⟨(q.val.1.val, q.val.2), q.property⟩, q.val.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      fun_prop
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    fun_prop

private def taper {X : Type} [TopologicalSpace X]
    (r : X → ℝ) (hr : Continuous r) (hpos : ∀ x, 0 ≤ r x) :
    C(ChordInterval × X, Tapered r) :=
  ⟨fun p ↦ ⟨(p.2, r p.2 * (p.1 : ℝ)), mul_nonneg (hpos _) p.1.property.1,
      by simpa only [mul_one] using mul_le_mul_of_nonneg_left p.1.property.2 (hpos _)⟩,
    (continuous_snd.prodMk
      ((hr.comp continuous_snd).mul (continuous_subtype_val.comp continuous_fst))).subtype_mk _⟩

private theorem taper_surjective {X : Type} [TopologicalSpace X]
    (r : X → ℝ) (hr : Continuous r) (hpos : ∀ x, 0 ≤ r x) :
    Surjective (taper r hr hpos) := by
  rintro ⟨⟨x, y⟩, hy, hx⟩
  by_cases hz : r x = 0
  · have hy' : y = 0 := le_antisymm (hz ▸ hx) hy
    refine ⟨(0,x), Subtype.ext (Prod.ext rfl ?_)⟩
    change r x * (0 : ℝ) = y
    rw [mul_zero, hy']
  · have hp : 0 < r x := lt_of_le_of_ne (hpos x) (Ne.symm hz)
    refine ⟨(⟨y / r x, div_nonneg hy hp.le, (div_le_one hp).2 hx⟩, x),
      Subtype.ext (Prod.ext rfl ?_)⟩
    change r x * (y / r x) = y
    rw [← mul_div_assoc, mul_div_cancel_left₀ y hz]

private theorem exists_taperedFactor {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] (r : X → ℝ) (hr : Continuous r) (hpos : ∀ x, 0 ≤ r x)
    (H : C(ChordInterval × X, Y))
    (hFixed : ∀ x, r x = 0 → ∀ t t', H (t,x) = H (t',x)) :
    ∃ F : C(Tapered r, Y), F.comp (taper r hr hpos) = H := by
  have hQ := IsQuotientMap.of_surjective_continuous (taper_surjective r hr hpos)
    (taper r hr hpos).continuous
  have hFiber : FactorsThrough H (taper r hr hpos) := by
    rintro ⟨s,x⟩ ⟨t,y⟩ h
    have hxy : x = y := congrArg (fun q : Tapered r ↦ q.val.1) h
    subst y
    by_cases hz : r x = 0
    · exact hFixed x hz s t
    · have hst : s = t := Subtype.ext (mul_left_cancel₀ hz
          (congrArg (fun q : Tapered r ↦ q.val.2) h))
      rw [hst]
  exact ⟨hQ.lift H hFiber, hQ.lift_comp H hFiber⟩

section Polygon

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {d : PolygonDomain n} {form : SmoothTwoForm I M} {D : PolygonData d form}
  (P : PolygonExpansion D)

private def endArc (i : Fin (n + 1)) : C(ChordInterval, closedDisc) :=
  boundaryInclusion.comp (boundaryArc (P.beginAngle i) (P.endAngle i))

private def endArcs : Set closedDisc := ⋃ i : Fin (n + 1), range (endArc P i)

private theorem endArcs_closed : IsClosed (endArcs P) :=
  isClosed_iUnion_of_finite fun i ↦ (isCompact_range (endArc P i).continuous).isClosed

private theorem endArcs_nonempty : (endArcs P).Nonempty :=
  ⟨endArc P 0 0, mem_iUnion.mpr ⟨0, mem_range_self 0⟩⟩

private def sideArcInDisc (i : Fin (n + 1)) : C(ChordInterval, closedDisc) :=
  boundaryInclusion.comp (P.sideArc i)

private theorem sideEndpoint_mem_endArcs (i : Fin (n + 1)) :
    sideArcInDisc P i 0 ∈ endArcs P ∧ sideArcInDisc P i 1 ∈ endArcs P := by
  constructor
  · have h : sideArcInDisc P i 0 = endArc P ((finRotate (n + 1)).symm i) 1 :=
      congrArg boundaryInclusion (P.sideArc_zero i)
    rw [h]
    exact mem_iUnion.mpr ⟨_, mem_range_self 1⟩
  · have h : sideArcInDisc P i 1 = endArc P i 0 :=
      congrArg boundaryInclusion (P.sideArc_one i)
    rw [h]
    exact mem_iUnion.mpr ⟨_, mem_range_self 0⟩

private theorem conedClass_eq_of_shared_ends {Y : Type} [TopologicalSpace Y] [ContractibleSpace Y]
    (A : Fin (n + 1) → Set Y) [∀ i, ContractibleSpace (A i)]
    (J₀ J₁ : C(closedDisc, Y)) (S₀ S₁ : ∀ i, C(ChordInterval, A i))
    (hS₀ : ∀ i t, (S₀ i t : Y) = J₀ (boundaryInclusion (P.sideArc i t)))
    (hS₁ : ∀ i t, (S₁ i t : Y) = J₁ (boundaryInclusion (P.sideArc i t)))
    (hEnd : ∀ i t, J₀ (P.endBoundary i t) = J₁ (P.endBoundary i t))
    (hCorners : ∀ i, S₀ i 0 = S₁ i 0 ∧ S₀ i 1 = S₁ i 1) :
    P.conedClass A id J₀ S₀ = P.conedClass A id J₁ S₁ := by
  apply polygonClass_boundary_injective_of_contractibleSpace (X := TopCat.of Y) A
  rw [P.boundary_conedClass A id J₀ S₀ hS₀, P.boundary_conedClass A id J₁ S₁ hS₁]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg simplexChain
    exact ContinuousMap.ext fun t ↦ hEnd i (orientedEdge t)
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (PolygonClass.side (X := TopCat.of Y) A i 0)
    apply congrArg₂ (· - ·)
    · apply congrArg simplexChain
      exact congrArg (ContinuousMap.const _) (hCorners i).2
    · apply congrArg simplexChain
      exact congrArg (ContinuousMap.const _) (hCorners i).1

/-- The boundary side paths of a continuous map into the prescribed labels. -/
def PolygonExpansion.labelledSideMaps {Y O : Type} [TopologicalSpace Y]
    (A : O → Set Y) (label : Fin (n + 1) → O) (f : C(closedDisc, Y))
    (hf : ∀ i t, f (boundaryInclusion (P.sideArc i t)) ∈ A (label i)) :
    ∀ i, C(ChordInterval, A (label i)) :=
  fun i ↦ ⟨fun t ↦ ⟨f (boundaryInclusion (P.sideArc i t)), hf i t⟩,
    (f.continuous.comp (boundaryInclusion.continuous.comp (P.sideArc i).continuous)).subtype_mk (hf i)⟩

private theorem map_conedClass_eq_of_readback {Y Z O : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (L : Fin (n + 1) → Set Y) (A : O → Set Z) (label : Fin (n + 1) → O)
    (F : C(Y, Z)) (hF : ∀ i, MapsTo (TopCat.ofHom F) (L i) (A (label i)))
    (J : C(closedDisc, Y)) (S : ∀ i, C(ChordInterval, L i))
    (hS : ∀ i t, (S i t : Y) = J (boundaryInclusion (P.sideArc i t)))
    (w : C(closedDisc, Z)) (hw : F.comp J = w)
    (hW : ∀ i t, w (boundaryInclusion (P.sideArc i t)) ∈ A (label i)) :
    PolygonClass.map L A (TopCat.ofHom F) label hF (P.conedClass L id J S) =
      P.conedClass A label w (P.labelledSideMaps A label w hW) := by
  subst w
  rw [P.map_conedClass]
  have h : (fun i ↦ (PolygonClass.labelRestriction L A (TopCat.ofHom F) label hF i).hom.comp (S i)) =
      P.labelledSideMaps A label (F.comp J) hW := by
    funext i
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    change F (S i t : Y) = F (J (boundaryInclusion (P.sideArc i t)))
    rw [hS i t]
  exact congrArg (P.conedClass A label (F.comp J)) h

private def taperedSlice (r : closedDisc → ℝ) (hr : Continuous r) (hpos : ∀ z, 0 ≤ r z)
    (τ : ChordInterval) : C(closedDisc, Tapered r) :=
  (taper r hr hpos).comp ((ContinuousMap.const _ τ).prodMk (ContinuousMap.id _))

private def taperedLabels (r : closedDisc → ℝ) (i : Fin (n + 1)) : Set (Tapered r) :=
  taperedSide (P.sideSet i)

private def taperedSidePaths (r : closedDisc → ℝ) (hr : Continuous r) (hpos : ∀ z, 0 ≤ r z)
    (τ : ChordInterval) : ∀ i, C(ChordInterval, taperedLabels P r i) :=
  P.labelledSideMaps (taperedLabels P r) id (taperedSlice r hr hpos τ) (fun _ t ↦ ⟨t, rfl⟩)

private theorem taperedSlice_eq (r : closedDisc → ℝ) (hr : Continuous r) (hpos : ∀ z, 0 ≤ r z)
    {z : closedDisc} (h : r z = 0) (τ τ' : ChordInterval) :
    taperedSlice r hr hpos τ z = taperedSlice r hr hpos τ' z := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  change r z * (τ : ℝ) = r z * (τ' : ℝ)
  rw [h, zero_mul, zero_mul]

private theorem taperedSlice_classes_eq (r : closedDisc → ℝ) (hr : Continuous r) (hpos : ∀ z, 0 ≤ r z)
    (hZero : ∀ z ∈ endArcs P, r z = 0) :
    P.conedClass (taperedLabels P r) id (taperedSlice r hr hpos 0) (taperedSidePaths P r hr hpos 0) =
      P.conedClass (taperedLabels P r) id (taperedSlice r hr hpos 1) (taperedSidePaths P r hr hpos 1) := by
  have : ContractibleSpace (Tapered r) := tapered_contractible r hpos
  have (i : Fin (n + 1)) : ContractibleSpace (taperedLabels P r i) :=
    (taperedSideHomeomorph r (P.sideSet i)).contractibleSpace_iff.mpr
      (tapered_contractible _ fun z ↦ hpos z)
  refine conedClass_eq_of_shared_ends P (Y := Tapered r) (taperedLabels P r)
    (taperedSlice r hr hpos 0) (taperedSlice r hr hpos 1)
    (taperedSidePaths P r hr hpos 0) (taperedSidePaths P r hr hpos 1)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_ ?_
  · intro i t
    exact taperedSlice_eq r hr hpos (hZero _ (mem_iUnion.mpr ⟨i, mem_range_self t⟩)) 0 1
  · intro i
    obtain ⟨h₀,h₁⟩ := sideEndpoint_mem_endArcs P i
    exact ⟨Subtype.ext (taperedSlice_eq r hr hpos (hZero _ h₀) 0 1),
      Subtype.ext (taperedSlice_eq r hr hpos (hZero _ h₁) 0 1)⟩

private theorem tapered_map_sides {Y O : Type} [TopologicalSpace Y]
    (A : O → Set Y) (label : Fin (n + 1) → O)
    {F₀ F₁ : C(closedDisc, Y)} (K : F₀.Homotopy F₁)
    (hSide : ∀ τ i t, K (τ, boundaryInclusion (P.sideArc i t)) ∈ A (label i))
    (r : closedDisc → ℝ) (hr : Continuous r) (hpos : ∀ z, 0 ≤ r z)
    (F : C(Tapered r, Y)) (hF : F.comp (taper r hr hpos) = K.toContinuousMap) :
    ∀ i, MapsTo (TopCat.ofHom F) (taperedLabels P r i) (A (label i)) := by
  intro i z hz
  obtain ⟨⟨τ,y⟩, rfl⟩ := taper_surjective r hr hpos z
  change y ∈ P.sideSet i at hz
  obtain ⟨t, rfl⟩ := hz
  change F ((taper r hr hpos) (τ, boundaryInclusion (P.sideArc i t))) ∈ A (label i)
  rw [show F ((taper r hr hpos) (τ, boundaryInclusion (P.sideArc i t))) =
    K (τ, boundaryInclusion (P.sideArc i t)) from DFunLike.congr_fun hF _]
  exact hSide τ i t

private theorem conedClass_eq_of_tapered_homotopy
    {Y O : Type} [TopologicalSpace Y] (A : O → Set Y) (label : Fin (n + 1) → O)
    {F₀ F₁ : C(closedDisc, Y)} (K : F₀.Homotopy F₁)
    (hSide : ∀ τ i t, K (τ, boundaryInclusion (P.sideArc i t)) ∈ A (label i))
    (r : closedDisc → ℝ) (hr : Continuous r) (hpos : ∀ z, 0 ≤ r z)
    (hZero : ∀ z ∈ endArcs P, r z = 0)
    (F : C(Tapered r, Y)) (hF : F.comp (taper r hr hpos) = K.toContinuousMap) :
    P.conedClass A label F₀ (P.labelledSideMaps A label F₀ (fun i t ↦
      K.apply_zero (boundaryInclusion (P.sideArc i t)) ▸ hSide 0 i t)) =
    P.conedClass A label F₁ (P.labelledSideMaps A label F₁ (fun i t ↦
      K.apply_one (boundaryInclusion (P.sideArc i t)) ▸ hSide 1 i t)) := by
  let L := taperedLabels P r
  let J := taperedSlice r hr hpos
  let S := taperedSidePaths P r hr hpos
  have hm := tapered_map_sides P A label K hSide r hr hpos F hF
  have hRead (τ : ChordInterval) (z : closedDisc) : F (J τ z) = K (τ,z) :=
    DFunLike.congr_fun hF (τ,z)
  have h₀ : F.comp (J 0) = F₀ := ContinuousMap.ext fun z ↦ (hRead 0 z).trans (K.apply_zero z)
  have h₁ : F.comp (J 1) = F₁ := ContinuousMap.ext fun z ↦ (hRead 1 z).trans (K.apply_one z)
  have hp₀ := map_conedClass_eq_of_readback P (Y := Tapered r) (Z := Y)
    L A label F hm (J 0) (S 0) (fun _ _ ↦ rfl)
    F₀ h₀ (fun i t ↦ K.apply_zero (boundaryInclusion (P.sideArc i t)) ▸ hSide 0 i t)
  have hp₁ := map_conedClass_eq_of_readback P (Y := Tapered r) (Z := Y)
    L A label F hm (J 1) (S 1) (fun _ _ ↦ rfl)
    F₁ h₁ (fun i t ↦ K.apply_one (boundaryInclusion (P.sideArc i t)) ▸ hSide 1 i t)
  have hSlices : P.conedClass L id (J 0) (S 0) = P.conedClass L id (J 1) (S 1) :=
    taperedSlice_classes_eq P r hr hpos hZero
  let push : PolygonClass (TopCat.of (Tapered r)) L → PolygonClass (TopCat.of Y) A :=
    fun B ↦ (PolygonClass.map (X := TopCat.of (Tapered r)) (Y := TopCat.of Y) L A (TopCat.ofHom F) label hm) B
  change push (P.conedClass L id (J 0) (S 0)) = _ at hp₀
  change push (P.conedClass L id (J 1) (S 1)) = _ at hp₁
  have hPush : push (P.conedClass L id (J 0) (S 0)) =
      push (P.conedClass L id (J 1) (S 1)) := congrArg push hSlices
  exact hp₀.symm.trans (hPush.trans hp₁)

/-- Homotopies keeping the labelled sides on their labels and each end arc
pointwise fixed preserve the coned integral class. -/
theorem PolygonExpansion.conedClass_eq_of_fixed_end_homotopy
    {Y O : Type} [TopologicalSpace Y] (A : O → Set Y) (label : Fin (n + 1) → O)
    {F₀ F₁ : C(closedDisc, Y)} (K : F₀.Homotopy F₁)
    (hSide : ∀ τ i t, K (τ, boundaryInclusion (P.sideArc i t)) ∈ A (label i))
    (hEnd : ∀ τ i t, K (τ, P.endBoundary i t) = F₀ (P.endBoundary i t)) :
    P.conedClass A label F₀ (P.labelledSideMaps A label F₀ (fun i t ↦
      K.apply_zero (boundaryInclusion (P.sideArc i t)) ▸ hSide 0 i t)) =
    P.conedClass A label F₁ (P.labelledSideMaps A label F₁ (fun i t ↦
      K.apply_one (boundaryInclusion (P.sideArc i t)) ▸ hSide 1 i t)) := by
  let : CompactSpace closedDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let r (z : closedDisc) := Metric.infDist z (endArcs P)
  have hr : Continuous r := Metric.continuous_infDist_pt (endArcs P)
  have hpos (z : closedDisc) : 0 ≤ r z := Metric.infDist_nonneg
  have hz (z : closedDisc) : r z = 0 ↔ z ∈ endArcs P :=
    ((endArcs_closed P).mem_iff_infDist_zero (endArcs_nonempty P)).symm
  obtain ⟨F, hF⟩ := exists_taperedFactor r hr hpos K.toContinuousMap (by
    intro z h τ τ'
    obtain ⟨i, t, rfl⟩ := mem_iUnion.mp ((hz z).1 h)
    exact (hEnd τ i t).trans (hEnd τ' i t).symm)
  exact conedClass_eq_of_tapered_homotopy P A label K hSide r hr hpos
    (fun z hz' ↦ (hz z).2 hz') F hF

end Polygon

end JainFirst.Floer

/-!
# Transport of an expanded source preserving the original end charts

The compactified map is the given transport on the punctured disc and is
affine in the normalized parameter on every full end interval.
-/

open Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {d e : PolygonDomain n} {form : SmoothTwoForm I M}
  {D : PolygonData d form} {D' : PolygonData e form}

theorem PolygonExpansion.sideInterior_embed (P : PolygonExpansion D)
    (i : Fin (n + 1)) (t : ChordInterval) (ht : (t : ℝ) ∈ Ioo 0 1) :
    ∃ w : d.surface, w.val ∈ d.side i ∧
      P.embed w = boundaryInclusion (P.sideArc i t) := by
  let lower := if i.val = 0 then P.endAngle (Fin.last n) - 2 * Real.pi
    else P.endAngle ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩
  let θ := lower + (P.beginAngle i - lower) * (t : ℝ)
  have hl : lower < P.beginAngle i := (P.sideArc_angleBounds i).1
  have hθ : θ ∈ Ioo lower (P.beginAngle i) := by
    refine ⟨?_,?_⟩ <;> dsimp [θ] <;>
      nlinarith [mul_pos (sub_pos.mpr hl) ht.1, mul_pos (sub_pos.mpr hl) (sub_pos.mpr ht.2)]
  have hMem : ((boundaryInclusion (P.sideArc i t) : closedDisc) : ℂ) ∈
      (fun z : ℝ ↦ Complex.exp ((z : ℂ) * Complex.I)) '' Ioo lower (P.beginAngle i) :=
    ⟨θ,hθ,rfl⟩
  rw [← P.side_embed i] at hMem
  obtain ⟨w, hw, hw'⟩ := hMem
  exact ⟨w, hw, Subtype.ext hw'⟩

private theorem PolygonExpansion.embed_on_sideSet (P : PolygonExpansion D)
    (i : Fin (n + 1)) {w : d.surface} (hw : w.val ∈ d.side i) :
    P.embed w ∈ P.sideSet i := by
  let lower := if i.val = 0 then P.endAngle (Fin.last n) - 2 * Real.pi
    else P.endAngle ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩
  have hMem : (P.embed w : ℂ) ∈ (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) ''
      Ioo lower (P.beginAngle i) := by
    rw [← P.side_embed i]
    exact ⟨w, hw, rfl⟩
  obtain ⟨θ,hθ,he⟩ := hMem
  have hl : lower < P.beginAngle i := (P.sideArc_angleBounds i).1
  let t : ChordInterval := ⟨(θ - lower) / (P.beginAngle i - lower),
    div_nonneg (sub_nonneg.mpr hθ.1.le) (sub_nonneg.mpr hl.le),
    (div_le_one (sub_pos.mpr hl)).2 (by linarith [hθ.2])⟩
  refine ⟨t, Subtype.ext ?_⟩
  change Complex.exp (((lower + (P.beginAngle i - lower) * (t : ℝ) : ℝ) : ℂ) * Complex.I) =
      (P.embed w : ℂ)
  have ht : lower + (P.beginAngle i - lower) * (t : ℝ) = θ := by
    dsimp [t]
    rw [← mul_div_assoc, mul_comm (P.beginAngle i - lower), mul_div_cancel_right₀ _ (sub_ne_zero.mpr hl.ne')]
    ring
  rw [ht]
  exact he

/-- A side-preserving transport agreeing with the end charts throughout the positive
collars extends continuously with the exact counterclockwise end parametrization. -/
theorem PolygonExpansion.exists_aligned_source_map (P : PolygonExpansion D)
    (Q : PolygonExpansion D') (τ : C(d.surface, e.surface))
    (hside : ∀ i w, w.val ∈ d.side i → (τ w).val ∈ e.side i)
    (hEnd : ∀ i s (hs : 0 ≤ s) t,
      (τ ⟨(D.endChart i).positivePoint s t, (D.endChart i).positivePoint_mem_surface hs t⟩).val =
        (D'.endChart i).positivePoint s t) :
    ∃ ψ : C(closedDisc, closedDisc),
      (∀ w, ψ (P.embed w) = Q.embed (τ w)) ∧
      (∀ i t, ψ (P.endBoundary i t) = Q.endBoundary i t) ∧
      ∀ i t, ψ (boundaryInclusion (P.sideArc i t)) ∈ Q.sideSet i := by
  let f (z : Unit × d.surface) := Q.embed (τ z.2)
  have hf : Continuous f := Q.embed.continuous.comp (τ.continuous.comp continuous_snd)
  let c (i : Fin (n + 1)) (z : Unit × (ChordInterval × ChordInterval)) :=
    Q.endCollar i z.2
  obtain ⟨W, hW, hW'⟩ := P.exists_parameterExtension f hf (fun i z ↦ Q.endBoundary i z.2)
    c (fun i ↦ (Q.endCollar i).continuous.comp continuous_snd)
    (fun _ i t ↦ Q.endCollar_zero i t) (by
      intro _ i s hs t
      dsimp only [c, f]
      rw [Q.endCollar_of_ne i hs]
      have hlen : 0 ≤ -Real.log (s : ℝ) :=
        neg_nonneg.mpr (Real.log_nonpos s.property.1 s.property.2)
      exact congrArg Q.embed (Subtype.ext (hEnd i _ hlen t)).symm)
  let ψ := W.comp ((ContinuousMap.const closedDisc ()).prodMk (ContinuousMap.id _))
  have hψ (w : d.surface) : ψ (P.embed w) = Q.embed (τ w) := hW () w
  have hψ' (i : Fin (n + 1)) (t : ChordInterval) :
      ψ (P.endBoundary i t) = Q.endBoundary i t := hW' () i t
  refine ⟨ψ, hψ, hψ', ?_⟩
  intro i t
  by_cases h₀ : t = 0
  · subst t
    rw [show boundaryInclusion (P.sideArc i 0) = P.endBoundary ((finRotate (n + 1)).symm i) 1 from
      congrArg boundaryInclusion (P.sideArc_zero i), hψ']
    exact ⟨0, congrArg boundaryInclusion (Q.sideArc_zero i)⟩
  by_cases h₁ : t = 1
  · subst t
    rw [show boundaryInclusion (P.sideArc i 1) = P.endBoundary i 0 from
      congrArg boundaryInclusion (P.sideArc_one i), hψ']
    exact ⟨1, congrArg boundaryInclusion (Q.sideArc_one i)⟩
  have ht : (t : ℝ) ∈ Ioo 0 1 :=
    ⟨lt_of_le_of_ne t.property.1 (Ne.symm (fun h ↦ h₀ (Subtype.ext h))),
      lt_of_le_of_ne t.property.2 (fun h ↦ h₁ (Subtype.ext h))⟩
  obtain ⟨w, hw, hEq⟩ := P.sideInterior_embed i t ht
  rw [← hEq, hψ]
  exact Q.embed_on_sideSet i (hside i _ hw)

open CategoryTheory

/-- On aligned sources, a filled map composed with the transport gives exactly
the same coned class with the corresponding labelled side paths. -/
theorem FilledPolygon.conedClass_comp_aligned_source {P : PolygonExpansion D}
    {Q : PolygonExpansion D'} {O : Type} (A : O → Set M) (label : Fin (n + 1) → O)
    {chord : Fin (n + 1) → C(ChordInterval, M)}
    (v : FilledPolygon Q (A ∘ label) chord) (ψ : C(closedDisc, closedDisc))
    (hside : ∀ i t, ψ (boundaryInclusion (P.sideArc i t)) ∈ Q.sideSet i)
    (hend : ∀ i t, ψ (P.endBoundary i t) = Q.endBoundary i t) :
    P.conedClass A label (v.map.comp ψ) (P.labelledSideMaps A label (v.map.comp ψ) (by
      intro i t
      obtain ⟨s, hs⟩ := hside i t
      change v.map (ψ (boundaryInclusion (P.sideArc i t))) ∈ A (label i)
      rw [← hs]
      exact v.map_side i s)) =
      v.polygonClassWithLabels A label := by
  have hL : ∀ i, MapsTo (TopCat.ofHom v.map) (Q.sideSet i) (A (label i)) := by
    intro i p hp
    obtain ⟨t, rfl⟩ := hp
    exact v.map_side i t
  let push := PolygonClass.map Q.sideSet A (TopCat.ofHom v.map) label hL
  have h := congrArg push (P.sourceClass_eq Q ψ hside hend)
  have hQ : push (Q.sourceClass Q (ContinuousMap.id _) (fun i t ↦ (Q.sideParam i t).property)) =
      v.polygonClassWithLabels A label := by
    change PolygonClass.map Q.sideSet A (TopCat.ofHom v.map) label hL
      (Q.conedClass Q.sideSet id (ContinuousMap.id _) Q.sideParam) = _
    rw [Q.map_conedClass, v.polygonClassWithLabels_eq_conedClass]
    rfl
  rw [← hQ, ← h]
  symm
  change PolygonClass.map Q.sideSet A (TopCat.ofHom v.map) label hL
    (P.conedClass Q.sideSet id ψ (P.labelledSideMaps Q.sideSet id ψ hside)) = _
  exact map_conedClass_eq_of_readback P Q.sideSet A label v.map hL ψ
    (P.labelledSideMaps Q.sideSet id ψ hside) (fun _ _ ↦ rfl) (v.map.comp ψ) rfl _

end JainFirst.Floer

/-!
# Compactified homotopies from the weighted value tube

The completed displacement extends by zero over the full end intervals.
Uniform control in the fibre makes the radial value-tube path continuous
over those intervals with the same prescribed chord values.
-/

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {d : PolygonDomain n} {form : SmoothTwoForm I M} {D : PolygonData d form}

variable (P : PolygonExpansion D)

/-- The weighted value readout extends by zero on every end interval. -/
theorem PolygonExpansion.exists_extendedValueAt
    {S : NativeInterface.SobolevData} {F : Fin (n + 1) → ℂ → Submodule ℝ E}
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (T : NativeInterface.PolygonValueTube (I := I) (M := M) d S F p)
    (hS : S.Valid d) {δ : ℝ} (hδ : 0 < δ)
    (hC : NativeInterface.CylindricalOnEnds D S δ) (hp : 2 < p)
    (b : NativeInterface.PolygonW1p S d F p) :
    ∃ B : C(closedDisc, E),
      (∀ w : d.surface, B (P.embed w) = T.read b w) ∧
      ∀ i t, B (P.endBoundary i t) = 0 := by
  let f (z : Unit × d.surface) := T.read b z.2
  have hf : Continuous f := (T.read b).continuous.comp continuous_snd
  let g (i : Fin (n + 1)) (s : ℝ) (t : ChordInterval) :=
    T.valueAt b ((D.endChart i).positivePoint s t)
  have hc (i : Fin (n + 1)) : ContinuousOn (fun q : ℝ × ChordInterval ↦ g i q.1 q.2)
      (Ici 0 ×ˢ univ) := by
    let x (q : (Ici (0 : ℝ) ×ˢ (univ : Set ChordInterval))) : d.surface :=
      ⟨(D.endChart i).positivePoint q.val.1 q.val.2,
        (D.endChart i).positivePoint_mem_surface q.property.1 q.val.2⟩
    have hx : Continuous x :=
      ((D.endChart i).continuousOn_positivePoint.comp_continuous continuous_subtype_val
        (fun q ↦ q.property)).subtype_mk _
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((T.read b).continuous.comp hx).congr fun q ↦
      (T.valueAt_eq (x q).property b).symm
  have hLim (i : Fin (n + 1)) : TendstoUniformlyOn (g i) (fun _ ↦ 0) atTop univ := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h := Metric.tendstoUniformlyOn_iff.mp
      (T.tendstoUniformlyOn_valueAt_end D hS hδ hC hp b i) ε hε
    by_cases hi : i = 0
    · subst i
      rw [show endFilter (decide ((0 : Fin (n + 1)) = 0)) = atBot by simp [endFilter]] at h
      filter_upwards [tendsto_neg_atTop_atBot.eventually h] with s hs t _
      simpa only [g, StripLikeEnd.positivePoint, ↓reduceIte,
        reflectedChordParameter, Subtype.coe_mk] using hs (reflectedChordParameter t) (mem_univ _)
    · rw [show endFilter (decide (i = 0)) = atTop by simp [endFilter, hi]] at h
      filter_upwards [h] with s hs t ht
      simpa only [g, StripLikeEnd.positivePoint, hi, ↓reduceIte] using hs t ht
  let zeroEnd : C(ChordInterval, E) := ContinuousMap.const _ 0
  let c (i : Fin (n + 1)) (z : Unit × (ChordInterval × ChordInterval)) :=
    attachUniformEnd (g i) zeroEnd z.2
  obtain ⟨R, hR, hEnd⟩ := P.exists_parameterExtension f hf (fun _ _ ↦ 0) c
    (fun i ↦ (continuous_attachUniformEnd (f := zeroEnd) (hc i) (hLim i)).comp continuous_snd)
    (by intro a i t; simp [c, attachUniformEnd, zeroEnd])
    (by
      intro _ i s hs t
      simp only [c, attachUniformEnd, hs, ↓reduceIte, g, f]
      exact T.valueAt_eq ((D.endChart i).positivePoint_mem_surface
        (neg_nonneg.mpr (Real.log_nonpos s.property.1 s.property.2)) t) b)
  exact ⟨R.comp ((ContinuousMap.const closedDisc ()).prodMk (ContinuousMap.id _)),
    hR (), hEnd ()⟩

omit [CompleteSpace E] in
/-- A continuous family on the unexpanded source that remains uniformly close
to the reference map as the displacement tends to zero extends as that map on
the end arcs. The two endpoint slices are determined by density. -/
theorem PolygonExpansion.exists_homotopy_of_extended_displacement
    (u v : C(closedDisc, M)) (f : C(ChordInterval × d.surface, M))
    (B : C(closedDisc, E)) (hB : ∀ i t, B (P.endBoundary i t) = 0)
    (h0 : ∀ w, f (0, w) = u (P.embed w))
    (h1 : ∀ w, f (1, w) = v (P.embed w))
    (hDist : ∀ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ τ w,
      ‖B (P.embed w)‖ < ρ → dist (f (τ, w)) (u (P.embed w)) < ε) :
    ∃ K : u.Homotopy v, (∀ τ w, K (τ, P.embed w) = f (τ,w)) ∧
      ∀ τ i t, K (τ, P.endBoundary i t) = u (P.endBoundary i t) := by
  classical
  let e := P.isEmbedding.toHomeomorph
  let K (z : ChordInterval × closedDisc) :=
    if hz : z.2 ∈ range P.embed then f (z.1, e.symm ⟨z.2, hz⟩) else u z.2
  have he (z : d.surface) : e.symm ⟨P.embed z, mem_range_self z⟩ = z := e.symm_apply_apply z
  have hCore (τ : ChordInterval) (w : d.surface) :
      K (τ, P.embed w) = f (τ, w) := by
    simp only [K, dite_eq_left (mem_range_self w), he]
  have hNo (i : Fin (n + 1)) (t : ChordInterval) :
      P.endBoundary i t ∉ range P.embed := by
    rw [P.range_embed]
    intro h
    exact h (mem_iUnion.mpr ⟨i, mem_range_self t⟩)
  have hEnd (τ : ChordInterval) (i : Fin (n + 1)) (t : ChordInterval) :
      K (τ, P.endBoundary i t) = u (P.endBoundary i t) := by
    dsimp only [K]
    rw [dite_eq_right (hNo i t)]
  have hOpen : IsOpen (range P.embed) := by
    rw [P.range_embed]
    exact (isClosed_iUnion_of_finite fun i ↦ (isCompact_range (P.endBoundary i).continuous).isClosed).isOpen_compl
  have hcCore : ContinuousOn K ((univ : Set ChordInterval) ×ˢ range P.embed) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let t (q : (univ : Set ChordInterval) ×ˢ range P.embed) : range P.embed := ⟨q.val.2,q.property.2⟩
    have ht : Continuous t := (continuous_snd.comp continuous_subtype_val).subtype_mk _
    exact (f.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      (e.symm.continuous.comp ht))).congr (by
        intro q
        have hmem : q.val.2 ∈ range P.embed := q.property.2
        change _ = K q.val
        rw [show K q.val =
            (if h : q.val.2 ∈ range P.embed then f (q.val.1, e.symm ⟨q.val.2,h⟩) else u q.val.2) from rfl,
          dite_eq_left hmem]
        rfl)
  have hc : Continuous K := continuous_iff_continuousAt.mpr fun z ↦ by
    by_cases hz : z.2 ∈ range P.embed
    · exact hcCore.continuousAt ((isOpen_univ.prod hOpen).mem_nhds ⟨mem_univ _, hz⟩)
    have hZero : B z.2 = 0 := by
      rw [P.range_embed] at hz
      simp only [Set.mem_compl_iff, not_not] at hz
      obtain ⟨i, t, ht⟩ := mem_iUnion.mp hz
      exact ht ▸ hB i t
    have hK0 : K z = u z.2 := by simp only [K, dite_eq_right hz]
    rw [ContinuousAt, Metric.tendsto_nhds, hK0]
    intro ε hε
    obtain ⟨ρ,hρ,hρD⟩ := hDist (ε / 2) (half_pos hε)
    have evB : ∀ᶠ q : ChordInterval × closedDisc in 𝓝 z, ‖B q.2‖ < ρ :=
      ((B.continuous.comp continuous_snd).norm.continuousAt.eventually_lt continuousAt_const)
        (by change ‖B z.2‖ < ρ; simpa only [hZero, norm_zero] using hρ)
    filter_upwards [evB, (Metric.tendsto_nhds.mp
      (u.continuous.comp continuous_snd).continuousAt) (ε / 2) (half_pos hε)]
      with q hq hqD
    have hd : dist (K q) (u q.2) < ε / 2 := by
      by_cases hq' : q.2 ∈ range P.embed
      · obtain ⟨w, hw⟩ := hq'
        have heq : q = (q.1, P.embed w) := Prod.ext rfl hw.symm
        rw [heq, hCore]
        exact hρD q.1 w (hw.symm ▸ hq)
      · simpa only [K, dite_eq_right hq', dist_self] using half_pos hε
    calc dist (K q) (u z.2) ≤ dist (K q) (u q.2) + dist (u q.2) (u z.2) :=
          dist_triangle _ _ _
      _ < ε := by
        change dist (u q.2) (u z.2) < ε / 2 at hqD
        have hsum : ε / 2 + ε / 2 = ε := by ring
        rw [← hsum]
        exact add_lt_add hd hqD
  have hSlice (τ : ChordInterval) (w : C(closedDisc, M))
      (hw : ∀ z, f (τ,z) = w (P.embed z)) (z : closedDisc) : K (τ, z) = w z :=
    congrFun (Continuous.ext_on P.dense_range_embed
      (hc.comp (continuous_const.prodMk continuous_id)) w.continuous (by
        rintro _ ⟨y,rfl⟩
        exact (hCore τ y).trans (hw y))) z
  exact ⟨⟨⟨K,hc⟩, hSlice 0 u h0, hSlice 1 v h1⟩, hCore, hEnd⟩

end JainFirst.Floer

/-!
# The filled class of a transported zero

The compactified moving domain aligns exactly with the selected centre on
every chord interval. The reference tube then gives a radial homotopy on
the fixed expanded disc.
-/

open CategoryTheory Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.Unconditional.Polygon.Index

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Centre
  JainFirst.Unconditional.Polygon.Recover

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart E
local notation "Iₛ" => sphereProductModel Dt
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "J₀" => potentialProductStructure Dt
local notation "Mₛ" => (Dt → UnitSphere)
local notation "L" => V2.decoratedLabels G

variable {a a' : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}

local notation "Src" => harmonicNormalizedSource hn d₀
local notation "labels" => FloerGeometry.sideLabels X
local notation "ends" => FloerGeometry.endPaths (selectedGeometry G φ a) X x z
local notation "D₀" => FloerGeometry.polygonData (selectedGeometry G φ a) n X d₀.val
local notation "P" => FloerGeometry.expand (selectedGeometry G φ a) n X d₀.val

private theorem selected_sourceEndPoint (p : Fin (n - 2) → ℝ)
    (i : Fin (n + 1)) (s : ℝ) (hs : 0 ≤ s) (t : ChordInterval) :
    (Src).discTransport p (((D₀).endChart i).positivePoint s t) =
      (((selectedGeometry G φ a').polygonData n X ((Src).domain p)).endChart i).positivePoint s t := by
  let D₁ := (selectedGeometry G φ a').polygonData n X ((Src).domain p)
  let k : ℝ × ℝ := (if i = 0 then -s else s, if i = 0 then 1 - (t : ℝ) else t)
  have hk : k ∈ endHalfStrip (decide (i = 0)) := by
    by_cases hi : i = 0
    · simp only [k, endHalfStrip, hi, decide_true, ↓reduceIte]
      exact ⟨neg_nonpos.mpr hs, by constructor <;> linarith [t.property.1,t.property.2]⟩
    · simpa only [k, endHalfStrip, hi, decide_false, Bool.false_eq_true, ↓reduceIte] using
        (show (s, (t : ℝ)) ∈ {j : ℝ × ℝ | 0 ≤ j.1 ∧ j.2 ∈ Icc (0 : ℝ) 1}
          from ⟨hs,t.property⟩)
  let B := blockFloerGeometry (selectedPair G φ) J₀
    (Native.Slice.Block.productStructure_compatible Dt) (selectedDegree G φ)
  have hSrc (a'' : Λ) (d : PolygonDomain n) :
      ((selectedGeometry G φ a'').polygonData n X d).endChart i =
        ((B).polygonData n X d).endChart i := by
    rw [selectedGeometry_eq, blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_chart]
  change (Src).discTransport p (((D₀).endChart i).toFun k) = (D₁.endChart i).toFun k
  rw [show (D₁.endChart i) = ((B).polygonData n X ((Src).domain p)).endChart i from hSrc a' _,
    hSrc a d₀.val]
  exact blockFloerGeometry_harmonicSourceTransport_end (selectedPair G φ) J₀
    (Native.Slice.Block.productStructure_compatible Dt) (selectedDegree G φ) X hn d₀ p i hk

/-- The selected centre and any actual transported solution in its value tube
have the same normalized signed integral class. -/
theorem selectedTransportedPolygon_normalizedClass_eq
    {u : Floer.Polygon (D₀) (L ∘ labels) ends}
    (m : SelectedLocalModel G φ a hn X d₀ x z u)
    {p : Fin (n - 2) → ℝ} (hp : p ∈ (Src).transportParameters) (b : m.W)
    (U : FilledPolygon (P) (L ∘ labels) ends) (hU : U.solution = u)
    {otherEnds : Fin (n + 1) → C(ChordInterval, Mₛ)}
    (V' : FilledPolygon ((selectedGeometry G φ a').expand n X ((Src).domain p)) (L ∘ labels) otherEnds)
    (hEnds : otherEnds = ends)
    (hV : EqOn V'.solution.toFun (m.T.map b ∘ (Src).discTransportInverse p) ((Src).domain p).surface) :
    V'.normalizedPolygonClassWithLabels L labels = U.normalizedPolygonClassWithLabels L labels := by
  subst otherEnds
  have hTubeSide (t : ChordInterval) (i : Fin (n + 1)) (w : d₀.val.surface)
      (hw : w.val ∈ d₀.val.side i) :
      m.T.map ((t : ℝ) • b) w.val ∈ L (labels i) := by
    have h := m.A.polygonValueTube_map_mem_side G φ labels (hU ▸ Floer.Polygon.onSide U.solution)
      m.tube_eq ((t : ℝ) • b) hw
    have hs : (NativeInterface.V2.graphBranes G φ (V2.decoration (labels i))).support =
        L (labels i) := NativeInterface.V2.graphBranes_support G φ _
    rwa [hs] at h
  let Q := (selectedGeometry G φ a').expand n X ((Src).domain p)
  obtain ⟨hBij, hInv, _, hSide, hSmooth, _⟩ := harmonicNormalizedSource_transport_realized hn d₀ hp
  let τ : C(d₀.val.surface, ((Src).domain p).surface) :=
    ⟨fun w ↦ ⟨(Src).discTransport p w.val, hBij.mapsTo w.property⟩,
      (hSmooth.continuousOn.comp_continuous continuous_subtype_val Subtype.property).subtype_mk _⟩
  obtain ⟨ψ,hψ,hψEnd,hψSide⟩ := (P).exists_aligned_source_map Q τ
    (fun i _ hw ↦ hSide i hw)
    (fun i s hs t ↦ selected_sourceEndPoint (a := a) (a' := a') p i s hs t)
  let q (j : ChordInterval × d₀.val.surface) : ℂ × Fibre :=
    (j.2.val, m.T.read ((j.1 : ℝ) • b) j.2)
  have hq : Continuous q := by
    have hsmul : Continuous (fun j : ChordInterval × d₀.val.surface ↦ (j.1 : ℝ) • b) :=
      (continuous_subtype_val.comp continuous_fst).smul continuous_const
    exact (continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_eval.comp ((m.T.read.continuous.comp hsmul).prodMk continuous_snd))
  let f : C(ChordInterval × d₀.val.surface, Mₛ) :=
    ⟨m.T.tube ∘ q, m.T.tube_smooth.continuousOn.comp_continuous hq
      (fun j ↦ ⟨j.2.property, mem_univ _⟩)⟩
  have hf (t : ChordInterval) (w : d₀.val.surface) :
      f (t,w) = m.T.map ((t : ℝ) • b) w.val := by
    change m.T.tube (w.val, m.T.read ((t : ℝ) • b) w) = _
    rw [PolygonValueTube.map, m.T.valueAt_eq w.property]
  have hCenterValue (w : d₀.val.surface) : f (0,w) = U.map ((P).embed w) := by
    rw [U.map_eq, hU]
    change m.T.tube (w.val, m.T.read ((0 : ℝ) • b) w) = _
    rw [zero_smul, map_zero, m.tube_eq]
    exact m.A.tube_zero G φ labels w.property
  have hV' (w : d₀.val.surface) : f (1,w) = (V'.map.comp ψ) ((P).embed w) := by
    rw [hf, ContinuousMap.comp_apply, hψ, V'.map_eq, hV (τ w).property]
    change m.T.map ((1 : ℝ) • b) w.val =
      m.T.map b ((Src).discTransportInverse p ((Src).discTransport p w.val))
    rw [one_smul, hInv w.property]
  have hC := harmonicPolygonSobolevData_cylindricalOnEnds hn (D₀) (selectedWeight G φ)
    (fun i q hq ↦ selected_endChart_eq_harmonic (G := G) (φ := φ) (X := X) (hn := hn) a d₀.val i hq.2)
  obtain ⟨B,hB,hBEnd⟩ := (P).exists_extendedValueAt (p := 4) m.T
    (harmonicPolygonSobolevData_valid d₀.val hn (selectedWeight G φ))
    (selectedWeight_pos G φ) hC (by norm_num) b
  have hDist : ∀ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (t : ChordInterval) (w : d₀.val.surface),
      ‖B ((P).embed w)‖ < ρ → dist (f (t,w)) (U.map ((P).embed w)) < ε := by
    intro ε hε
    obtain ⟨ρ,hρ,hρC⟩ := Orbit.referenceTube_close G φ m.A labels hε
    refine ⟨ρ,hρ,fun t w h ↦ ?_⟩
    rw [hB w] at h
    have hr : ‖m.T.read ((t : ℝ) • b) w‖ < ρ := by
      rw [map_smul]
      change ‖(t : ℝ) • m.T.read b w‖ < ρ
      rw [norm_smul, Real.norm_of_nonneg t.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt h
    have hc := hρC w.val (m.T.read ((t : ℝ) • b) w) hr
    rw [m.A.tube_zero G φ labels w.property] at hc
    rw [U.map_eq]
    change dist (m.T.tube (w.val, m.T.read ((t : ℝ) • b) w)) (U.solution.toFun w.val) < ε
    simpa only [m.tube_eq, hU] using hc
  obtain ⟨K,hK,hKE⟩ := (P).exists_homotopy_of_extended_displacement U.map (V'.map.comp ψ) f
    B hBEnd hCenterValue hV' hDist
  have hKS (t : ChordInterval) (i : Fin (n + 1)) (s : ChordInterval) :
      K (t,boundaryInclusion ((P).sideArc i s)) ∈ L (labels i) := by
    by_cases h0 : s = 0
    · subst s
      have h := congrArg boundaryInclusion ((P).sideArc_zero i)
      change boundaryInclusion ((P).sideArc i 0) = (P).endBoundary ((finRotate (n + 1)).symm i) 1 at h
      rw [h, hKE, ← h]
      exact U.map_side i 0
    by_cases h1 : s = 1
    · subst s
      have h := congrArg boundaryInclusion ((P).sideArc_one i)
      change boundaryInclusion ((P).sideArc i 1) = (P).endBoundary i 0 at h
      rw [h, hKE, ← h]
      exact U.map_side i 1
    have hs : (s : ℝ) ∈ Ioo 0 1 :=
      ⟨lt_of_le_of_ne s.property.1 (Ne.symm (fun h ↦ h0 (Subtype.ext h))),
        lt_of_le_of_ne s.property.2 (fun h ↦ h1 (Subtype.ext h))⟩
    obtain ⟨w,hw,heq⟩ := (P).sideInterior_embed i s hs
    rw [← heq, hK, hf]
    exact hTubeSide t i w hw
  have hClass := (P).conedClass_eq_of_fixed_end_homotopy L labels K hKS hKE
  have hMove := V'.conedClass_comp_aligned_source L labels ψ hψSide hψEnd
  rw [FilledPolygon.normalizedPolygonClassWithLabels, FilledPolygon.normalizedPolygonClassWithLabels,
    U.polygonClassWithLabels_eq_conedClass]
  exact congrArg (fun c : PolygonClass (TopCat.of Mₛ) L ↦ c - outputReversalClass L (ends 0)) (hClass.trans hMove).symm

end JainFirst.Unconditional.Polygon.Index

/-! Exact transport of the fixed-domain index from the selected centre. -/

open CategoryTheory Function Manifold Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.NativeInterface.V2

open JainFirst.Floer

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : Geometry (form := form) L) {n : ℕ} (X : Fin (n+1) → O)
  (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n)))

/-- The actual map-direction derivative at every zero of a realized chart has
the fixed-domain parity. -/
theorem PolygonChart.Realized.fixedIndex_mod_two {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {c : PolygonChart D X x z p} {hn : 2 ≤ n} {branes : O → BraneData I M}
    {δ : ℝ} {gap : Fin (n+1) → ℝ} (hReal : c.Realized D X x z hn branes δ gap)
    {b : c.Model} (hb : b ∈ c.region) (hz : c.sectionMap b = 0) :
    (((fderiv ℝ c.sectionMap b).comp (ContinuousLinearMap.inl ℝ
      (PolygonW1p c.normData c.reference c.planes p) (Fin (n - 2) → ℝ))).index : ZMod 2) =
      (∑ i, D.degree (X i.castSucc) (X i.succ) (x i)) - D.degree (X 0) (X (Fin.last n)) z := by
  rcases hReal with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hIndex⟩
  exact (polygonIndex_mod_two_iff_fixed hn _ (hIndex b hb hz).1.1
    (fun i ↦ D.degree _ _ (x i)) (D.degree _ _ z)).1 (hIndex b hb hz).2

end JainFirst.NativeInterface.V2

namespace JainFirst.Unconditional.Polygon.Index

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Centre
  JainFirst.Unconditional.Polygon.Chart JainFirst.Unconditional.Polygon.Cover
  JainFirst.Unconditional.Polygon.Regular
open scoped BigOperators

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart E
local notation "Mₛ" => (Dt → UnitSphere)
local notation "L" => V2.decoratedLabels G

variable {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {q : Λ}
  {x : ∀ i : Fin n, (selectedGeometry G φ q).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ q).Generators (X 0) (X (Fin.last n))}

/-- A fixed-domain zero has the index and the signed class of its own
normalized native centre, in the same chord profile. -/
theorem fixedIndex_eq_of_nativeCentre (c : CentredChart G φ hn X)
    (hx : ∀ i, x i = selectedGeneratorsSeedEquiv G φ c.1.a q _ _ (c.1.x i))
    (hz : z = selectedGeneratorsSeedEquiv G φ c.1.a q _ _ c.1.z)
    (U : FilledPolygon ((selectedGeometry G φ c.1.a).expand n X c.1.d.val)
      (L ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ c.1.a).endPaths X c.1.x c.1.z))
    (hU : U.solution = c.1.u)
    {b : c.2.model.W × (Fin (n - 2) → ℝ)} (hb : b ∈ goodRegion c q)
    (v : (selectedGeometry G φ q).Configurations X x z)
    (hdom : v.val.1 = (harmonicNormalizedSource hn c.1.d).domain b.2)
    (hmap : EqOn v.val.2.solution.toFun
      (c.2.model.T.map b.1 ∘ (harmonicNormalizedSource hn c.1.d).discTransportInverse b.2)
      v.val.1.surface) :
    (((fderiv ℝ (fun y ↦ c.2.model.sectionMap (q, y)) b).comp
      (ContinuousLinearMap.inl ℝ c.2.model.W (Fin (n - 2) → ℝ))).index =
        c.2.model.centreDerivative.index) ∧
    (selectedGeometry G φ q).configurationClass X x z v =
      U.normalizedPolygonClassWithLabels L (FloerGeometry.sideLabels X) := by
  have hEnds : (selectedGeometry G φ q).endPaths X x z =
      (selectedGeometry G φ c.1.a).endPaths X c.1.x c.1.z := by
    rw [show x = fun i ↦ selectedGeneratorsSeedEquiv G φ c.1.a q _ _ (c.1.x i) from funext hx,
      hz, selectedGeometry_endPaths_seed]
  obtain ⟨hCD, _, _, _, _, hFixIdx⟩ := c.2.regular _ hb.1
  have hdiff : DifferentiableAt ℝ c.2.model.sectionMap (q,b) := hCD.differentiableAt (by simp)
  have hslice := fderiv_slice_eq hdiff
  refine ⟨?_,?_⟩
  · rw [hslice]
    exact hFixIdx
  · have hp := (goodRegion_subset_tubeRegion c q hb).2
    rcases v with ⟨⟨d,w⟩, hpos⟩
    dsimp only at hdom hmap ⊢
    subst d
    exact selectedTransportedPolygon_normalizedClass_eq c.2.model hp b.1 U hU w hEnds hmap

variable (G φ)

private theorem exists_polygon_cast_source {n : ℕ} {X : Fin (n + 1) → Label} (a : Λ)
    {d d' : PolygonDomain n} (hd : d' = d)
    {e : Fin (n + 1) → C(ChordInterval, Dart E → UnitSphere)}
    (u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d)
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) e) :
    ∃ w : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d')
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) e, w.toFun = u.toFun := by
  subst hd
  exact ⟨u, rfl⟩

set_option maxHeartbeats 2400000 in
/-- The regular cover can be taken with the same integer relative-class index
formula at every actual zero, once that formula has been proved at the centres. -/
theorem goodCover_charts_of_centreIndex (cov : GoodCover G φ) {q : Λ} (hq : cov.RegularAt q) {m : ℕ}
    (hn : 2 ≤ m + 2) (X : Fin (m + 3) → Label)
    (x : ∀ i : Fin (m + 2), (selectedGeometry G φ q).Generators (X i.castSucc) (X i.succ))
    (z : (selectedGeometry G φ q).Generators (X 0) (X (Fin.last (m + 2))))
    (gap : Fin (m + 3) → ℝ) (hgap : selectedWeight G φ < gap 0)
    (ind : PolygonClass (TopCat.of Mₛ) L → ℤ)
    (hcentre : ∀ (c : CentredChart G φ hn X)
      (_ : ∀ i, x i = selectedGeneratorsSeedEquiv G φ c.1.a q _ _ (c.1.x i))
      (_ : z = selectedGeneratorsSeedEquiv G φ c.1.a q _ _ c.1.z)
      (u : FilledPolygon ((selectedGeometry G φ c.1.a).expand (m+2) X c.1.d.val)
        (L ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ c.1.a).endPaths X c.1.x c.1.z)),
      u.solution = c.1.u →
      c.2.model.centreDerivative.index = ind (u.normalizedPolygonClassWithLabels L (FloerGeometry.sideLabels X))) :
    ∃ charts : Set (PolygonChart (selectedGeometry G φ q) X x z 4),
      (∀ C ∈ charts, C.Realized (selectedGeometry G φ q) X x z hn
        (Chart.selectedBranes G φ) (selectedWeight G φ) gap) ∧
      (∀ C ∈ charts, ∀ b (hb : b ∈ C.region) (hz : C.sectionMap b = 0),
        ((fderiv ℝ C.sectionMap b).comp (ContinuousLinearMap.inl ℝ
          (PolygonW1p C.normData C.reference C.planes 4) (Fin (m + 2 - 2) → ℝ))).index =
          ind ((selectedGeometry G φ q).configurationClass X x z (C.represent ⟨b,hb,hz⟩))) ∧
      ∀ u : (selectedGeometry G φ q).Moduli X x z, ∃ C ∈ charts, u ∈ C.quotientChart.target := by
  classical
  let good (C : PolygonChart (selectedGeometry G φ q) X x z 4) : Prop :=
    C.Realized (selectedGeometry G φ q) X x z hn
        (Chart.selectedBranes G φ) (selectedWeight G φ) gap ∧
      ∀ b (hb : b ∈ C.region) (hz : C.sectionMap b = 0),
        ((fderiv ℝ C.sectionMap b).comp (ContinuousLinearMap.inl ℝ
          (PolygonW1p C.normData C.reference C.planes 4) (Fin (m + 2 - 2) → ℝ))).index =
          ind ((selectedGeometry G φ q).configurationClass X x z (C.represent ⟨b,hb,hz⟩))
  refine ⟨{C | good C}, fun _ h ↦ h.1, fun _ h ↦ h.2, ?_⟩
  intro u
  obtain ⟨v, rfl⟩ := exists_moduliPoint_eq u
  set s := normalizedSolution G φ (hn := hn) q v with hs
  obtain ⟨j, hjprof, hj⟩ := cov.covers (m + 2) hn X s
  set c := cov.chart (m + 2) hn X j with hc
  obtain ⟨-, ξ, hU, hgood, hEq⟩ := hj.self_of_nhds rfl
  obtain ⟨hx, hz⟩ := chords_of_profile c.2.toUniversalChart c.1 s
    c.2.toUniversalChart_centredAt hjprof.symm
  have hdom : (harmonicNormalizedSource hn c.1.d).domain (domainParameter hn s.d) = s.d.val :=
    source_domain_domainParameter hn c.1.d s.d
  have hbV : (ξ, domainParameter hn s.d) ∈ c.2.model.valueRegion c.2.valueRadius := (c.2.U_subset hU).2
  obtain ⟨w, hw⟩ := exists_polygon_cast_source (G := G) (φ := φ) (X := X) q hdom s.u
  have hzero : c.2.model.sectionMap (q, (ξ, domainParameter hn s.d)) = 0 := by
    refine c.2.exact (ξ, domainParameter hn s.d) hbV.1 hbV.2 q _ w ?_
    intro y hy
    rw [hw]
    exact (hEq (hdom ▸ hy)).symm
  have hconf_dom : s.toConfiguration.val.1 =
      (harmonicNormalizedSource hn c.1.d).domain (domainParameter hn s.d) := hdom.symm
  have hconf_sol : EqOn s.toConfiguration.val.2.solution.toFun
      (c.2.model.T.map ξ ∘ (harmonicNormalizedSource hn c.1.d).discTransportInverse
        (domainParameter hn s.d)) s.toConfiguration.val.1.surface := by
    intro y hy
    rw [UniversalSolution.toConfiguration_solution]
    exact (hEq hy).symm
  have hmod : moduliPoint (selectedGeometry G φ q) X x z s.toConfiguration =
      moduliPoint (selectedGeometry G φ q) X x z v := moduliPoint_normalizedSolution v
  let b : {b // b ∈ goodRegion c q ∧ c.2.model.sectionMap (q, b) = 0} :=
    ⟨(ξ, domainParameter hn s.d), ⟨hU, hgood⟩, hzero⟩
  obtain ⟨C,hreal,hcov,hpar,rep,qc,hrC,hrep⟩ :=
    exists_goodRealizedChart_with_witness (m := m) (hn := hn) (X := X) cov
      (q := q) hq j (x := x) (z := z) hx hz b gap hgap
  have htarget : moduliPoint (selectedGeometry G φ q) X x z v ∈ C.quotientChart.target :=
    hmod ▸ (hcov b s.toConfiguration hconf_dom hconf_sol)
  refine ⟨C, ⟨(C.realized_iff (selectedGeometry G φ q) X x z hn
    (Chart.selectedBranes G φ) (selectedWeight G φ) gap).2
    ⟨hreal,hpar c.2.centreParity⟩, ?_⟩, htarget⟩
  subst C
  obtain ⟨U,hU⟩ := Floer.Polygon.exists_filled ((selectedGeometry G φ c.1.a).expand (m+2) X c.1.d.val)
    c.1.u (fun i ↦ isClosed_decoratedLabels G (FloerGeometry.sideLabels X i))
  intro e he hEq
  have hr := hrep ⟨e,he,hEq⟩
  obtain ⟨hidx,hclass⟩ := fixedIndex_eq_of_nativeCentre (q := q) (x := x) (z := z) c hx hz
    U hU he (rep ⟨e,he,hEq⟩) hr.1 (fun _ _ ↦ congrFun hr.2 _)
  change ((fderiv ℝ (fun y ↦ c.2.model.sectionMap (q,y)) e).comp
    (ContinuousLinearMap.inl ℝ c.2.model.W (Fin (m+2-2) → ℝ))).index =
    ind ((selectedGeometry G φ q).configurationClass X x z (rep ⟨e,he,hEq⟩))
  exact hidx.trans ((hcentre c hx hz U hU).trans (congrArg ind hclass).symm)

end JainFirst.Unconditional.Polygon.Index
