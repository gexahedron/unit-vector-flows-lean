module

public import JainFirst.Pairwise.TrineSpatialGeometricIndexData
import all JainFirst.Pairwise.TrineNativeSignedBlockClass
import all JainFirst.Pairwise.TrineSpatialCompactTubeFormula
import all JainFirst.Floer.StripClassCore

/-!
# The actual section-winding sum of a strip chain

The original signed polygon-class relation is pushed through the actual
coordinate regrouping. Prescribed determinant sections agree on every
matched full chord face, so their vertical singular chains telescope.
The resulting equality of the original relative Thom classes yields the
integer winding sum. No index comparison is a premise.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Complex Function Manifold Set TauCeti
open scoped BigOperators Manifold unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Native.Slice.Block Native.StripAnalysis TrineReindex TrineThomChain TiltedTorus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "A" => TopCat.of TrineProduct
local notation "B" => TopCat.of (Fin 3 → UnitSphere)
local notation "L" => stripLabels globalTrine globalEquators
local notation "K" => stripLabels (vertexTorus 0) trine
local notation "Line" => blockDeterminantSquareCore

/-- The actual signed polygon relation and the matched original chords
force equality of the actual integer determinant-section windings. The
full relative sections and their original horizontal labels are retained. -/
theorem trineSpatial_geometricIndexData_chain_winding
    {ε : ℝ} (C : TrineChordEndNormalization ε)
    (form : SymplecticForm H) (hform : ∀ v w, (inner ℂ v w).im = form v w)
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : Strip D input output} {T : StripProductTransport (trineSpatialIndexedMap u.map)}
    {k : Bool → Bool × Bool} {R : TrineSpatialHeightModelReadout u T k} {m : ℤ}
    (G : TrineSpatialGeometricIndexData C form hform R m)
    {N : ℕ} {inputs outputs : Fin (N + 1) → HamiltonianChord D globalTrine globalEquators}
    {v : ∀ i, Strip D (inputs i) (outputs i)}
    {S : ∀ i, StripProductTransport (trineSpatialIndexedMap (v i).map)}
    {labels : Fin (N + 1) → Bool → Bool × Bool}
    {Rs : ∀ i, TrineSpatialHeightModelReadout (v i) (S i) (labels i)}
    {index : Fin (N + 1) → ℤ}
    (Gs : ∀ i, TrineSpatialGeometricIndexData C form hform (Rs i) (index i))
    (hOut : output = outputs 0)
    (hMatch : ∀ i : Fin N, inputs i.castSucc = outputs i.succ)
    (hIn : inputs (Fin.last N) = input)
    (hClass : u.polygonClass = ∑ i, (v i).polygonClass) : G.winding = ∑ i, (Gs i).winding := by
  classical
  have hl : k true = labels 0 true := by
    apply globalArcEndPoint_injective
    exact (G.endPoint true (0 : I)).symm.trans
      ((congrArg (fun a : HamiltonianChord D globalTrine globalEquators ↦ a.val (0 : I)) hOut).trans
        ((Gs 0).endPoint true (0 : I)))
  have hr : labels (Fin.last N) false = k false := by
    apply globalArcEndPoint_injective
    exact ((Gs (Fin.last N)).endPoint false (0 : I)).symm.trans
      ((congrArg (fun a : HamiltonianChord D globalTrine globalEquators ↦ a.val (0 : I)) hIn).trans
        (G.endPoint false (0 : I)))
  have hm (i : Fin N) : labels i.castSucc false = labels i.succ true := by
    apply globalArcEndPoint_injective
    exact ((Gs i.castSucc).endPoint false (0 : I)).symm.trans
      ((congrArg (fun a : HamiltonianChord D globalTrine globalEquators ↦ a.val (0 : I)) (hMatch i)).trans
        ((Gs i.succ).endPoint true (0 : I)))
  have hfl (t : I) : TopPair.Hom.fst G.square (0, t) = TopPair.Hom.fst (Gs 0).square (0, t) :=
    (G.endSection true t).trans
      ((congrArg (fun c ↦ trineChordDeterminantPath c t) hl).trans ((Gs 0).endSection true t).symm)
  have hfr (t : I) : TopPair.Hom.fst G.square (1, t) =
      TopPair.Hom.fst (Gs (Fin.last N)).square (1, t) :=
    (G.endSection false t).trans
      ((congrArg (fun c ↦ trineChordDeterminantPath c t) hr.symm).trans
        ((Gs (Fin.last N)).endSection false t).symm)
  have hfm (i : Fin N) (t : I) : TopPair.Hom.fst (Gs i.castSucc).square (1, t) =
      TopPair.Hom.fst (Gs i.succ).square (0, t) :=
    ((Gs i.castSucc).endSection false t).trans
      ((congrArg (fun c ↦ trineChordDeterminantPath c t) (hm i)).trans ((Gs i.succ).endSection true t).symm)
  have hMaps (j : Bool) : MapsTo trineNativeBlockMap (L j) (K (!j)) := by
    simpa only [globalTrine_eq_nativeLabels, globalEquators_eq_nativeLabels] using trineNativeBlockMap_mapsTo j
  let push : PolygonClass A L ⟶ PolygonClass B K :=
    PolygonClass.map (X := A) (Y := B) L K trineNativeBlockMap (fun j ↦ !j) hMaps
  have hpush {a b : HamiltonianChord D globalTrine globalEquators} (w : Strip D a b) :
      push w.polygonClass = signedSquareClass K true false (trineNativeBlockMap.hom.comp w.map)
        (fun s ↦ hMaps false (w.atLower s)) (fun s ↦ hMaps true (w.atUpper s)) := by
    exact (congrArg (fun c : PolygonClass A L ↦ push c) w.polygonClass_eq_signedSquareClass).trans
      (signedSquareClass_map (Y := TrineProduct) (W := Fin 3 → UnitSphere)
        L K false true w.map w.atLower w.atUpper trineNativeBlockMap (fun j ↦ !j) hMaps)
  have hClassPush : push u.polygonClass = ∑ i, push (v i).polygonClass := by
    calc
      push u.polygonClass = push (∑ i, (v i).polygonClass) :=
        congrArg (fun c : PolygonClass A L ↦ push c) hClass
      _ = ∑ i, push (v i).polygonClass := map_sum push.hom _ _
  have hBlock := (hpush u).symm.trans
    (hClassPush.trans (Finset.sum_congr rfl fun i _ ↦ hpush (v i)))
  have hWinding := signedSquare_winding_eq_sum (X := B) Line K
    (blockDeterminantSectionVector 0) (continuous_blockDeterminantSectionVector 0)
    (blockDeterminantSectionVector_ne_zero 0) true false
    (trineNativeBlockMap.hom.comp u.map) (fun i ↦ trineNativeBlockMap.hom.comp (v i).map)
    (fun s ↦ hMaps false (u.atLower s)) (fun s ↦ hMaps true (u.atUpper s))
    (fun i s ↦ hMaps false ((v i).atLower s)) (fun i s ↦ hMaps true ((v i).atUpper s))
    hBlock G.square (fun i ↦ (Gs i).square) G.projection (fun i ↦ (Gs i).projection)
    (G.horizontalSection false) (G.horizontalSection true)
    (fun i ↦ (Gs i).horizontalSection false) (fun i ↦ (Gs i).horizontalSection true)
    (squareVerticalChain_telescope (TopPair.Hom.fst G.square).hom
      (fun i ↦ (TopPair.Hom.fst (Gs i).square).hom) hfl hfr hfm)
  change G.winding = ∑ i, (Gs i).winding at hWinding
  exact hWinding

end JainFirst.Pairwise.TrineAmbient
