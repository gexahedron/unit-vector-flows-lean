module

public import JainFirst.Pairwise.TrineSpatialRelativeChainThom
public import JainFirst.Pairwise.TrineSpatialGeometricIndexCoherence
public import JainFirst.Pairwise.TrineHeightChainEnergy
public import JainFirst.Pairwise.TrineNativeDeterminantMaslov
import all JainFirst.Pairwise.TrineNativeDeterminantMaslov
import all JainFirst.Pairwise.TrineNativeSignedBlockClass
import all JainFirst.Pairwise.TrineSpatialCompactTubeFormula
import all JainFirst.Floer.StripClassCore
import all JainFirst.Native.BlockClosedDeterminantMaslov
import all JainFirst.Native.BlockDeterminantMaslov
import all JainFirst.StripRelativeClassSquareCore

/-!
# Relative energy and index of actual matched chains

The source strip minus its matched finite chain defines an actual closed
labelled class. Literal determinant-section traces lift this difference to
the Thom pair. Closed area monotonicity and cancellation of the physical
chord corrections identify its energy with its full index difference.
No conservation of the source polygon class is assumed.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Complex Function Manifold Set TauCeti
open scoped BigOperators Manifold unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Native.Slice.Block Native.StripAnalysis TrineReindex TrineThomChain TiltedTorus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "A" => TopCat.of TrineProduct
local notation "B" => TopCat.of (Fin 3 → UnitSphere)
local notation "L" => stripLabels globalTrine globalEquators
local notation "K" => stripLabels (vertexTorus 0) trine
local notation "Line" => blockDeterminantSquareCore
local notation "V" => TopCat.of blockDeterminantSquareCore.TotalSpace

/-- The actual source-minus-chain closed class has energy equal to π times
its full spatial index difference. Endpoint matching is the only chain
conservation hypothesis. Stationary components are allowed. -/
theorem trineSpatial_geometricIndexData_relativeChain_energy
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) (C : TrineChordEndNormalization ε)
    (form : SymplecticForm H) (hform : ∀ v w, (inner ℂ v w).im = form v w)
    {D : StripData trineProductForm}
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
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
    (hIn : inputs (Fin.last N) = input) :
    u.energy - (∑ i, (v i).energy) = Real.pi * ((m - ∑ i, index i : ℤ) : ℝ) := by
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
  let F := trineNativeBlockMap.hom.comp u.map
  let Fs (i : Fin (N + 1)) := trineNativeBlockMap.hom.comp (v i).map
  let hF₀ (s : I) := hMaps false (u.atLower s)
  let hF₁ (s : I) := hMaps true (u.atUpper s)
  let hFs₀ (i : Fin (N + 1)) (s : I) := hMaps false ((v i).atLower s)
  let hFs₁ (i : Fin (N + 1)) (s : I) := hMaps true ((v i).atUpper s)
  let ec (x : HamiltonianChord D globalTrine globalEquators) :=
    signedChordEndChain K true false (trineNativeBlockMap.hom.comp x.val)
      (hMaps false x.property.1) (hMaps true x.property.2.1)
  have hb {a b : HamiltonianChord D globalTrine globalEquators} (w : Strip D a b) :
      PolygonClass.boundary (X := B) K (signedSquareClass K true false
        (trineNativeBlockMap.hom.comp w.map)
        (fun s ↦ hMaps false (w.atLower s)) (fun s ↦ hMaps true (w.atUpper s))) =
        ec a - ec b := by
    rw [signedSquareClass_boundary_eq_endChain_sub]
    have hi : signedSquareEnd (trineNativeBlockMap.hom.comp w.map) 1 =
        trineNativeBlockMap.hom.comp a.val :=
      ContinuousMap.ext fun t ↦ congrArg trineNativeBlockMap (w.atInput t)
    have ho : signedSquareEnd (trineNativeBlockMap.hom.comp w.map) 0 =
        trineNativeBlockMap.hom.comp b.val :=
      ContinuousMap.ext fun t ↦ congrArg trineNativeBlockMap (w.atOutput t)
    simp only [hi, ho, ec]
  have hB : PolygonClass.boundary (X := B) K
      (signedSquareClass K true false F hF₀ hF₁ -
        ∑ i, signedSquareClass K true false (Fs i) (hFs₀ i) (hFs₁ i)) = 0 := by
    rw [map_sub, map_sum]
    dsimp only [F, Fs, hF₀, hF₁, hFs₀, hFs₁]
    simp_rw [hb]
    rw [trine_chain_sum_sub _ _ (fun i ↦ congrArg ec (hMatch i)), hIn, ← hOut, sub_self]
  let closed : (PolygonClass.boundary (X := B) K).ker :=
    ⟨signedSquareClass K true false F hF₀ hF₁ -
      ∑ i, signedSquareClass K true false (Fs i) (hFs₀ i) (hFs₁ i), hB⟩
  have hW : blockClosedThomMaslov 0 closed = G.winding - ∑ i, (Gs i).winding := by
    have hw := closedLabelledThomWinding_signedSquare_sub_sum (X := B) Line K
      (blockDeterminantSectionVector 0) (continuous_blockDeterminantSectionVector 0)
      (blockDeterminantSectionVector_ne_zero 0) true false F Fs hF₀ hF₁ hFs₀ hFs₁
      closed rfl G.square (fun i ↦ (Gs i).square) G.projection (fun i ↦ (Gs i).projection)
      (G.horizontalSection false) (G.horizontalSection true)
      (fun i ↦ (Gs i).horizontalSection false) (fun i ↦ (Gs i).horizontalSection true)
      (squareVerticalChain_telescope (TopPair.Hom.fst G.square).hom
        (fun i ↦ (TopPair.Hom.fst (Gs i).square).hom) hfl hfr hfm)
    change blockClosedThomMaslov 0 closed = G.winding - ∑ i, (Gs i).winding at hw
    exact hw
  have hClosedNative : PolygonClass.boundary (X := A) L
      (u.polygonClass - ∑ i, (v i).polygonClass) = 0 := by
    rw [map_sub, trineStrip_boundary_eq_endChain_sub,
      trineStripChain_boundary inputs outputs v hMatch, hIn, ← hOut, sub_self]
  let native : (PolygonClass.boundary (X := A) L).ker :=
    ⟨u.polygonClass - ∑ i, (v i).polygonClass, hClosedNative⟩
  have hMaslov : trineNativeClosedDeterminantMaslov native =
      G.winding - ∑ i, (Gs i).winding := by
    calc
      trineNativeClosedDeterminantMaslov native = blockClosedDeterminantMaslov 0 closed := by
        change blockDeterminantMaslov 0 (push (u.polygonClass - ∑ i, (v i).polygonClass)) =
          blockDeterminantMaslov 0 (signedSquareClass K true false F hF₀ hF₁ -
            ∑ i, signedSquareClass K true false (Fs i) (hFs₀ i) (hFs₁ i))
        rw [map_sub, map_sum, hpush u]
        exact congrArg (blockDeterminantMaslov 0) (congrArg
          (fun z ↦ signedSquareClass K true false F hF₀ hF₁ - z)
          (Finset.sum_congr rfl fun i _ ↦ hpush (v i)))
      _ = blockClosedThomMaslov 0 closed := by
        rw [blockClosedThomMaslov_eq_blockClosedDeterminantMaslov]
        rfl
      _ = G.winding - ∑ i, (Gs i).winding := hW
  have hAreaSource : trineNativeClassArea u.polygonClass =
      u.energy - (input.hamiltonianIntegral - output.hamiltonianIntegral) := by
    obtain ⟨oi, bi, hi⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ input
    obtain ⟨oo, bo, ho⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ output
    exact trineNativeClassArea_eq_energy_sub_hamiltonian u ho hi
  have hArea := trineNativeClassArea_eq_pi_mul_closedDeterminantMaslov native
  change trineNativeClassArea (u.polygonClass - ∑ i, (v i).polygonClass) = _ at hArea
  rw [map_sub, hAreaSource,
    prescribedHeight_stripChain_area_eq_energy_sub_ends ε D hH hε hπ inputs outputs v hMatch,
    hIn, ← hOut, hMaslov] at hArea
  have hCorrection : G.correction true - G.correction false =
      ∑ i, ((Gs i).correction true - (Gs i).correction false) := by
    have ht := sum_end_differences (fun i ↦ (Gs i).correction true)
      (fun i ↦ (Gs i).correction false)
      (fun i ↦ (Gs i.castSucc).correction_eq_at_matched_ends (Gs i.succ) hH false true (hm i))
    rw [(Gs (Fin.last N)).correction_eq_at_matched_ends G hH false false hr,
      ← G.correction_eq_at_matched_ends (Gs 0) hH true true hl] at ht
    simp only [Finset.sum_sub_distrib] at ht ⊢
    linarith
  have hIndex : ((m - ∑ i, index i : ℤ) : ℝ) * (2 * Real.pi) =
      ((G.winding - ∑ i, (Gs i).winding : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [Int.cast_sub, Int.cast_sum, Int.cast_sub, Int.cast_sum,
      sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul]
    have hu := G.index_eq_winding_add_corrections
    have hs := Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset (Fin (N + 1)))) ↦
      (Gs i).index_eq_winding_add_corrections
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hs
    have he := hCorrection
    rw [Finset.sum_sub_distrib] at he
    linarith
  have hSum := mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hIndex
  rw [← hSum] at hArea
  linarith

end JainFirst.Pairwise.TrineAmbient
