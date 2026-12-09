module

public import JainFirst.Pairwise.TrineSpatialClosedChainThom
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
# Actual closed-chain index and energy

The original strip classes of a closed matched chain form a closed labelled
class. The constructed determinant sections lift that very class to its
Thom class. Their integer windings therefore sum to its native Maslov
integer. Coherent physical chord corrections cancel, and relative area
monotonicity gives the total original energy from the full index sum.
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
local notation "B₃" => TopCat.of (Fin 3 → UnitSphere)
local notation "L" => stripLabels globalTrine globalEquators
local notation "K" => stripLabels (vertexTorus 0) trine
local notation "Line" => blockDeterminantSquareCore
local notation "V" => TopCat.of blockDeterminantSquareCore.TotalSpace

/-- The actual index equations and actual determinant-section squares
calibrate every closed matched chain against its original physical energy.
No desired energy, winding or index-sum identity is assumed. -/
theorem trineSpatial_geometricIndexData_closedChain_energy
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) (C : TrineChordEndNormalization ε)
    (form : SymplecticForm H) (hform : ∀ v w, (inner ℂ v w).im = form v w)
    {D : StripData trineProductForm}
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    {N : ℕ} (inputs outputs : Fin (N + 1) → HamiltonianChord D globalTrine globalEquators)
    (u : ∀ i, Strip D (inputs i) (outputs i))
    {T : ∀ i, StripProductTransport (trineSpatialIndexedMap (u i).map)}
    {labels : Fin (N + 1) → Bool → Bool × Bool}
    {R : ∀ i, TrineSpatialHeightModelReadout (u i) (T i) (labels i)}
    {index : Fin (N + 1) → ℤ}
    (G : ∀ i, TrineSpatialGeometricIndexData C form hform (R i) (index i))
    (hMatch : ∀ i : Fin N, inputs i.castSucc = outputs i.succ)
    (hClosed : inputs (Fin.last N) = outputs 0) :
    (∑ i, (u i).energy) = Real.pi * ((∑ i, index i : ℤ) : ℝ) := by
  classical
  have hm (i : Fin N) : labels i.castSucc false = labels i.succ true := by
    apply globalArcEndPoint_injective
    exact ((G i.castSucc).endPoint false (0 : I)).symm.trans
      ((congrArg (fun a : HamiltonianChord D globalTrine globalEquators ↦ a.val (0 : I))
        (hMatch i)).trans ((G i.succ).endPoint true (0 : I)))
  have hc : labels (Fin.last N) false = labels 0 true := by
    apply globalArcEndPoint_injective
    exact ((G (Fin.last N)).endPoint false (0 : I)).symm.trans
      ((congrArg (fun a : HamiltonianChord D globalTrine globalEquators ↦ a.val (0 : I))
        hClosed).trans ((G 0).endPoint true (0 : I)))
  have hsection (i : Fin N) (t : I) :
      TopPair.Hom.fst (G i.castSucc).square (1, t) =
        TopPair.Hom.fst (G i.succ).square (0, t) := by
    calc
      _ = trineChordDeterminantPath (labels i.castSucc false) t := by
        simpa using (G i.castSucc).endSection false t
      _ = trineChordDeterminantPath (labels i.succ true) t := by rw [hm i]
      _ = _ := by simpa using ((G i.succ).endSection true t).symm
  have hsectionClosed (t : I) :
      TopPair.Hom.fst (G (Fin.last N)).square (1, t) =
        TopPair.Hom.fst (G 0).square (0, t) := by
    calc
      _ = trineChordDeterminantPath (labels (Fin.last N) false) t := by
        simpa using (G (Fin.last N)).endSection false t
      _ = trineChordDeterminantPath (labels 0 true) t := by rw [hc]
      _ = _ := by simpa using ((G 0).endSection true t).symm
  have he (f g : C(I × I, V)) (a b : I) (h : ∀ t, f (a, t) = g (b, t)) :
      squareVerticalChain f a = squareVerticalChain g b := by
    apply congrArg squareSimplexChain
    exact ContinuousMap.ext fun q ↦ h (orientedEdge q)
  have hends : (∑ i, (squareVerticalChain (TopPair.Hom.fst (G i).square).hom 1 -
      squareVerticalChain (TopPair.Hom.fst (G i).square).hom 0)) = 0 := by
    rw [sum_end_differences
      (fun i ↦ squareVerticalChain (TopPair.Hom.fst (G i).square).hom 0)
      (fun i ↦ squareVerticalChain (TopPair.Hom.fst (G i).square).hom 1)
      (fun i ↦ he _ _ _ _ (hsection i)), he _ _ _ _ hsectionClosed, sub_self]
  have hMaps (j : Bool) : MapsTo trineNativeBlockMap (L j) (K (!j)) := by
    simpa only [globalTrine_eq_nativeLabels, globalEquators_eq_nativeLabels] using trineNativeBlockMap_mapsTo j
  let F (i : Fin (N + 1)) := trineNativeBlockMap.hom.comp (u i).map
  let hF₀ (i : Fin (N + 1)) (s : I) := hMaps false ((u i).atLower s)
  let hF₁ (i : Fin (N + 1)) (s : I) := hMaps true ((u i).atUpper s)
  let ec (x : HamiltonianChord D globalTrine globalEquators) :=
    signedChordEndChain K true false (trineNativeBlockMap.hom.comp x.val)
      (hMaps false x.property.1) (hMaps true x.property.2.1)
  have hb (i : Fin (N + 1)) :
      PolygonClass.boundary (X := B₃) K (signedSquareClass K true false (F i) (hF₀ i) (hF₁ i)) =
        ec (inputs i) - ec (outputs i) := by
    rw [signedSquareClass_boundary_eq_endChain_sub]
    have hi : signedSquareEnd (F i) 1 = trineNativeBlockMap.hom.comp (inputs i).val :=
      ContinuousMap.ext fun t ↦ congrArg trineNativeBlockMap ((u i).atInput t)
    have ho : signedSquareEnd (F i) 0 = trineNativeBlockMap.hom.comp (outputs i).val :=
      ContinuousMap.ext fun t ↦ congrArg trineNativeBlockMap ((u i).atOutput t)
    simp only [hi, ho, ec]
  have hB : PolygonClass.boundary (X := B₃) K
      (∑ i, signedSquareClass K true false (F i) (hF₀ i) (hF₁ i)) = 0 := by
    rw [map_sum]
    simp_rw [hb]
    rw [trine_chain_sum_sub _ _ (fun i ↦ congrArg ec (hMatch i)), hClosed, sub_self]
  let B : (PolygonClass.boundary (X := B₃) K).ker :=
    ⟨∑ i, signedSquareClass K true false (F i) (hF₀ i) (hF₁ i), hB⟩
  have hW : blockClosedThomMaslov 0 B = ∑ i, (G i).winding := by
    have hw := closedLabelledThomWinding_signedSquare_sum (X := B₃) (J := Fin (N + 1)) Line K
      (blockDeterminantSectionVector 0) (continuous_blockDeterminantSectionVector 0)
      (blockDeterminantSectionVector_ne_zero 0) true false F hF₀ hF₁ B rfl
      (fun i ↦ (G i).square) (fun i ↦ (G i).projection)
      (fun i ↦ (G i).horizontalSection false) (fun i ↦ (G i).horizontalSection true) hends
    change blockClosedThomMaslov 0 B = ∑ i, (G i).winding at hw
    exact hw
  have hClosedNative : PolygonClass.boundary (X := A) L (∑ i, (u i).polygonClass) = 0 := by
    rw [trineStripChain_boundary inputs outputs u hMatch, hClosed, sub_self]
  let native : (PolygonClass.boundary (X := A) L).ker := ⟨∑ i, (u i).polygonClass, hClosedNative⟩
  have hpush (i : Fin (N + 1)) : trineNativeClassToBlock (u i).polygonClass =
      signedSquareClass K true false (F i) (hF₀ i) (hF₁ i) := by
    rw [(u i).polygonClass_eq_signedSquareClass]
    exact signedSquareClass_map (Y := TrineProduct) (W := Fin 3 → UnitSphere)
      L K false true (u i).map (u i).atLower (u i).atUpper
      trineNativeBlockMap (fun j ↦ !j) hMaps
  have hMaslov : trineNativeClosedDeterminantMaslov native = ∑ i, (G i).winding := by
    calc
      trineNativeClosedDeterminantMaslov native = blockClosedDeterminantMaslov 0 B := by
        change blockDeterminantMaslov 0 (trineNativeClassToBlock (∑ i, (u i).polygonClass)) =
          blockDeterminantMaslov 0 (∑ i, signedSquareClass K true false (F i) (hF₀ i) (hF₁ i))
        rw [map_sum]
        exact congrArg (blockDeterminantMaslov 0) (Finset.sum_congr rfl fun i _ ↦ hpush i)
      _ = blockClosedThomMaslov 0 B := by
        rw [blockClosedThomMaslov_eq_blockClosedDeterminantMaslov]
        rfl
      _ = ∑ i, (G i).winding := hW
  have hArea := trineNativeClassArea_eq_pi_mul_closedDeterminantMaslov native
  change trineNativeClassArea (∑ i, (u i).polygonClass) = _ at hArea
  rw [prescribedHeight_stripChain_area_eq_energy_sub_ends ε D hH hε hπ inputs outputs u hMatch,
    hClosed, sub_self, sub_zero, hMaslov] at hArea
  have hCorrection : (∑ i, ((G i).correction true - (G i).correction false)) = 0 := by
    have ht := sum_end_differences (fun i ↦ (G i).correction true)
      (fun i ↦ (G i).correction false)
      (fun i ↦ (G i.castSucc).correction_eq_at_matched_ends (G i.succ) hH false true (hm i))
    rw [(G (Fin.last N)).correction_eq_at_matched_ends (G 0) hH false true hc, sub_self] at ht
    simp only [Finset.sum_sub_distrib] at ht ⊢
    linarith
  have hIndex : ((∑ i, index i : ℤ) : ℝ) * (2 * Real.pi) =
      ((∑ i, (G i).winding : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [Int.cast_sum, Int.cast_sum, Finset.sum_mul, Finset.sum_mul]
    have hs := Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset (Fin (N + 1)))) ↦
      (G i).index_eq_winding_add_corrections
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hs
    have he := hCorrection
    rw [Finset.sum_sub_distrib] at he
    linarith
  have hSum := mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hIndex
  rw [← hSum] at hArea
  exact hArea

end JainFirst.Pairwise.TrineAmbient
