module

public import JainFirst.Pairwise.TrineSpatialGeometricIndexCoherence
public import JainFirst.Pairwise.TrineSpatialGeometricChainWinding
public import JainFirst.Pairwise.TrineHeightChainIndex
import all JainFirst.Pairwise.TrineSpatialHeightCommonWeight

/-!
# Actual signed-class additivity of the native full index

The original polygon-class identity determines the sum of the actual
determinant-line windings.  The explicit physical chord corrections agree
at every matched end and telescope.  Thus the indices of the original
completed spatial derivatives add, for one positive weight interval chosen
before the compatible datum, the strips, and their certified transports.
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
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The actual signed polygon relation and the matched original chords
force the geometric full-index sum. The square sections and all correction
terms are retained in the constructed geometric data. -/
theorem trineSpatial_geometricIndexData_chain_additivity
    {ε : ℝ} (C : TrineChordEndNormalization ε)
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
    (hIn : inputs (Fin.last N) = input)
    (hClass : u.polygonClass = ∑ i, (v i).polygonClass) : m = ∑ i, index i := by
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
  have hWinding := trineSpatial_geometricIndexData_chain_winding C form hform G Gs
    hOut hMatch hIn hClass
  have hcl := G.correction_eq_at_matched_ends (Gs 0) hH true true hl
  have hcr := (Gs (Fin.last N)).correction_eq_at_matched_ends G hH false false hr
  have hcm (i : Fin N) := (Gs i.castSucc).correction_eq_at_matched_ends (Gs i.succ) hH false true (hm i)
  have hEnds : (∑ i, ((Gs i).correction true - (Gs i).correction false)) =
      G.correction true - G.correction false := by
    have ht := sum_end_differences (fun i ↦ (Gs i).correction true)
      (fun i ↦ (Gs i).correction false) hcm
    rw [hcr, ← hcl] at ht
    rw [Finset.sum_sub_distrib] at ht ⊢
    linarith
  have hIndex : (m : ℝ) * (2 * Real.pi) = ((∑ i, index i : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [G.index_eq_winding_add_corrections, hWinding, Int.cast_sum, Int.cast_sum,
      Finset.sum_mul, Finset.sum_mul]
    have hs := Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset (Fin (N + 1)))) ↦
      (Gs i).index_eq_winding_add_corrections
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hs
    have he := hEnds
    rw [Finset.sum_sub_distrib] at he
    linarith
  exact_mod_cast mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hIndex

/-- One positive weight interval, chosen before the compatible datum,
gives signed-class additivity for every finite chain of actual full native
section indices at certified transports. -/
theorem exists_trineHeight_family_uniform_actual_signedIndex_additivity
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ c : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint c.1 c.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ → TrineSpatialFiniteChainIndexAdditivity D δ := by
  classical
  obtain ⟨C⟩ := exists_trineChordEndNormalization ε hε hπ
  obtain ⟨κ₀, hκ₀, hPhase⟩ := exists_trineHeight_family_uniform_actualIndex_cappedPhase ε hε hπ
  obtain ⟨κ₁, hκ₁, hAngle⟩ := exists_trineHeight_family_uniform_actualIndex_boundaryAngle ε hε hπ C
  refine ⟨min κ₀ κ₁, lt_min hκ₀ hκ₁, fun D hH hRound δ hδ hδκ ↦ ?_⟩
  intro input output u T m hCert hIndex N inputs outputs v S index hCertS hIndices hOut hMatch hIn hClass
  let form := trineSpatialEuclideanForm u.map T D
  have hform := trineSpatialEuclideanForm_apply u.map T D
  have hData (a b : HamiltonianChord D globalTrine globalEquators)
      (w : Strip D a b) (S : StripProductTransport (trineSpatialIndexedMap w.map)) (n : ℤ)
      (hS : ∀ j, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap w.map) j) (S.coords j).matrix)
      (hi : TrineSpatialSectionHasIndex w S δ n) :
      ∃ R : TrineSpatialHeightModelReadout w S (trineHeightEndLabels ε hε hπ hH a b),
        Nonempty (TrineSpatialGeometricIndexData C form hform R n) := by
    obtain ⟨R, _, hR⟩ := hPhase D hH hRound δ hδ (hδκ.trans_le (min_le_left _ _)) a b w S hS
    exact ⟨R, nonempty_trineSpatialGeometricIndexData C form hform R n
      (trineHeightEndLabels_apply ε hε hπ hH a b)
      (hAngle D hH hRound δ hδ (hδκ.trans_le (min_le_right _ _)) a b w S hS
        (trineHeightEndLabels ε hε hπ hH a b)
        (trineHeightEndLabels_apply ε hε hπ hH a b) R n (hR n hi))⟩
  obtain ⟨R, ⟨G⟩⟩ := hData input output u T m hCert hIndex
  choose Rs hGs using fun i ↦ hData (inputs i) (outputs i) (v i) (S i) (index i) (hCertS i) (hIndices i)
  let Gs (i : Fin (N + 1)) := Classical.choice (hGs i)
  exact trineSpatial_geometricIndexData_chain_additivity C form hform hH G Gs hOut hMatch hIn hClass

end JainFirst.Pairwise.TrineAmbient
