module

public import JainFirst.Pairwise.TrineHeightIndexOneCompactness
public import JainFirst.Pairwise.TrineHeightCrossCircleSymmetry
public import JainFirst.Pairwise.TrineHeightIndexOneIsolation
public import JainFirst.Pairwise.TrineHeightFamilyIsolatedEnergy
public import JainFirst.Pairwise.NativeLabelEquiv
import all JainFirst.Floer.IsolatedStripCore
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# Finiteness of the whole original prescribed-height isolated fibres

Actual isolated regular strips have full index one. Unrestricted native
index-one compactness gives a convergent subsequence in the original
translation quotient, and actual index-one regularity makes its limit
isolated there. Thus no infinite sequence of distinct isolated quotient
points exists. This applies to every endpoint pair without an energy cutoff.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- One interval of weights, selected before the compatible datum, makes
every original isolated translation fibre finite under actual off-center
regularity of the nonstationary strips. There is no energy sublevel, gap
cutoff, supplied compactification or index-accounting hypothesis. -/
theorem exists_trineHeight_family_uniform_isolated_finite
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators),
        Finite (IsolatedStrip input output) := by
  classical
  obtain ⟨κK, hκK, hCompact⟩ :=
    exists_trineHeight_family_uniform_indexOne_native_compactness ε hε hπ
  obtain ⟨κP, hκP, hRep⟩ :=
    exists_trineHeight_family_uniform_isolated_indexOne_representative ε hε hπ
  obtain ⟨κR, hκR, hRegular⟩ :=
    exists_prescribedHeight_family_uniform_isolatedRegularity_of_offCenter ε hε hπ
  obtain ⟨κL, hκL, hLocal⟩ :=
    exists_trineHeight_family_uniform_isolated_of_actualIndex_one ε hε hπ
  refine ⟨min κK (min κP (min κR κL)),
    lt_min hκK (lt_min hκP (lt_min hκR hκL)),
    fun D hH hRound δ hδ hδκ hSelected input output ↦ ?_⟩
  have hδK := hδκ.trans_le (min_le_left _ _)
  have hRest := hδκ.trans_le (min_le_right _ _)
  have hδP := hRest.trans_le (min_le_left _ _)
  have hRest' := hRest.trans_le (min_le_right _ _)
  have hδR := hRest'.trans_le (min_le_left _ _)
  have hδL := hRest'.trans_le (min_le_right _ _)
  have hIsoRegular := hRegular D hH hRound δ hδ hδR
    (fun input output u hu _ ↦ hSelected input output u hu)
  apply Set.finite_univ_iff.mp
  by_contra hInfinite
  let carrier : Set (IsolatedStrip input output) := univ
  have hInfinite' : carrier.Infinite := hInfinite
  let f : ℕ ↪ carrier := Set.Infinite.natEmbedding carrier hInfinite'
  have hReps (n : ℕ) := hRep D hH hRound δ hδ hδP hIsoRegular input output (f n).val
  choose u hu T hPoint hEnergy hCert hIndex using hReps
  have hOne (n : ℕ) :
      ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
        (∀ i, SphereStripCertifiedTails
          (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) i) (T.coords i).matrix) ∧
        TrineSpatialSectionHasIndex (u n) T δ 1 :=
    ⟨T n, hCert n, hIndex n⟩
  obtain ⟨σ, _, v, hv, S, hσ, _, _, hQuotient, _, hCertS, hIndexS⟩ :=
    hCompact D hH hRound δ hδ hδK hSelected u hOne hu
  have hIsolatedV := hLocal D hH hRound δ hδ hδL input output v hv S hCertS hIndexS
    (Classical.choice (hSelected input output v hv))
  have hEventually : ∀ᶠ n in atTop,
      (f (σ n)).val.val = stripPoint D input output ⟨v, hv⟩ := by
    filter_upwards [hQuotient.eventually (hIsolatedV.mem_nhds (mem_singleton _))] with n hn
    have he : stripPoint D input output ⟨u (σ n), hu (σ n)⟩ =
        stripPoint D input output ⟨v, hv⟩ := mem_singleton_iff.mp hn
    exact (hPoint (σ n)).symm.trans he
  obtain ⟨N, hN⟩ := eventually_atTop.1 hEventually
  have he : f (σ N) = f (σ (N + 1)) :=
    Subtype.ext (Subtype.ext ((hN N le_rfl).trans (hN (N + 1) (Nat.le_succ N)).symm))
  exact (Nat.ne_of_lt (hσ (Nat.lt_succ_self N))) (f.injective he)

end JainFirst.Pairwise.TrineAmbient

namespace JainFirst.Pairwise.NativeTorusWeights

open Floer Floer.SplitProduct TrineAmbient NativeTrineWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- Whole-fibre finiteness on the unchanged native count carrier, with its
original labels and translation quotient topology, at the same family
interval. No restriction on the energy or endpoint pair is imposed. -/
theorem exists_nativeHeight_family_uniform_isolated_finite
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      ∀ (input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)),
        Finite (IsolatedStrip input output) := by
  obtain ⟨κ, hκ, hFinite⟩ := exists_trineHeight_family_uniform_isolated_finite ε hε hπ
  refine ⟨κ, hκ, fun D hH hRound δ hδ hδκ hSelected input output ↦ ?_⟩
  obtain ⟨x, rfl⟩ := nativeLabelChordEquiv.surjective input
  obtain ⟨y, rfl⟩ := nativeLabelChordEquiv.surjective output
  let := hFinite D hH hRound δ hδ hδκ hSelected x y
  exact Finite.of_equiv (IsolatedStrip x y)
    (nativeLabelIsolatedHomeomorph (x := x) (y := y)).toEquiv

end JainFirst.Pairwise.NativeTorusWeights
