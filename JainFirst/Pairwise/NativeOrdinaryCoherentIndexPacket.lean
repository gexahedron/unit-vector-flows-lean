module

public import JainFirst.Pairwise.NativeOrdinaryCoherentIndexCarrier
public import JainFirst.Pairwise.NativeOrdinaryCoherentIndexProjection
public import JainFirst.Floer.HamiltonianStationaryClassCore
import JainFirst.Floer.SplitProductIsolatedFactors
import JainFirst.Floer.HamiltonianStationaryStripCore

/-!
# Index addition at every original packet weight

The original packet already retains finite-chain index additivity for
the actual local spatial derivatives at its weight. Only class addition
is needed here, so no additional relative-energy cap is necessary.

A stationary strip has zero labelled class. Applying that retained chain
law to two identical copies proves that its certified native index is
zero. The moving factors keep their exact accepted derivatives, and the
stationary factors keep their original index-zero derivatives. Projecting
the original graph class identity to each vertex then gives the local
index identities. Their sum is the index of the unchanged retained graph
product chart. This proves index two for the entire original carrier at
one later neck of any supplied correction family, at every packet weight.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeOrdinaryCoherentIndex

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 TrineAmbient TrineReindex
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Recovery
  JainFirst.Unconditional.StageGluing.BaseCorrection
open NativeBaseStage NativeBaseStageRelativeRetainedProduct NativeSelectedStageChain
  NativeSelectedStageChainFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance coherentPacketIndexFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The finite-chain law already retained by the original packet forces
the index of every stationary certified native realization to be zero.
The source and both pieces are the SAME stationary strip at the SAME
weight, with its SAME full end chord and certified transport. -/
theorem stationary_nativeIndex_eq_zero_of_finiteChain
    {D : StripData trineProductForm} {δ : ℝ}
    (hAdd : TrineSpatialFiniteChainIndexAdditivity D δ)
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D input output) (hu : ¬u.Nonstationary)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (hCert : ∀ j, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) j) (T.coords j).matrix)
    {n : ℤ} (hNative : TrineSpatialSectionHasIndex u T δ n) : n = 0 := by
  have hStationary := (stationaryStrip_iff_not_nonstationary D u).2 hu
  have hEnds : output = input := stationaryStrip_endpoints D u hStationary
  subst output
  have hClass : u.polygonClass = 0 := stationaryStrip_polygonClass_zero u hStationary
  have hTwo := hAdd input input u T n hCert hNative 1
    (fun _ ↦ input) (fun _ ↦ input) (fun _ ↦ u) (fun _ ↦ T) (fun _ ↦ n)
    (fun _ ↦ hCert) (fun _ ↦ hNative) rfl (fun _ ↦ rfl) rfl (by
      change u.polygonClass = ∑ _ : Fin 2, u.polygonClass
      simp only [hClass, Finset.sum_const_zero])
  change n = ∑ _ : Fin 2, n at hTwo
  have hDouble : n = n + n := by simpa only [Fin.sum_univ_two] using hTwo
  omega

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ axes F aL)
  {δ : ℝ}

local notation "D" => (F.data aL)
local notation "BaseChord" => mixedStageChord G (P.data ∅) ∅
local notation "cr" => localBaseChord G φ F aL P
local notation "bs" => localBaseStrip G φ F aL P
local notation "Choice" i:max o:max u:max => RetainedBaseProductChoice G φ F aL P δ i o u

/-- Every exact factor of the caller's retained product has its certified
native index at the original packet weight. The stationary comparison
uses the packet's existing class-additivity law; no relative-index cap or
new local chart is required. -/
theorem retainedProductChoice_nativeIndices_of_packet
    {rate : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    {input output : BaseChord} {u : Strip (P.data ∅) input output} (Q : Choice input output u) :
    ∀ v, NativeIndexAtRetainedFactor (bs v u) (Q.localChart v) (Q.localCenter v) := by
  obtain ⟨_, hAcc, _, _, _, hAdd, _⟩ := hPacket
  intro v
  by_cases hv : (bs v u).Nonstationary
  · exact Q.moving_nativeIndex_of_pairAcceptance hAcc v hv
  · let w := bs v u
    have hSmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Fin 3)) ∞
        (stripMap (trineSpatialIndexedMap w.map)) Floer.closedStrip :=
      contMDiff_toPi.comp_contMDiffOn w.smooth
    obtain ⟨T, hCert⟩ := exists_stripProductTransport_certified (trineSpatialIndexedMap w.map) hSmooth
    obtain ⟨n, hNative⟩ := trineHeight_actualIndex_of_pairAcceptance
      P.local_pos P.local_lt_pi F aL hAcc w T hCert
    have hn := stationary_nativeIndex_eq_zero_of_finiteChain hAdd w hv T hCert hNative
    obtain ⟨hFred, hZero⟩ := (Q.localModel v).2 hv
    refine ⟨hFred, T, hCert, ?_⟩
    rw [hZero, ← hn]
    exact hNative

/-- Original class addition gives exact full index addition on the
caller-fixed base product family at ANY original packet weight. The
graph class is projected to each literal local strip, the packet's
existing finite-chain law is applied there, and the exact derivatives
are summed on the retained graph products. -/
theorem base_index_add_of_packet
    {rate : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (Q : ∀ (i o : BaseChord) (u : Strip (P.data ∅) i o), Choice i o u)
    {input middle output : BaseChord}
    (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle)
    (source : Strip (P.data ∅) input output)
    (hClass : source.polygonClass = u.polygonClass + v.polygonClass) :
    (fderiv ℝ (Q input output source).chart.sectionMap (Q input output source).center).index =
      (fderiv ℝ (Q middle output u).chart.sectionMap (Q middle output u).center).index +
        (fderiv ℝ (Q input middle v).chart.sectionMap (Q input middle v).center).index := by
  have hAdd : TrineSpatialFiniteChainIndexAdditivity D δ := by
    obtain ⟨_, _, _, _, _, hAdd, _⟩ := hPacket
    exact hAdd
  let j (i o : BaseChord) (w : Strip (P.data ∅) i o) (k : V) : ℤ :=
    (fderiv ℝ ((Q i o w).localChart k).sectionMap ((Q i o w).localCenter k)).index
  have hLocal (i o : BaseChord) (w : Strip (P.data ∅) i o) :=
    retainedProductChoice_nativeIndices_of_packet G φ F aL P hPacket (Q i o w)
  have hIndex (i o : BaseChord) (w : Strip (P.data ∅) i o) :
      (fderiv ℝ (Q i o w).chart.sectionMap (Q i o w).center).index = ∑ k, j i o w k :=
    (retainedProductChoice_fredholm_index G φ F aL P (Q i o w) (hLocal i o w)).2
  have hFactor (k : V) : j input output source k = j middle output u k + j input middle v k := by
    obtain ⟨T, hCert, hNative⟩ := (hLocal input output source k).2
    obtain ⟨Tu, hCertu, hNativeu⟩ := (hLocal middle output u k).2
    obtain ⟨Tv, hCertv, hNativev⟩ := (hLocal input middle v k).2
    let inputs : Fin 2 → HamiltonianChord D globalTrine globalEquators :=
      Fin.cases (cr k middle) (fun _ ↦ cr k input)
    let outputs : Fin 2 → HamiltonianChord D globalTrine globalEquators :=
      Fin.cases (cr k output) (fun _ ↦ cr k middle)
    let pieces : ∀ i : Fin 2, Strip D (inputs i) (outputs i) :=
      Fin.cases (bs k u) (fun _ ↦ bs k v)
    let transports : ∀ i : Fin 2, StripProductTransport (trineSpatialIndexedMap (pieces i).map) :=
      Fin.cases Tu (fun _ ↦ Tv)
    let indices : Fin 2 → ℤ := Fin.cases (j middle output u k) (fun _ ↦ j input middle v k)
    have hCerts (i : Fin 2) (l : Fin 3) : SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap (pieces i).map) l)
        ((transports i).coords l).matrix := by
      fin_cases i
      · exact hCertu l
      · exact hCertv l
    have hNatives (i : Fin 2) : TrineSpatialSectionHasIndex (pieces i) (transports i) δ (indices i) := by
      fin_cases i
      · exact hNativeu
      · exact hNativev
    have hMatch : ∀ i : Fin 1, inputs i.castSucc = outputs i.succ := by
      intro i
      fin_cases i
      rfl
    have hClasses : (bs k source).polygonClass = ∑ i, (pieces i).polygonClass := by
      rw [Fin.sum_univ_two]
      exact localBaseStrip_polygonClass_add G φ F aL P u v source hClass k
    have h := hAdd (cr k input) (cr k output) (bs k source) T
      (j input output source k) hCert hNative 1 inputs outputs pieces transports indices
      hCerts hNatives rfl hMatch rfl hClasses
    change j input output source k = ∑ i : Fin 2, indices i at h
    rw [Fin.sum_univ_two] at h
    change j input output source k = j middle output u k + j input middle v k at h
    exact h
  simp only [hIndex]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ hFactor k

variable (hw : StageWeight G φ P δ)

/-- The same original-packet class-to-index theorem at every stage.
The base proof uses only the packet's finite-chain field, and the proper
proof uses the existing selected-section relative index formula. -/
theorem retainedIndex_add_of_packet
    {rate : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (Q : ∀ (i o : BaseChord) (u : Strip (P.data ∅) i o), Choice i o u)
    {stage : Finset E} {input middle output : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) middle output) (v : Strip (P.data stage) input middle)
    (source : Strip (P.data stage) input output)
    (hClass : source.polygonClass = u.polygonClass + v.polygonClass) :
    retainedIndex G φ F aL P hw Q source =
      retainedIndex G φ F aL P hw Q u + retainedIndex G φ F aL P hw Q v := by
  by_cases hs : stage = ∅
  · subst stage
    simp only [retainedIndex_base]
    exact base_index_add_of_packet G φ F aL P hPacket Q u v source hClass
  · simp only [retainedIndex_proper G φ F aL P hw Q hs]
    let inputs : Fin (1 + 1) → mixedStageChord G (P.data stage) stage :=
      Fin.cases middle (fun _ ↦ input)
    let outputs : Fin (1 + 1) → mixedStageChord G (P.data stage) stage :=
      Fin.cases output (fun _ ↦ middle)
    let pieces : ∀ i : Fin (1 + 1), Strip (P.data stage) (inputs i) (outputs i) :=
      Fin.cases u (fun _ ↦ v)
    have hMatch : ∀ i : Fin 1, inputs i.castSucc = outputs i.succ := by
      intro i
      fin_cases i
      rfl
    have hZero : stageClosedDifference G source inputs outputs pieces rfl hMatch rfl = 0 := by
      apply Subtype.ext
      change mixedStagePairClassMap G stage (source.polygonClass - ∑ i, (pieces i).polygonClass) = 0
      rw [Fin.sum_univ_two]
      change mixedStagePairClassMap G stage
        (source.polygonClass - (u.polygonClass + v.polygonClass)) = 0
      rw [hClass, sub_self, map_zero]
    have hIndex := selectedSection_index_sub_sum_eq_maslov
      G φ P hw hs source inputs outputs pieces rfl hMatch rfl
    rw [hZero, map_zero, Fin.sum_univ_two] at hIndex
    change (selectedSection G φ P hw hs source).linearization.index -
      ((selectedSection G φ P hw hs u).linearization.index +
        (selectedSection G φ P hw hs v).linearization.index) = 0 at hIndex
    exact sub_eq_zero.mp hIndex

/-- At any original packet weight, a common later neck gives index two
for the entire original rigid-pair carrier of the supplied family. Both
component indices and carrier finiteness come from the original packet
and original regularity; no relative-index premise is added. -/
theorem exists_packetIndexTwoNeck
    {rate : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRegular : AllStripsRegular G φ P hw)
    (Q : ∀ (i o : BaseChord) (u : Strip (P.data ∅) i o), Choice i o u)
    (S : StageCorrectionFamily P hw) :
    ∃ N : ℝ, ∃ hN : S.threshold ≤ N,
      ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
        retainedIndex G φ F aL P hw Q (S.nativeStrip b R (hN.trans hR)) = 2 := by
  obtain ⟨N, hN, hInvariant⟩ := S.exists_invariantNeck
    (finite_allStageBrokenConfigurations G φ hPacket P hw hRegular)
  refine ⟨N, hN, fun b R hR ↦ ?_⟩
  have hIndex := retainedIndex_add_of_packet G φ F aL P hw hPacket Q b.left.val b.right.val
    (S.nativeStrip b R (hN.trans hR)) (hInvariant b R hR).2.1
  obtain ⟨hLeft, hRight⟩ := carrier_component_indices_one G φ F aL P hw hPacket hRegular Q b
  simpa only [hLeft, hRight, one_add_one_eq_two] using hIndex

/-- Exact full-derivative readout for every original packet weight.
The base summand uses the original supplied Q.chart at Q.center; the
proper summand uses the original selectedSection. A single common neck
works on the complete unchanged carrier. -/
theorem exists_packetFullDerivativeIndexTwoNeck
    {rate : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRegular : AllStripsRegular G φ P hw)
    (Q : ∀ (i o : BaseChord) (u : Strip (P.data ∅) i o), Choice i o u)
    (S : StageCorrectionFamily P hw) :
    ∃ N : ℝ, ∃ hN : S.threshold ≤ N,
      ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
        match b with
        | .inl b =>
            (selectedSection G φ P hw b.1.property
              (S.nativeStrip (.inl b) R (hN.trans hR))).linearization.index = 2
        | .inr b =>
            (fderiv ℝ (Q b.1 b.2.1 (S.nativeStrip (.inr b) R (hN.trans hR))).chart.sectionMap
              (Q b.1 b.2.1 (S.nativeStrip (.inr b) R (hN.trans hR))).center).index = 2 := by
  obtain ⟨N, hN, hIndex⟩ := exists_packetIndexTwoNeck G φ F aL P hw hPacket hRegular Q S
  refine ⟨N, hN, fun b R hR ↦ ?_⟩
  have h := hIndex b R hR
  cases b with
  | inl b =>
      simpa only [retainedIndex_proper G φ F aL P hw Q b.1.property] using h
  | inr b =>
      simpa only [retainedIndex_base, AllStageBrokenConfigurations.input,
        AllStageBrokenConfigurations.output] using h

end JainFirst.Pairwise.NativeOrdinaryCoherentIndex
