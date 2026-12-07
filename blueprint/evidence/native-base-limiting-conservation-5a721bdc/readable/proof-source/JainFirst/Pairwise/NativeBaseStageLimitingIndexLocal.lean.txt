module

public import JainFirst.Pairwise.TrineHeightSelectedIndexPhase
public import JainFirst.Pairwise.TrineHeightRegularIndexPositive
public import JainFirst.Pairwise.TrineHeightDiagonalIndexEnergy
public import JainFirst.Pairwise.TrineHeightRelativeChainIndex
public import JainFirst.Pairwise.NativeBaseStageOriginalPacket

/-!
# Actual local indices for the original base product

A single positive cap precedes the local datum and its original positive
weight. Below that cap every actual local strip has one retained certified
transport and an integer realized by its full completed spatial derivative.
The original local regularity supplies nonnegative indices, strictly positive
indices on nonstationary strips, and zero indices on stationary strips.

The source-minus-chain energy formula concerns those same actual operators
and complete original chord paths. It does not assume conservation of class,
energy, or the absence of concentration. These local data are the inputs to
the literal vertex-product construction in `NativeBaseStageLimitingIndex`.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStageLimiting

open Floer Floer.V4 TrineAmbient NativeBaseStage NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance baseLimitingIndexExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- One actual index realization for every original local strip, at one
unchanged weight. The transport and full spatial-index witnesses are retained
as data, so later product operators use precisely these factors. -/
structure LocalIndexSystem (D : StripData trineProductForm) (δ : ℝ) where
  transport : ∀ {i o : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D i o), StripProductTransport (trineSpatialIndexedMap u.map)
  index : ∀ {i o : HamiltonianChord D globalTrine globalEquators}, Strip D i o → ℤ
  certified : ∀ {i o : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D i o) j, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) j) ((transport u).coords j).matrix
  hasIndex : ∀ {i o : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D i o), TrineSpatialSectionHasIndex u (transport u) δ (index u)
  index_nonneg : ∀ {i o : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D i o), 0 ≤ index u
  index_pos : ∀ {i o : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D i o), u.Nonstationary → 1 ≤ index u
  index_zero : ∀ {i o : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D i o), ¬u.Nonstationary → index u = 0
  relative_energy : ∀ {input output : HamiltonianChord D globalTrine globalEquators}
    (source : Strip D input output) {N : ℕ}
    (inputs outputs : Fin (N + 1) → HamiltonianChord D globalTrine globalEquators)
    (u : ∀ i, Strip D (inputs i) (outputs i)),
    output = outputs 0 →
    (∀ i : Fin N, inputs i.castSucc = outputs i.succ) →
    inputs (Fin.last N) = input →
    source.energy - (∑ i, (u i).energy) =
      Real.pi * ((index source - ∑ i, index (u i) : ℤ) : ℝ)

/-- Choose the common index cap before choosing any member of the local
family. The constructor uses its original full Hamiltonian, round ends,
unchanged weight and actual off-centre regularity. -/
theorem exists_localIndexSystem_cap (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (F : TrineKleinHilbertHeightFamily ε)
      (aL : JainFirst.Analysis.HilbertParameters) (δ : ℝ),
      0 < δ → δ < κ →
      (∀ (i o : HamiltonianChord (F.data aL) globalTrine globalEquators)
        (u : Strip (F.data aL) i o), u.Nonstationary →
        Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      Nonempty (LocalIndexSystem (F.data aL) δ) := by
  classical
  obtain ⟨κP, hκP, hPhase⟩ :=
    exists_trineHeight_family_uniform_native_cappedPhase ε hε hπ
  obtain ⟨κPos, hκPos, hPositive⟩ :=
    exists_trineHeight_family_uniform_actualIndex_pos_of_offCenter ε hε hπ
  obtain ⟨κZ, hκZ, hZero⟩ :=
    exists_trineHeight_family_uniform_stationary_index_zero ε hε hπ
  obtain ⟨κR, hκR, hRelative⟩ :=
    exists_trineHeight_family_uniform_relativeChain_energy_index ε hε hπ
  refine ⟨min κP (min κPos (min κZ κR)),
    lt_min hκP (lt_min hκPos (lt_min hκZ hκR)), ?_⟩
  intro F aL δ hδ hδκ hSelected
  have hδP := hδκ.trans_le (min_le_left _ _)
  have hRest := hδκ.trans_le (min_le_right _ _)
  have hδPos := hRest.trans_le (min_le_left _ _)
  have hRest' := hRest.trans_le (min_le_right _ _)
  have hδZ := hRest'.trans_le (min_le_left _ _)
  have hδR := hRest'.trans_le (min_le_right _ _)
  have hRealize (i o : HamiltonianChord (F.data aL) globalTrine globalEquators)
      (u : Strip (F.data aL) i o) :=
    hPhase (F.data aL) (F.height aL) (F.roundEnds aL) δ hδ hδP i o u
  choose T hCert R idx hIndex hCapped using hRealize
  have hPos (i o : HamiltonianChord (F.data aL) globalTrine globalEquators)
      (u : Strip (F.data aL) i o) (hu : u.Nonstationary) : 1 ≤ idx i o u :=
    hPositive (F.data aL) (F.height aL) (F.roundEnds aL) δ hδ hδPos i o u hu
      (Classical.choice (hSelected i o u hu)) (T i o u) (idx i o u) (hIndex i o u)
  have hStationary (i o : HamiltonianChord (F.data aL) globalTrine globalEquators)
      (u : Strip (F.data aL) i o) (hu : ¬u.Nonstationary) : idx i o u = 0 :=
    hZero (F.data aL) (F.height aL) (F.roundEnds aL) δ hδ hδZ i o u
      (T i o u) (hCert i o u) (idx i o u) (hIndex i o u) hu
  refine ⟨{
    transport := fun {i o} u ↦ T i o u
    index := fun {i o} u ↦ idx i o u
    certified := fun {i o} u ↦ hCert i o u
    hasIndex := fun {i o} u ↦ hIndex i o u
    index_nonneg := ?_
    index_pos := fun {i o} u hu ↦ hPos i o u hu
    index_zero := fun {i o} u hu ↦ hStationary i o u hu
    relative_energy := ?_ }⟩
  · intro i o u
    by_cases hu : u.Nonstationary
    · exact (by norm_num : (0 : ℤ) ≤ 1).trans (hPos i o u hu)
    · rw [hStationary i o u hu]
  · intro input output source N inputs outputs u hOut hMatch hIn
    exact hRelative (F.data aL) (F.height aL) (F.roundEnds aL) δ hδ hδR
      input output source (T input output source) (idx input output source)
      (hCert input output source) (hIndex input output source) N inputs outputs u
      (fun i ↦ T (inputs i) (outputs i) (u i))
      (fun i ↦ idx (inputs i) (outputs i) (u i))
      (fun i ↦ hCert (inputs i) (outputs i) (u i))
      (fun i ↦ hIndex (inputs i) (outputs i) (u i)) hOut hMatch hIn

/-- The complete original local packet already contains precisely the
regularity needed by the index constructor. Its other fields are retained;
no new local datum or weight is selected here. -/
theorem exists_originalPacket_localIndexSystem_cap
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ {rate δ : ℝ}
      (F : TrineKleinHilbertHeightFamily ε)
      (aL : JainFirst.Analysis.HilbertParameters),
      0 < δ → δ < κ → OriginalLocalPacket ε hε hπ rate δ F aL →
      Nonempty (LocalIndexSystem (F.data aL) δ) := by
  obtain ⟨κ, hκ, hConstruct⟩ := exists_localIndexSystem_cap ε hε hπ
  refine ⟨κ, hκ, ?_⟩
  intro rate δ F aL hδ hδκ hPacket
  obtain ⟨gap, hAcc, hOff⟩ :=
    originalLocalPacket_nativeFields ε hε hπ rate δ F aL hPacket
  exact hConstruct F aL δ hδ hδκ hOff

end JainFirst.Pairwise.NativeBaseStageLimiting
