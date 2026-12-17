module

public import JainFirst.Pairwise.NativeBaseStageProductDerivative
public import JainFirst.Pairwise.NativeBaseStageOriginalPacket
public import JainFirst.Pairwise.NativeSelectedStageChainEnergy
public import JainFirst.Pairwise.OrdinaryStageBaseEndApplication
public import JainFirst.Pairwise.TrineHeightRelativeChainIndex
public import JainFirst.Unconditional.PSS.NaryFilteredCounts

/-! Physical energy assembly for base source-minus-chain relative indices.
The literal graph strip and its literal local restrictions have equal
summed energies. Local energy-index identities therefore give the native
closed Maslov integer without a new Maslov decomposition assumption. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov

open Floer Floer.V4 NativeInterface.V2 GraphCoefficients TrineAmbient TrineReindex
open NativeBaseStage OrdinaryStageBase Unconditional.OrdinaryStage Unconditional.PSS
open NativeSelectedStageChain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance exponentFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩


/-- The precise local source-minus-chain energy-index property, including
stationary components and original full chord matching. It is not a
class-conservation or desired graph index statement. -/
def LocalRelativeChainEnergyIndexAt (D : StripData trineProductForm) (δ : ℝ) : Prop :=
  ∀ (input output : HamiltonianChord D globalTrine globalEquators)
    (u : Strip D input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map)) (m : ℤ),
    (∀ j, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) j) (T.coords j).matrix) →
    TrineSpatialSectionHasIndex u T δ m →
    ∀ (N : ℕ) (inputs outputs : Fin (N + 1) → HamiltonianChord D globalTrine globalEquators)
      (v : ∀ i, Strip D (inputs i) (outputs i))
      (S : ∀ i, StripProductTransport (trineSpatialIndexedMap (v i).map))
      (index : Fin (N + 1) → ℤ),
      (∀ i j, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap (v i).map) j) ((S i).coords j).matrix) →
      (∀ i, TrineSpatialSectionHasIndex (v i) (S i) δ (index i)) →
      output = outputs 0 →
      (∀ i : Fin N, inputs i.castSucc = outputs i.succ) →
      inputs (Fin.last N) = input →
      u.energy - (∑ i, (v i).energy) = Real.pi * ((m - ∑ i, index i : ℤ) : ℝ)

/-- The extra local relative-index cap can be included in the INITIAL
choice of the whole original local packet, below any requested cap β.
This does not assert that a previously retained weight satisfies it and
never replaces a previously selected weight or datum. -/
theorem originalLocalPacket_selector_with_relativeChainEnergyIndex
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) (β : ℝ) (hβ : 0 < β) :
    ∃ κ > (0 : ℝ), ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧ δ < κ ∧
      ∃ (F : TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters),
        OriginalLocalPacket ε hε hπ rate δ F aL ∧
          LocalRelativeChainEnergyIndexAt (F.data aL) δ := by
  obtain ⟨κ,hκ,hIndex⟩ :=
    exists_trineHeight_family_uniform_relativeChain_energy_index ε hε hπ
  obtain ⟨rate,hRate,δ,hδ,hSmall,F,aL,hPacket⟩ :=
    originalLocalPacket_selector ε hε hπ (min β κ) (lt_min hβ hκ)
  exact ⟨κ,hκ,rate,hRate,δ,hδ,hSmall.trans_le (min_le_left _ _),
    hSmall.trans_le (min_le_right _ _),F,aL,hPacket,
    hIndex (F.data aL) (F.height aL) (F.roundEnds aL) δ hδ
      (hSmall.trans_le (min_le_right _ _))⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ axes F aL)

local notation "D" => (F.data aL)
local notation "Chord" => mixedStageChord G (P.data ∅) ∅
local notation "cr" => localBaseChord G φ F aL P
local notation "bs" => localBaseStrip G φ F aL P

/-- Restriction to every original vertex block preserves the energy sum.
There is no limiting, class-conservation, or index premise. -/
theorem baseStrip_energy_eq_sum_local
    {input output : Chord} (u : Strip (P.data ∅) input output) :
    u.energy = ∑ v, (bs v u).energy := by
  let e := JainFirst.Unconditional.PSS.vertexDartEquiv G φ
  let A := fun _ : V ↦ piData D
  have h := strip_energy_eq_sum_blocks e A (P.data ∅)
    (baseHamiltonian G φ axes F aL P) (baseComplexStructure G φ axes F aL P)
    (mem_vertexConstraint_iff G φ) (mem_base_torus G φ) u
  rw [h]
  apply Finset.sum_congr rfl
  intro v _
  change (blockStrip e A (P.data ∅) (baseHamiltonian G φ axes F aL P)
    (baseComplexStructure G φ axes F aL P) (mem_vertexConstraint_iff G φ)
    (mem_base_torus G φ) v u).energy =
      (tupleStrip D (blockStrip e A (P.data ∅) (baseHamiltonian G φ axes F aL P)
        (baseComplexStructure G φ axes F aL P) (mem_vertexConstraint_iff G φ)
        (mem_base_torus G φ) v u)).energy
  exact (tupleStrip_energy D _).symm

/-- Every local identity concerns restrictions of the SAME original source
and matched chain. Summing these actual energies determines the genuine
native source-minus-chain Maslov integer. It is not assumed to be a sum
of local Maslov indices, and no global index-additivity premise is used. -/
theorem nativeBaseMaslov_eq_sum_localIndexDefect
    {input output : Chord} (source : Strip (P.data ∅) input output) {N : ℕ}
    (inputs outputs : Fin (N + 1) → Chord)
    (u : ∀ i, Strip (P.data ∅) (inputs i) (outputs i))
    (hOut : output = outputs 0)
    (hMatch : ∀ i : Fin N, inputs i.castSucc = outputs i.succ)
    (hIn : inputs (Fin.last N) = input)
    (sourceIndex : V → ℤ) (profileIndex : Fin (N + 1) → V → ℤ)
    (hLocalEnergy : ∀ v,
      (bs v source).energy - ∑ i, (bs v (u i)).energy =
        Real.pi * ((sourceIndex v - ∑ i, profileIndex i v : ℤ) : ℝ)) :
    mixedStageClosedDeterminantMaslov G φ
      (stageClosedDifference G source inputs outputs u hOut hMatch hIn) =
      ∑ v, (sourceIndex v - ∑ i, profileIndex i v) := by
  have hEnergy := energy_sub_eq_pi_mul_closedMaslov G φ source inputs outputs u
    hOut hMatch hIn (baseStage_nondegeneratePair G φ P)
  have hSum := congrArg (fun e : V → ℝ ↦ ∑ v, e v) (funext hLocalEnergy)
  simp only [Finset.sum_sub_distrib] at hSum
  rw [← baseStrip_energy_eq_sum_local G φ F aL P source] at hSum
  have hProfiles : (∑ v, ∑ i, (bs v (u i)).energy) = ∑ i, (u i).energy := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦
      (baseStrip_energy_eq_sum_local G φ F aL P (u i)).symm
  rw [hProfiles, hEnergy] at hSum
  have hInt : Real.pi *
      (mixedStageClosedDeterminantMaslov G φ
        (stageClosedDifference G source inputs outputs u hOut hMatch hIn) : ℝ) =
      Real.pi * ((∑ v, (sourceIndex v - ∑ i, profileIndex i v) : ℤ) : ℝ) := by
    simpa only [Finset.mul_sum, Int.cast_sum, Int.cast_sub] using hSum
  exact_mod_cast mul_left_cancel₀ Real.pi_ne_zero hInt

end JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov

/-- info: 'JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov.baseStrip_energy_eq_sum_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov.baseStrip_energy_eq_sum_local

/-- info: 'JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov.nativeBaseMaslov_eq_sum_localIndexDefect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov.nativeBaseMaslov_eq_sum_localIndexDefect


/-- info: 'JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov.LocalRelativeChainEnergyIndexAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov.LocalRelativeChainEnergyIndexAt

/-- info: 'JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov.originalLocalPacket_selector_with_relativeChainEnergyIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov.originalLocalPacket_selector_with_relativeChainEnergyIndex
