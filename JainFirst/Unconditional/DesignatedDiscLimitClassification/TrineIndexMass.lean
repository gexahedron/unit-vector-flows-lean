module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.TrinePositive
public import JainFirst.Pairwise.NativeBaseStageRelativeStationaryIndex
public import JainFirst.Pairwise.TrineHeightDiagonalIndexEnergy

/-! Local-S saturation is proved at the one originally selected
relative-chain energy index weight. No second stationary weight cap is
needed: compare a stationary strip with two genuine copies of itself. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer Floer.V4 Floer.SplitProduct JainFirst.Analysis
open JainFirst.NativeInterface.V2 JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.NativeBaseStage
open JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Exact local index-two bubble-mass saturation, on any original
finite chain with full matched chord paths. It uses the literal
selected physical forms and the actual same-index readouts. -/
theorem trine_index_two_real_bubble_mass
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    {δ : ℝ} {gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
    (hRegular : ∀ (i o : HamiltonianChord (F.data aL) globalTrine globalEquators)
      (v : Strip (F.data aL) i o),v.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity v δ))
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    {input output : HamiltonianChord (F.data aL) globalTrine globalEquators}
    (source : Strip (F.data aL) input output)
    (T : StripProductTransport (trineSpatialIndexedMap source.map))
    (hCert : ∀ j,SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap source.map) j) (T.coords j).matrix)
    (hIdx : TrineSpatialSectionHasIndex source T δ 2)
    {N : ℕ} (ins outs : Fin (N+1) → HamiltonianChord (F.data aL) globalTrine globalEquators)
    (v : ∀ j,Strip (F.data aL) (ins j) (outs j))
    (S : ∀ j,StripProductTransport (trineSpatialIndexedMap (v j).map))
    (k : Fin (N+1) → ℤ)
    (hS : ∀ i j,SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap (v i).map) j) ((S i).coords j).matrix)
    (hK : ∀ i,TrineSpatialSectionHasIndex (v i) (S i) δ (k i))
    (hOut : output = outs 0) (hMatch : ∀ i : Fin N,ins i.castSucc = outs i.succ)
    (hIn : ins (Fin.last N) = input)
    (mass : ℝ) (hMass : source.energy = (∑ i,(v i).energy) + mass) (hCost : 2*Real.pi ≤ mass) :
    mass = 2*Real.pi ∧ ∀ i,k i = 0 ∧ ¬ (v i).Nonstationary ∧ (v i).energy = 0 := by
  have hPos (i : Fin (N+1)) (hi : (v i).Nonstationary) : 0 < k i :=
    JainFirst.Unconditional.DesignatedBrokenPairLimits.trine_actualIndex_positive_of_retained_pair
      hε hπ F aL hAcc (v i) hi (S i) ((hRegular (ins i) (outs i) (v i) hi).some) (hK i)
  have hNonneg (i : Fin (N+1)) : 0 ≤ k i := by
    by_cases hi : (v i).Nonstationary
    · exact (hPos i hi).le
    · exact (hRelative.stationary_nativeIndex_eq_zero (v i) hi (S i) (hS i) (hK i)).ge
  have hEq := hRelative input output source T 2 hCert hIdx N ins outs v S k hS hK hOut hMatch hIn
  rw [hMass,add_sub_cancel_left] at hEq
  have hSum₀ : 0 ≤ ∑ i,k i := Finset.sum_nonneg fun i _ ↦ hNonneg i
  have hSum : (∑ i,k i) = 0 := by
    rw [Int.cast_sub,Int.cast_ofNat] at hEq
    have hBound : Real.pi * (2:ℝ) ≤ Real.pi * (2 - ((∑ i,k i : ℤ) : ℝ)) :=
      (by simpa only [mul_comm] using hCost : Real.pi * (2:ℝ) ≤ mass).trans_eq hEq
    have hh := le_of_mul_le_mul_left hBound Real.pi_pos
    have hReal : ((∑ i,k i : ℤ) : ℝ) ≤ 0 := by linarith
    have hInt : (∑ i,k i) ≤ 0 := by exact_mod_cast hReal
    exact le_antisymm hInt hSum₀
  have hZero i : k i = 0 := by
    have hle : k i ≤ ∑ j,k j := Finset.single_le_sum (fun j _ ↦ hNonneg j) (Finset.mem_univ i)
    rw [hSum] at hle
    exact le_antisymm hle (hNonneg i)
  refine ⟨?_,fun i ↦ ⟨hZero i,?_⟩⟩
  · rw [hSum] at hEq
    simpa only [sub_zero,Int.cast_ofNat,mul_comm] using hEq
  · have hn : ¬ (v i).Nonstationary := fun hi ↦ (hPos i hi).ne' (hZero i)
    exact ⟨hn,trineStrip_energy_eq_zero_of_not_nonstationary (v i) hn⟩

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.trine_index_two_real_bubble_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.trine_index_two_real_bubble_mass
