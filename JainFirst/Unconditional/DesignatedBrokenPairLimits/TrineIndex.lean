module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.ProperIndex
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.TrinePositive
public import JainFirst.Pairwise.TrineHeightChainIndex

/-! The retained local-S class-index identity on the same given
matched chain, with no first-bubble energy cutoff. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer Floer.V4 Floer.SplitProduct JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000

local instance trineIndexFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Two actual local-S levels retained by the given native signed class identity
are index one, on their supplied realized transports at the unchanged
selected weight. The source and levels are not re-extracted. -/
theorem trine_indexTwo_given_matched_levels
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    {δ : ℝ} {gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
    (hRelative : TrineSpatialFiniteChainIndexAdditivity (F.data aL) δ)
    {input output : HamiltonianChord (F.data aL) globalTrine globalEquators}
    (sample : ℕ → Strip (F.data aL) input output)
    (T : ∀ n,StripProductTransport (trineSpatialIndexedMap (sample n).map))
    (hTCert : ∀ n j,SphereStripCertifiedTails (stripSphereCoordinate
      (trineSpatialIndexedMap (sample n).map) j) ((T n).coords j).matrix)
    (hTIdx : ∀ n,TrineSpatialSectionHasIndex (sample n) (T n) δ 2)
    {N : ℕ} (hN : 0 < N)
    (inputs outputs : Fin (N+1) → HamiltonianChord (F.data aL) globalTrine globalEquators)
    (v : ∀ i,Strip (F.data aL) (inputs i) (outputs i))
    (S : ∀ i,StripProductTransport (trineSpatialIndexedMap (v i).map))
    (hSCert : ∀ i j,SphereStripCertifiedTails (stripSphereCoordinate
      (trineSpatialIndexedMap (v i).map) j) ((S i).coords j).matrix)
    (k : Fin (N+1) → ℤ)
    (hSIdx : ∀ i,TrineSpatialSectionHasIndex (v i) (S i) δ (k i))
    (hNonstat : ∀ i,(v i).Nonstationary)
    (hReg : ∀ i,Nonempty (TrineSpatialOffCenterRegularity (v i) δ))
    (hOut : output = outputs 0) (hMatch : ∀ i : Fin N,inputs i.castSucc = outputs i.succ)
    (hIn : inputs (Fin.last N) = input)
    (hClass : ∀ᶠ n in atTop,(sample n).polygonClass = ∑ i,(v i).polygonClass) :
    N = 1 ∧ ∀ i,TrineSpatialSectionHasIndex (v i) (S i) δ 1 := by
  obtain ⟨n,hn⟩ := hClass.exists
  have hSum : (∑ i,k i) = 2 := (hRelative input output (sample n) (T n) 2
    (hTCert n) (hTIdx n) N inputs outputs v S k hSCert hSIdx hOut hMatch hIn hn).symm
  have hPos (i : Fin (N+1)) : 0 < k i := by
    obtain ⟨r⟩ := hReg i
    exact trine_actualIndex_positive_of_retained_pair hε hπ F aL hAcc (v i)
      (hNonstat i) (S i) r (hSIdx i)
  obtain ⟨hTwo,hOne⟩ := two_levels_of_positive_index_budget hN k hPos hSum
  exact ⟨hTwo,fun i ↦ hOne i ▸ hSIdx i⟩

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.trine_indexTwo_given_matched_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.trine_indexTwo_given_matched_levels
