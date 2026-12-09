module

public import JainFirst.Pairwise.NativeBaseStagePacketLocalIsolation
public import JainFirst.Pairwise.TrineHeightRegularIndexPositive
import all JainFirst.Pairwise.TrineSpatialSectionHeightFredholm

/-! Local-S positivity at the original pair's admitted native weight,
without a new small-weight selection for positivity. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer Floer.V4 Floer.SplitProduct JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000

local instance trinePositiveFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A nonstationary local-S level has positive Fredholm index on the
given realized weighted chart. The true decay rate is furnished by
the retained pair acceptance; the normalized native translation
exhibits a nonzero vector in the kernel of this exact derivative. -/
theorem trine_actualIndex_positive_of_retained_pair
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    {δ : ℝ} {gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
    {i o : HamiltonianChord (F.data aL) globalTrine globalEquators}
    (u : Strip (F.data aL) i o) (hu : u.Nonstationary)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (r : TrineSpatialOffCenterRegularity u δ) {k : ℤ}
    (hIndex : TrineSpatialSectionHasIndex u T δ k) : 0 < k := by
  let D := F.data aL
  let ends := trineHeightEndLabels ε hε hπ (F.height aL) i o
  let a (out : Bool) := globalArcEndPoint (ends out).1 (ends out).2
  have ha := trineHeightEndLabels_apply ε hε hπ (F.height aL) i o
  obtain ⟨_,hδ,_,_,_,_,_,_,hDecay,_,_⟩ := hAcc
  obtain ⟨γ,hδγ,_,hDecay'⟩ := (hDecay i o).exists_rate
  have hSurj := r.regularity_of_nativeIndex T hδ.le hIndex
  obtain ⟨background,S,U,hU,hG,hF,hJet,hBg,hTube,_,_,_,_,hFred,hIdx⟩ := hIndex
  let principal := trineSpatialResidualPrincipal u.map D
  let zeroth := trineSpatialResidualZeroth u.map D
  let derivative := S.spatialLinearization background U hU principal zeroth hG hF
  have hOnto : Surjective derivative := hSurj background S U hU hG hF hJet hBg
  obtain ⟨orbit,hRaw,_,hKernel⟩ := exists_trineSpatialNativeTranslationOrbit_of_decay
    u T hu hδγ (hδ.trans hδγ) (hDecay' u) a ha S hTube background U hU hBg hJet hG hF
  obtain ⟨_phase,_,_,_,_,_,_,_,_,_,_,hnorm⟩ :=
    exists_trineSpatialNativePhaseSlice u T S hTube hu
  have hNZ : orbit ≠ 0 := by
    intro hZ
    have hh := hnorm orbit hRaw
    rw [hZ,map_zero] at hh
    exact zero_ne_one hh
  exact hIdx ▸ regular_index_pos derivative hFred hOnto orbit hNZ hKernel

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.trine_actualIndex_positive_of_retained_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.trine_actualIndex_positive_of_retained_pair
