module

public import JainFirst.Unconditional.RetainedPairSquare.Native
public import JainFirst.Unconditional.RetainedPairSquare.Packet
public import JainFirst.Validation.OriginalTrinePairSquareEnds

/-! Use one and the same original packet for the geometric ends and the numerical diagonal. -/

@[expose] public noncomputable section

open CategoryTheory Function Filter Set TauCeti Topology
open scoped Manifold BigOperators

namespace JainFirst.Unconditional.RetainedPairSquare

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct
  JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
  JainFirst.Pairwise.NativeTorusWeights JainFirst.Pairwise.NativeTorusWeights.PairSquare
  JainFirst.NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1200
set_option linter.unusedSectionVars false

open NativeTrineIndexTwoBreaking NativeBaseStage NativeBaseStageLimiting
  NativeBaseStageRelativeEnergyMaslov

open scoped ENNReal
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem select_six_terms (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (β : ℝ) (hβ : 0 < β) :
    ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
      ∃ (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters),
        OriginalLocalPacket ε hε hπ rate δ F a ∧ Six F a := by
  obtain ⟨κ,hκ,hend⟩ := NativeInteriorCharts.exists_retained_pairSquare_ends ε hε hπ
  obtain ⟨K,hK⟩ := below ε hε hπ (lt_min hβ hκ)
  obtain ⟨_,_,_,_,_,_,hc⟩ := hend K (lt_min_iff.mp hK).2
  refine ⟨K.rate,K.rate_pos,K.weight,K.weight_pos,(lt_min_iff.mp hK).1,
    K.family,K.parameter,K.packet,six_terms K.family K.parameter hε hπ ?_⟩
  intro i
  obtain ⟨ends,_⟩ := hc i
  exact ⟨_,⟨ends⟩⟩

end JainFirst.Unconditional.RetainedPairSquare
