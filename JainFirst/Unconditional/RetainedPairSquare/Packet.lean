module

public import JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Input
public import JainFirst.Pairwise.NativeBaseStageLimitingIndexLocal
public import JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov

/-! Construct a complete retained trine input below the prescribed bound. -/

@[expose] public noncomputable section

open CategoryTheory Function Filter Set TauCeti Topology
open scoped Manifold BigOperators

namespace JainFirst.Unconditional.RetainedPairSquare

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct
  JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
  JainFirst.Pairwise.NativeTorusWeights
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

theorem below (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {β : ℝ} (hβ : 0 < β) :
    ∃ K : RetainedInput ε hε hπ, K.weight < β := by
  obtain ⟨κ,hκ,hI⟩ := exists_originalPacket_localIndexSystem_cap ε hε hπ
  obtain ⟨_,_,rate,hr,δ,hδ,hl,_,F,a,hp,he⟩ :=
    originalLocalPacket_selector_with_relativeChainEnergyIndex ε hε hπ (min β κ) (lt_min hβ hκ)
  obtain ⟨S⟩ := hI F a hδ (lt_min_iff.mp hl).2 hp
  obtain ⟨g,ha,ho⟩ := originalLocalPacket_nativeFields ε hε hπ rate δ F a hp
  exact ⟨⟨F,a,rate,hr,δ,hδ,hp,S,he,g,ha,ho⟩,(lt_min_iff.mp hl).1⟩

end JainFirst.Unconditional.RetainedPairSquare
