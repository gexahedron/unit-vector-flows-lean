module

public import JainFirst.Pairwise.NativeBaseStageQuotientEndJets
public import JainFirst.Unconditional.ContinuationWeight.OrdinaryAllStages

/-! The original base strip ambient decay rate can be chosen before the local packet. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Pairwise.GraphCoefficients JainFirst.Pairwise.TrineAmbient
open JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedEndJets
open JainFirst.Unconditional.ContinuationWeight JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "B₁" => nativeStageBrane (∅ : Finset E)

local instance baseQuotientEndCapExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- At the fixed local height, choose one physical ambient decay rate
for every original base-stage strip of every later retained member.
This can be used as a cap before selecting the retained positive weight. -/
theorem exists_baseStage_ambientQuotientEndJetsCap
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ rate > (0 : ℝ),
      ∀ {axes : D → Vec3} {F : TrineKleinHilbertHeightFamily ε}
        {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
        (i o : mixedStageChord G (P.data ∅) ∅),
        AmbientEndJets G (P.data ∅) ∅ i o rate := by
  obtain ⟨ρ,hρ,hCap⟩ := exists_ordinary_base_finalFrame_rateCap G φ hε hπ
  refine ⟨ρ,hρ,?_⟩
  intro axes F aL P i o
  apply baseStage_ambientQuotientEndJets_of_rateWitnesses G φ P i o
  intro g out
  obtain ⟨p,q,hp,hq,W,hW⟩ := hCap P g out
  exact ⟨p,q,hp,hq,W,hW.le⟩

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.exists_baseStage_ambientQuotientEndJetsCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.exists_baseStage_ambientQuotientEndJetsCap
