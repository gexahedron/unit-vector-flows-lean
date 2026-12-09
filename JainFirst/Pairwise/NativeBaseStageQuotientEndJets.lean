module

public import JainFirst.Unconditional.ContinuationEndJets.FinalFrameTailBridge
public import JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral
public import JainFirst.Unconditional.SelectedEndJets.Interfaces
public import JainFirst.Floer.ContinuationCore
public import JainFirst.Pairwise.StageBraneGeometry
public import JainFirst.Pairwise.NativeVertexAreaSupport
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians

/-! The exact ordinary base strips have all physical ambient end jets
at one positive rate fixed before the original local packet. -/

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

local instance baseQuotientEndJetsExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The given final-frame spectral witnesses yield ambient end jets for
every original base-stage strip, all at the supplied common rate. -/
theorem baseStage_ambientQuotientEndJets_of_rateWitnesses
    {ε : ℝ} {axes : D → Vec3} {F : TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
    (i o : mixedStageChord G (P.data ∅) ∅) {rate : ℝ}
    (hCap : ∀ (g : mixedStageChord G (P.data ∅) ∅) (out : Bool),
      let A := P.data ∅
      let L₀ := chordFinalLowerBrane A B₀
      ∃ (p : L₀.carrier) (q : (B₁).carrier)
        (_ : L₀.embedding p = g.val chordFinish)
        (_ : (B₁).embedding q = g.val chordFinish)
        (W : ZeroHEndRateWitness (Module.finrank ℝ L₀.modelSpace)
          (chordFinalFrameData A hσ) L₀.embedding (B₁).embedding out p q),
        rate ≤ W.rate) :
    AmbientEndJets G (P.data ∅) ∅ i o rate := by
  intro u out k
  let A := P.data ∅
  let g : mixedStageChord G A ∅ := if out then o else i
  obtain ⟨p,q,hp,hq,W,hW⟩ := hCap g out
  have hExact : (ContinuationData.ofStripData A).ExactOnStripData A
      (cobordismFixedBoundary_endRay out 0) := by
    refine ⟨fun _ _ _ _ ↦ rfl,?_⟩
    intro s hs t x
    simp only [ContinuationData.ofStripData,ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp,ContMDiffAlmostComplexStructureFamily.ofContMDiff,
      ContMDiffSection.coeFn_mk,ContMDiffMap.coeFn_mk]
  have hg : (if out then o.val else i.val) = g.val := by cases out <;> rfl
  have : (B₀).model.Boundaryless := inferInstanceAs (nativeVertexModel V).Boundaryless
  have : IsManifold (B₀).model ∞ (B₀).carrier :=
    inferInstanceAs (IsManifold (nativeVertexModel V) ∞ (V → TrineLevel))
  have : (B₁).model.Boundaryless := inferInstanceAs (nativeStageModel (∅ : Finset E)).Boundaryless
  have : IsManifold (B₁).model ∞ (B₁).carrier :=
    inferInstanceAs (IsManifold (nativeStageModel (∅ : Finset E)) ∞ (NativeStageCarrier (∅ : Finset E)))
  obtain ⟨_,hRead,_⟩ := exists_compactContinuation_endJets_of_witness hσ
    (graphBranes_support G φ JainFirst.Floer.V2.Label.vertex) (nativeStageBrane_support ∅)
    (graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex)
    (nativeStageParam_isLagrangianEmbedding ∅)
    out hExact (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u.toContinuation g hg hp hq W
  obtain ⟨C,R,hC,hR,h⟩ := hRead (sphereProductInclusion D) (sphereProductInclusion_contMDiff D) k
  refine ⟨C,R,hC,hR,?_⟩
  intro s t ht hs
  have h' := h s t ht hs
  rw [Strip.toContinuation_map,← hg] at h'
  have hexp : Real.exp (-W.rate * |s|) ≤ Real.exp (-rate * |s|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hW) (abs_nonneg s))
  have hCh : (if out then o.val else i.val) = (if out then o else i).val := by cases out <;> rfl
  rw [hCh] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left hexp hC)

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.baseStage_ambientQuotientEndJets_of_rateWitnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.baseStage_ambientQuotientEndJets_of_rateWitnesses
