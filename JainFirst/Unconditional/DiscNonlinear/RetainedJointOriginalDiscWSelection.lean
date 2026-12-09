module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWExistenceWithDomains
public import JainFirst.Pairwise.NativeBaseStageRelativeInitialOrdinarySelection

/-! The completed disc-face W is attached to the same single original
packet, weight/E_k, native regular endpoints, and registered base products
used elsewhere in the paper. No replacement of either selected data or
ordered graph family member is involved. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient NativeInterface.V2 NativeDiscFacePreglue
open JainFirst.Analysis OrdinaryStage SelectedWeight
open _root_.JainFirst.Unconditional.SelectedEndJets
open _root_.JainFirst.Pairwise.GraphCoefficients _root_.JainFirst.Pairwise.OrdinaryStageBase
open _root_.JainFirst.Pairwise.NativeBaseStage _root_.JainFirst.Pairwise.NativeBaseStageRetained
open _root_.JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov
open _root_.JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket
open _root_.JainFirst.Pairwise.NativeBaseStageRelativeInitialOrdinarySelection

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 65000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

/-- The one exact registered selected datum supports the same literal W
on every original ordinary member over that selection. Every conclusion
of the native selector is retained, including both absolute caps, ambient
end jets, and the *same* base physical discrete product charts. -/
theorem selectedWeightOrder_retainedJointOriginalDiscW_with_physical_domains
    (ha : GenericHeightAxes G φ axes) :
    ∃ cap : ℝ, HeightWeightCap G φ axes cap ∧
      ∀ {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi),
        ∃ relativeCap > (0 : ℝ), ∃ baseRate > (0 : ℝ), ∃ rate > (0 : ℝ),
          ∃ δ > (0 : ℝ), δ < cap ∧ δ < baseRate ∧ δ < relativeCap ∧
          ∃ (F : TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters),
            OriginalLocalPacket εL hε hπ rate δ F aL ∧
            (∃ baseCap, BaseModelWeightCap G φ εL baseCap ∧ δ < baseCap) ∧
            LocalRelativeChainEnergyIndexAt (F.data aL) δ ∧
            (∀ P : OrdinaryStageFamily G φ axes F aL, StageWeight G φ P δ) ∧
            (∀ P : OrdinaryStageFamily G φ axes F aL,
              NondegeneratePair
                (I₀ := ModelWithCorners.pi fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
                (I₁ := nativeStageModel (∅ : Finset E)) (P.data ∅)
                (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
                (Floer.V4.vertexBraneParam G φ) (nativeStageParam ∅) (Floer.V4.chordFlow (P.data ∅) 0)) ∧
            BaseStageNativeAdmissible G φ axes F aL δ ∧
            (∀ (P : OrdinaryStageFamily G φ axes F aL)
              (i o : mixedStageChord G (P.data ∅) ∅), AmbientEndJets G (P.data ∅) ∅ i o baseRate) ∧
            ∃ (gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ)
              (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
                (trineArcBrane false) (trineArcBrane true) 4 δ (Floer.V4.chordFlow (F.data aL) 0) gap)
              (hOff : ∀ (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
                (u : Strip (F.data aL) input output),
                u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ)),
              (∀ P : OrdinaryStageFamily G φ axes F aL,
                RetainedBaseRelativeEvidence G φ F aL P
                  (fun i o u ↦ retainedBaseProductChoice G φ F aL P hAcc hOff i o u)) ∧
              (∀ P : OrdinaryStageFamily G φ axes F aL,
                ∃ W : RetainedJointOriginalDiscW P δ, W.PhysicalDomains) := by
  obtain ⟨cap, hCap, hSel⟩ :=
    selectedWeightOrder_with_originalPacket_and_registeredBaseRelativeIndices G φ axes ha
  refine ⟨cap, hCap, fun {_} hε hπ ↦ ?_⟩
  obtain ⟨relativeCap, hRelCap, baseRate, hBaseRate, rate, hRate, δ, hδ, hδCap, hδBase,
    hδRel, F, aL, hPacket, hCapBase, hChain, hW, hND, hAdm, hJets, gap, hAcc, hOff, hQ⟩ :=
    hSel hε hπ
  exact ⟨relativeCap, hRelCap, baseRate, hBaseRate, rate, hRate, δ, hδ, hδCap, hδBase,
    hδRel, F, aL, hPacket, hCapBase, hChain, hW, hND, hAdm, hJets, gap, hAcc, hOff, hQ,
    fun P ↦ exists_retainedJointOriginalDiscW_with_physical_domains hPacket (hW P)⟩

/-- info: 'JainFirst.Unconditional.DiscNonlinear.selectedWeightOrder_retainedJointOriginalDiscW_with_physical_domains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selectedWeightOrder_retainedJointOriginalDiscW_with_physical_domains

end JainFirst.Unconditional.DiscNonlinear
