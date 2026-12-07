module

public import JainFirst.Pairwise.NativeCoherentBrokenCollarAssembly
public import JainFirst.Pairwise.NativeBaseStageRelativeInitialOrdinarySelection
public import JainFirst.Unconditional.OrdinaryStage.Selection
public import JainFirst.Unconditional.StageRegularity.Main.AllStrips

/-!
# One initial packet for both actual coherent collar constructions

This draft uses the existing arbitrary-packet hook of the original ordinary
weight selector. Before choosing the datum, take the relative-chain index
cap, the local-S native-index cap, the base-model cap and the ambient base
end rate. The hook invokes the original physical sliced-inverse/coherent
selector once below their common minimum. Its complete original packet,
physical slices, coherent correction family and actual collar are retained.

The ordinary selector preserves this hook verbatim. Consequently its
all-member weights and native base admissibility concern that same F/a/δ.
The named normalized base choices can be registered at that datum. Later
ordinary member regularization and coherent correction selection keep the
local datum, local coherent family and weight fixed.

This supplies initial-selection provenance. It does not assert that an
arbitrary previously selected datum or weight satisfies an additional cap.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCoherentBrokenCollarInitialSelection

open Floer Floer.V4 GraphCoefficients OrdinaryStageBase NativeInterface.V2
open JainFirst.Analysis JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedEndJets
open JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageCoherentCorrections
open JainFirst.Unconditional.TrineCoherentCorrections
open TrineAmbient TrineAmbient.PhysicalPhaseSlices
open NativeBaseStage NativeBaseStageRetained NativeBaseStageRelativeEnergyMaslov
open NativeBaseStageRelativeRetainedPacket
open NativeOrdinaryTwistedSpliceSource NativeOrdinaryPhysicalPhaseSlices
open NativeCoherentBrokenCollarAssembly

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance initialCollarExponentFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- All the original physical selector outputs, together with the actual
collar of that exact coherent family. This data is retained inside the
arbitrary-packet hook; it is constructed there, not supplied as a premise. -/
structure OriginalTrineCollarSelection
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) (rate δ : ℝ)
    (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters) (hδ : 0 < δ) where
  packet : OriginalLocalPacket ε hε hπ rate δ F a
  pairGap : HamiltonianChord (F.data a) globalTrine globalEquators → ℝ
  pairAcceptance : PairRegularityAcceptance (F.data a) ambientForm_nondegenerate
    (trineArcBrane false) (trineArcBrane true) 4 δ (Floer.V4.chordFlow (F.data a) 0) pairGap
  offCenter : ∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
    (u : Strip (F.data a) input output),
    u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ)
  native_cap : δ < Classical.choose
    (exists_trineHeight_family_uniform_gluingNativeIndex ε hε hπ)
  middleCap : ℝ
  middle_small : δ < middleCap
  middle_cap : OriginalTrineMiddleCap ε middleCap
  source : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate
  slices : ∀ b : TrineHeightBrokenConfigurations (F.data a),
    TrinePhysicalTwoPhaseSlices (source.branches b).inverse (source.source_data b) hδ.le
  source_neck : ∀ b, source.parameter_neck ≤ (slices b).neck
  physical_inverse : HasUniformOriginalTrinePhysicalSliceInverse source hδ.le slices
  coherent : TrineCoherentCorrectionFamily source hδ.le slices
  collar : NativeTrineCoherentCollar.CollarFamily coherent hδ

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- One actual initial local choice supports both collar constructions.
Every cap is chosen before the original physical selector is called, and
the entire trine selection is preserved by the ordinary weight hook.
The relative-index evidence concerns the same initially named base product
choices for every ordinary member; no later datum or weight selection is
used to attach it. -/
theorem selectedWeightOrder_with_originalCoherentTrineCollars
    (axes : Dart E → Vec3) (ha : GenericHeightAxes G φ axes) :
    ∃ cap : ℝ, HeightWeightCap G φ axes cap ∧
      ∀ {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi),
        ∃ relativeCap > (0 : ℝ), ∃ baseCap : ℝ, BaseModelWeightCap G φ ε baseCap ∧
        ∃ baseRate > (0 : ℝ), ∃ rate > (0 : ℝ), ∃ (δ : ℝ) (hδ : 0 < δ),
          δ < cap ∧ δ < baseCap ∧ δ < baseRate ∧ δ < relativeCap ∧
          ∃ (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters),
          ∃ T : OriginalTrineCollarSelection ε hε hπ rate δ F a hδ,
            LocalRelativeChainEnergyIndexAt (F.data a) δ ∧
            (∀ P : OrdinaryStageFamily G φ axes F a, StageWeight G φ P δ) ∧
            (∀ P : OrdinaryStageFamily G φ axes F a,
              NondegeneratePair
                (I₀ := ModelWithCorners.pi fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
                (I₁ := nativeStageModel (∅ : Finset E)) (P.data ∅)
                (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
                (Floer.V4.vertexBraneParam G φ) (nativeStageParam ∅)
                (Floer.V4.chordFlow (P.data ∅) 0)) ∧
            BaseStageNativeAdmissible G φ axes F a δ ∧
            (∀ (P : OrdinaryStageFamily G φ axes F a)
              (i o : mixedStageChord G (P.data ∅) ∅), AmbientEndJets G (P.data ∅) ∅ i o baseRate) ∧
            ∀ P : OrdinaryStageFamily G φ axes F a,
              RetainedBaseRelativeEvidence G φ F a P
                (fun i o u ↦ retainedBaseProductChoice G φ F a P
                  T.pairAcceptance T.offCenter i o u) := by
  obtain ⟨cap, hCap, hNativeSelector⟩ := selectedWeightOrder_with_nativeBase G φ axes ha
  refine ⟨cap, hCap, ?_⟩
  intro ε hε hπ
  obtain ⟨relativeCap, hRelativeCap, hRelativeIndex⟩ :=
    exists_trineHeight_family_uniform_relativeChain_energy_index ε hε hπ
  let nativeCap := Classical.choose
    (exists_trineHeight_family_uniform_gluingNativeIndex ε hε hπ)
  have hNativeCap : 0 < nativeCap :=
    (Classical.choose_spec (exists_trineHeight_family_uniform_gluingNativeIndex ε hε hπ)).1
  obtain ⟨baseCap, hBaseCap⟩ := exists_baseModelWeightCap G φ hε hπ
  obtain ⟨baseRate, hBaseRate, hBaseJets⟩ :=
    exists_baseStage_ambientQuotientEndJetsCap G φ hε hπ
  let R (rate δ : ℝ) (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters) : Prop :=
    ∃ hδ : 0 < δ, Nonempty (OriginalTrineCollarSelection ε hε hπ rate δ F a hδ) ∧
      δ < baseCap ∧ δ < baseRate ∧ δ < relativeCap ∧
      LocalRelativeChainEnergyIndexAt (F.data a) δ
  have hOneSelection : ∀ β : ℝ, 0 < β → ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
      ∃ (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters), R rate δ F a := by
    intro β hβ
    obtain ⟨rate, hRate, δ, hδ, hSmall, κG, hδG, hMiddle,
        F, a, A, Φ, hPacket, hNeck, hInv, ⟨C⟩⟩ :=
      exists_trineCoherentCorrectionFamily_on_selectedOriginalLocalPacket ε hε hπ
        (β := min β (min relativeCap (min nativeCap (min baseCap baseRate))))
        (lt_min hβ (lt_min hRelativeCap (lt_min hNativeCap (lt_min hBaseCap.1 hBaseRate))))
    have hCaps : δ < min relativeCap (min nativeCap (min baseCap baseRate)) :=
      hSmall.trans_le (min_le_right _ _)
    have hδRelative : δ < relativeCap := hCaps.trans_le (min_le_left _ _)
    have hNativeBase : δ < min nativeCap (min baseCap baseRate) :=
      hCaps.trans_le (min_le_right _ _)
    have hδNative : δ < nativeCap := hNativeBase.trans_le (min_le_left _ _)
    have hBaseRateCaps : δ < min baseCap baseRate :=
      hNativeBase.trans_le (min_le_right _ _)
    have hRelative : LocalRelativeChainEnergyIndexAt (F.data a) δ :=
      hRelativeIndex (F.data a) (F.height a) (F.roundEnds a) δ hδ hδRelative
    obtain ⟨gap, hAcc, hOff⟩ :=
      originalLocalPacket_nativeFields ε hε hπ rate δ F a hPacket
    obtain ⟨K⟩ := NativeTrineCoherentCollar.exists_collarFamily_of_originalLocalPacket
      hε hπ hPacket hδNative C hδ hRate
    let T : OriginalTrineCollarSelection ε hε hπ rate δ F a hδ :=
      ⟨hPacket, gap, hAcc, hOff, hδNative, κG, hδG, hMiddle, A, Φ, hNeck, hInv, C, K⟩
    exact ⟨rate, hRate, δ, hδ, hSmall.trans_le (min_le_left _ _), F, a,
      hδ, ⟨T⟩, hBaseRateCaps.trans_le (min_le_left _ _),
      hBaseRateCaps.trans_le (min_le_right _ _), hδRelative, hRelative⟩
  have hFields : ∀ (rate δ : ℝ) (F : TrineKleinHilbertHeightFamily ε)
      (a : HilbertParameters), R rate δ F a →
        ∃ gap : HamiltonianChord (F.data a) globalTrine globalEquators → ℝ,
          PairRegularityAcceptance (F.data a) ambientForm_nondegenerate
            (trineArcBrane false) (trineArcBrane true) 4 δ
            (Floer.V4.chordFlow (F.data a) 0) gap ∧
          ∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
            (u : Strip (F.data a) input output),
            u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ) := by
    intro rate δ F a hR
    obtain ⟨hδ, ⟨T⟩, _⟩ := hR
    exact ⟨T.pairGap, T.pairAcceptance, T.offCenter⟩
  obtain ⟨rate, hRate, δ, hδ, hδCap, F, a, hR, hWeight, hND, hAdmissible, _⟩ :=
    hNativeSelector hε hπ R hOneSelection hFields
  obtain ⟨hδR, ⟨T⟩, hδBase, hδBaseRate, hδRelative, hRelative⟩ := hR
  refine ⟨relativeCap, hRelativeCap, baseCap, hBaseCap, baseRate, hBaseRate,
    rate, hRate, δ, hδ, hδCap, hδBase, hδBaseRate, hδRelative,
    F, a, T, hRelative, hWeight, hND, hAdmissible, (fun P i o ↦ hBaseJets P i o),
    ?_⟩
  intro P
  exact registerInitialBaseProductChoiceRelativeEvidence G φ F a P
    T.pairAcceptance T.offCenter T.packet hRelative

variable {G φ}

/-- At any regular ordinary member of the initial class, choose its
coherent correction family once and use the exact already retained trine
family. The resulting punctured collars have one common positive neck.
The normalized base choices use the exact retained initial acceptance
fields, just as their original relative-index registration does. -/
theorem OriginalTrineCollarSelection.exists_common_on_regularStageFamily
    {ε : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi} {rate δ : ℝ}
    {F : TrineKleinHilbertHeightFamily ε} {a : HilbertParameters} {hδ : 0 < δ}
    (T : OriginalTrineCollarSelection ε hε hπ rate δ F a hδ)
    {axes : Dart E → Vec3} {P : OrdinaryStageFamily G φ axes F a}
    {hw : StageWeight G φ P δ} {baseCap : ℝ}
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data a) δ)
    (hBaseCap : BaseModelWeightCap G φ ε baseCap) (hδBase : δ < baseCap)
    (hRegular : AllStripsRegular G φ P hw) :
    ∃ (S : AllStageTwistedSourceThreshold G φ hw)
      (A : AllStagePhysicalPhaseSlices G φ hw S)
      (C : StageCoherentCorrectionFamily S A),
      Nonempty (CommonCollarFamily C.toGeneral T.coherent hδ) := by
  let Qbase := fun (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o) ↦
    retainedBaseProductChoice G φ F a P T.pairAcceptance T.offCenter i o u
  obtain ⟨S, A, C, ⟨K⟩⟩ :=
    NativeOrdinaryCoherentCollar.exists_coherentCollars_on_originalStageFamily
      T.packet hRelative hBaseCap hδBase Qbase hRegular
  exact ⟨S, A, C, ⟨commonOf K T.collar⟩⟩

/-- The known ordinary member-regularity producer acts after the one local
choice and preserves its class. Thus the common collars can be attached
without any supplied regularity premise or any second local selector. -/
theorem OriginalTrineCollarSelection.exists_common_on_regularMember
    {ε : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi} {rate δ : ℝ}
    {F : TrineKleinHilbertHeightFamily ε} {a : HilbertParameters} {hδ : 0 < δ}
    (T : OriginalTrineCollarSelection ε hε hπ rate δ F a hδ)
    {axes : Dart E → Vec3} (ha : GenericHeightAxes G φ axes) {baseCap : ℝ}
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data a) δ)
    (hBaseCap : BaseModelWeightCap G φ ε baseCap) (hδBase : δ < baseCap)
    (hWeight : ∀ P : OrdinaryStageFamily G φ axes F a, StageWeight G φ P δ)
    (P₀ : OrdinaryStageFamily G φ axes F a) :
    ∃ P : OrdinaryStageFamily G φ axes F a,
      (∀ s : Finset E, ¬ HeightStage G s → P.data s = P₀.data s) ∧
      ∃ hw : StageWeight G φ P δ, AllStripsRegular G φ P hw ∧
      ∃ (S : AllStageTwistedSourceThreshold G φ hw)
        (A : AllStagePhysicalPhaseSlices G φ hw S)
        (C : StageCoherentCorrectionFamily S A),
        Nonempty (CommonCollarFamily C.toGeneral T.coherent hδ) := by
  obtain ⟨P, hP, hRegular⟩ := mixedRegularityAll G φ axes ha F a δ hWeight P₀
  obtain ⟨S, A, C, hCommon⟩ :=
    T.exists_common_on_regularStageFamily hRelative hBaseCap hδBase (hRegular (hWeight P))
  exact ⟨P, hP, hWeight P, hRegular (hWeight P), S, A, C, hCommon⟩

variable (G φ) in
/-- End-to-end initial existence of the actual local-S and ordinary
coherent families and their common punctured collars. The original graph
assumption `Nonempty E` supplies an ordinary member after the single local
choice. Regularizing that member keeps the original F/a/δ and the complete
retained trine selection fixed. All initial caps, the named base-product
registration and the all-member native certificates remain in the output. -/
theorem exists_selectedCommonCollars
    (hE : Nonempty E) (axes : Dart E → Vec3) (ha : GenericHeightAxes G φ axes) :
    ∃ cap : ℝ, HeightWeightCap G φ axes cap ∧
      ∀ {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi),
        ∃ relativeCap > (0 : ℝ), ∃ baseCap : ℝ, BaseModelWeightCap G φ ε baseCap ∧
        ∃ baseRate > (0 : ℝ), ∃ rate > (0 : ℝ), ∃ (δ : ℝ) (hδ : 0 < δ),
          δ < cap ∧ δ < baseCap ∧ δ < baseRate ∧ δ < relativeCap ∧
          ∃ (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters),
          ∃ T : OriginalTrineCollarSelection ε hε hπ rate δ F a hδ,
            LocalRelativeChainEnergyIndexAt (F.data a) δ ∧
            (∀ P : OrdinaryStageFamily G φ axes F a, StageWeight G φ P δ) ∧
            (∀ P : OrdinaryStageFamily G φ axes F a,
              NondegeneratePair
                (I₀ := ModelWithCorners.pi fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
                (I₁ := nativeStageModel (∅ : Finset E)) (P.data ∅)
                (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
                (Floer.V4.vertexBraneParam G φ) (nativeStageParam ∅)
                (Floer.V4.chordFlow (P.data ∅) 0)) ∧
            BaseStageNativeAdmissible G φ axes F a δ ∧
            (∀ (P : OrdinaryStageFamily G φ axes F a)
              (i o : mixedStageChord G (P.data ∅) ∅), AmbientEndJets G (P.data ∅) ∅ i o baseRate) ∧
            (∀ P : OrdinaryStageFamily G φ axes F a,
              RetainedBaseRelativeEvidence G φ F a P
                (fun i o u ↦ retainedBaseProductChoice G φ F a P
                  T.pairAcceptance T.offCenter i o u)) ∧
            ∃ (P : OrdinaryStageFamily G φ axes F a) (hw : StageWeight G φ P δ),
              AllStripsRegular G φ P hw ∧
              ∃ (S : AllStageTwistedSourceThreshold G φ hw)
                (A : AllStagePhysicalPhaseSlices G φ hw S)
                (C : StageCoherentCorrectionFamily S A),
                Nonempty (CommonCollarFamily C.toGeneral T.coherent hδ) := by
  obtain ⟨cap, hCap, hSelect⟩ :=
    selectedWeightOrder_with_originalCoherentTrineCollars G φ axes ha
  refine ⟨cap, hCap, ?_⟩
  intro ε hε hπ
  obtain ⟨relativeCap, hRelativeCap, baseCap, hBaseCap, baseRate, hBaseRate,
      rate, hRate, δ, hδ, hδCap, hδBase, hδBaseRate, hδRelative,
      F, a, T, hRelative, hWeight, hND, hAdmissible, hJets, hRegistered⟩ := hSelect hε hπ
  obtain ⟨P₀⟩ := ordinaryStageFamilyNonempty G φ hE axes ha F a hε hπ
  obtain ⟨P, _hFixed, hw, hRegular, S, A, C, hCommon⟩ :=
    T.exists_common_on_regularMember ha hRelative hBaseCap hδBase hWeight P₀
  exact ⟨relativeCap, hRelativeCap, baseCap, hBaseCap, baseRate, hBaseRate,
    rate, hRate, δ, hδ, hδCap, hδBase, hδBaseRate, hδRelative,
    F, a, T, hRelative, hWeight, hND, hAdmissible, hJets, hRegistered,
    P, hw, hRegular, S, A, C, hCommon⟩

end JainFirst.Pairwise.NativeCoherentBrokenCollarInitialSelection
