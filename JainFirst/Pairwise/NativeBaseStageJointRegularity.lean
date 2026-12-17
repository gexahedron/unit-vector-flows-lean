module

public import JainFirst.Pairwise.NativeBaseStageRegularProduct
public import JainFirst.Pairwise.OrdinaryStageBaseJointWeight

/-! One initial local selection supports all three original native base-stage
requirements. The complete original selector conclusion is retained at the
same datum and weight, together with every-member proper-stage weights. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStage

open Floer GraphCoefficients OrdinaryStageBase NativeInterface.V2 TrineAmbient
open JainFirst.Analysis JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance baseStageMainExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Choose the packet only once, preserving its complete selector property.
The before-datum native cap belongs to that initial choice. All three native
base conclusions and every-member proper-stage weights use the same F/aL/δ. -/
theorem selectedWeightOrder_with_nativeBase
    (axes : Dart E → Vec3) (ha : GenericHeightAxes G φ axes) :
    ∃ cap : ℝ, HeightWeightCap G φ axes cap ∧
      ∀ {εL : ℝ} (_hε : 0 < εL) (_hπ : εL < Real.pi)
        (R : ℝ → ℝ → TrineKleinHilbertHeightFamily εL → HilbertParameters → Prop),
        (∀ β : ℝ, 0 < β → ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
          ∃ (F : TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters), R rate δ F aL) →
        (∀ (rate δ : ℝ) (F : TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters),
          R rate δ F aL →
            ∃ gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ,
              PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
                (trineArcBrane false) (trineArcBrane true) 4 δ (Floer.V4.chordFlow (F.data aL) 0) gap ∧
              ∀ (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
                (u : Strip (F.data aL) input output),
                u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ)) →
        ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < cap ∧
          ∃ (F : TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters),
            R rate δ F aL ∧
            (∀ P : OrdinaryStageFamily G φ axes F aL, StageWeight G φ P δ) ∧
            (∀ P : OrdinaryStageFamily G φ axes F aL,
              NondegeneratePair
                (I₀ := ModelWithCorners.pi fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
                (I₁ := nativeStageModel (∅ : Finset E)) (P.data ∅)
                (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
                (Floer.V4.vertexBraneParam G φ) (nativeStageParam ∅) (Floer.V4.chordFlow (P.data ∅) 0)) ∧
            BaseStageNativeAdmissible G φ axes F aL δ ∧
            ∀ (P : OrdinaryStageFamily G φ axes F aL)
              (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
              ∃ C : StripSectionChart (P.data ∅) i o 4 δ,
                C.SectionRealized (P.data ∅) i o (graphBranes G φ Floer.V2.Label.vertex)
                  (nativeStageBrane ∅) ∧
                ∃ b ∈ C.core, C.map b = u.map ∧ C.sectionMap b = 0 ∧
                  HasFDerivAt C.sectionMap (fderiv ℝ C.sectionMap b) b ∧
                  Surjective (fderiv ℝ C.sectionMap b) := by
  obtain ⟨cap,hcap⟩ := heightWeightCap_exists G φ ha
  refine ⟨cap,hcap,?_⟩
  intro εL hε hπ R hsel hExtract
  have hsel' : ∀ β : ℝ, 0 < β → ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
      ∃ (F : TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters),
        R rate δ F aL ∧ δ < cap := by
    intro β hβ
    obtain ⟨rate,hrate,δ,hδ,hd,F,aL,hR⟩ := hsel (min β cap) (lt_min hβ hcap.1)
    exact ⟨rate,hrate,δ,hδ,hd.trans_le (min_le_left _ _),F,aL,hR,
      hd.trans_le (min_le_right _ _)⟩
  obtain ⟨rate,hrate,δ,hδ,F,aL,⟨hR,hcapδ⟩,hNative,hWeight⟩ :=
    exists_baseStage_jointSelectedWeight G φ ha hε hπ
      (fun rate δ F aL ↦ R rate δ F aL ∧ δ < cap) hsel'
  obtain ⟨gap,hAcc,hOff⟩ := hExtract rate δ F aL hR
  refine ⟨rate,hrate,δ,hδ,hcapδ,F,aL,hR,hWeight,?_,hNative,?_⟩
  · intro P
    rw [P.base]
    exact vertexProduct_baseStage_nondegeneratePair G φ (F.data aL) εL
      (F.height aL) hε hπ
  · exact baseStage_nativeRegular_all_of_localPacket G φ F aL hAcc hOff

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.selectedWeightOrder_with_nativeBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.selectedWeightOrder_with_nativeBase
