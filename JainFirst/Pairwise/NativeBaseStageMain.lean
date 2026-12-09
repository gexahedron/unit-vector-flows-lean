module

public import JainFirst.Pairwise.NativeBaseStageJointRegularity
public import JainFirst.Pairwise.NativeBaseStageOriginalPacket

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

local instance baseStageOriginalMainExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The actual original WHOLE local selector, selected once, supports the
full native base stage. There is no remaining selector-existence or local-field
extraction premise, and every original packet conclusion is retained. -/
theorem selectedWeightOrder_with_originalPacket_nativeBase
    (axes : Dart E → Vec3) (ha : GenericHeightAxes G φ axes) :
    ∃ cap : ℝ, HeightWeightCap G φ axes cap ∧
      ∀ {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi),
        ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < cap ∧
          ∃ (F : TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters),
            OriginalLocalPacket εL hε hπ rate δ F aL ∧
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
  obtain ⟨cap,hcap,h⟩ := selectedWeightOrder_with_nativeBase G φ axes ha
  refine ⟨cap,hcap,?_⟩
  intro εL hε hπ
  exact h hε hπ (OriginalLocalPacket εL hε hπ)
    (originalLocalPacket_selector εL hε hπ)
    (originalLocalPacket_nativeFields εL hε hπ)

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.selectedWeightOrder_with_originalPacket_nativeBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.selectedWeightOrder_with_originalPacket_nativeBase
