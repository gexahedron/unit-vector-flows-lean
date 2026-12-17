module

public import JainFirst.Pairwise.NativeBaseStageRetainedInverseWeight
public import JainFirst.Pairwise.NativeBaseStageMain

/-!
# One original local selection with the retained base model inverses

Choose the normalized base inverse cap before invoking the original
local selector.  Its entire original packet, all proper-stage weights,
all native base end gaps, and all actual native base regularity charts
remain valid at the same chosen datum and weight.  No existing selected
weight is shrunk or replaced after the fact.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStageRetained

open Floer GraphCoefficients OrdinaryStageBase NativeInterface.V2 TrineAmbient NativeBaseStage
open JainFirst.Analysis JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance baseStageInverseSelectionExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The complete original local packet, all native base conclusions and
all-stage retained analysis use one initial choice with a genuine base
normalized-model inverse cap. -/
theorem selectedWeightOrder_with_originalPacket_baseModels
    (axes : Dart E → Vec3) (ha : GenericHeightAxes G φ axes) :
    ∃ cap : ℝ, HeightWeightCap G φ axes cap ∧
      ∀ {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi),
        ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < cap ∧
          ∃ (F : TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters),
            OriginalLocalPacket εL hε hπ rate δ F aL ∧
            (∃ baseCap, BaseModelWeightCap G φ εL baseCap ∧ δ < baseCap) ∧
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
  obtain ⟨cap, hcap, h⟩ := selectedWeightOrder_with_nativeBase G φ axes ha
  refine ⟨cap, hcap, ?_⟩
  intro εL hε hπ
  obtain ⟨baseCap, hBase⟩ := exists_baseModelWeightCap G φ hε hπ
  let R := fun rate δ F aL ↦ OriginalLocalPacket εL hε hπ rate δ F aL ∧ δ < baseCap
  have hSelect : ∀ β : ℝ, 0 < β → ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
      ∃ (F : TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters), R rate δ F aL := by
    intro β hβ
    obtain ⟨rate, hrate, δ, hδ, hd, F, aL, hPacket⟩ :=
      originalLocalPacket_selector εL hε hπ (min β baseCap) (lt_min hβ hBase.1)
    exact ⟨rate, hrate, δ, hδ, hd.trans_le (min_le_left _ _), F, aL,
      hPacket, hd.trans_le (min_le_right _ _)⟩
  obtain ⟨rate, hrate, δ, hδ, hcapδ, F, aL, hR, hWeight, hND, hNative, hReg⟩ :=
    h hε hπ R hSelect (fun rate δ F aL hR ↦
      originalLocalPacket_nativeFields εL hε hπ rate δ F aL hR.1)
  exact ⟨rate, hrate, δ, hδ, hcapδ, F, aL, hR.1,
    ⟨baseCap, hBase, hR.2⟩, hWeight, hND, hNative, hReg⟩

end JainFirst.Pairwise.NativeBaseStageRetained
