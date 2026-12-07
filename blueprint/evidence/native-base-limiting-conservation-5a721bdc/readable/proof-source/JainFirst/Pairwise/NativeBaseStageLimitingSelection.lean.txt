module

public import JainFirst.Pairwise.NativeBaseStageLimitingIndexLocal
public import JainFirst.Pairwise.NativeBaseStageRetainedInverseWeight
public import JainFirst.Pairwise.NativeBaseStageMain

/-!
# One original choice for base limiting indices and retained models

The local index cap, normalized base inverse cap and an arbitrary additional
positive cap are imposed before the original local selector is invoked.
Its complete packet and all native base and proper-stage weight conclusions
remain valid at the same chosen local datum and original positive weight.

The local index system constructed here uses that very datum and weight.
No later shrinking, replacement family or second local selection occurs.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStageLimiting

open Floer GraphCoefficients OrdinaryStageBase NativeInterface.V2 TrineAmbient
open NativeBaseStage NativeBaseStageRetained JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance baseLimitingSelectionExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Choose the entire original local packet, the base models, all original
native base conclusions and the actual local full-index system together.
The optional extra cap is fixed before this one original selection. -/
theorem selectedWeightOrder_with_originalPacket_limitingIndex
    (axes : Dart E → Vec3) (ha : GenericHeightAxes G φ axes) :
    ∃ cap : ℝ, HeightWeightCap G φ axes cap ∧
      ∀ {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi) (β : ℝ), 0 < β →
        ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < cap ∧ δ < β ∧
          ∃ (F : TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters),
            OriginalLocalPacket εL hε hπ rate δ F aL ∧
            Nonempty (LocalIndexSystem (F.data aL) δ) ∧
            (∃ baseCap, BaseModelWeightCap G φ εL baseCap ∧ δ < baseCap) ∧
            (∀ P : OrdinaryStageFamily G φ axes F aL, StageWeight G φ P δ) ∧
            (∀ P : OrdinaryStageFamily G φ axes F aL,
              NondegeneratePair
                (I₀ := ModelWithCorners.pi fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
                (I₁ := nativeStageModel (∅ : Finset E)) (P.data ∅)
                (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
                (Floer.V4.vertexBraneParam G φ) (nativeStageParam ∅)
                (Floer.V4.chordFlow (P.data ∅) 0)) ∧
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
  intro εL hε hπ β hβ
  obtain ⟨κIndex, hκIndex, hIndex⟩ :=
    exists_originalPacket_localIndexSystem_cap εL hε hπ
  obtain ⟨baseCap, hBase⟩ := exists_baseModelWeightCap G φ hε hπ
  let R := fun rate δ F aL ↦ OriginalLocalPacket εL hε hπ rate δ F aL ∧
    δ < κIndex ∧ δ < baseCap ∧ δ < β
  have hSelect : ∀ γ : ℝ, 0 < γ → ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < γ ∧
      ∃ (F : TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters), R rate δ F aL := by
    intro γ hγ
    obtain ⟨rate, hrate, δ, hδ, hd, F, aL, hPacket⟩ :=
      originalLocalPacket_selector εL hε hπ (min γ (min κIndex (min baseCap β)))
        (lt_min hγ (lt_min hκIndex (lt_min hBase.1 hβ)))
    obtain ⟨hδγ, hRest⟩ := lt_min_iff.mp hd
    obtain ⟨hδIndex, hRest'⟩ := lt_min_iff.mp hRest
    obtain ⟨hδBase, hδβ⟩ := lt_min_iff.mp hRest'
    exact ⟨rate, hrate, δ, hδ, hδγ, F, aL, hPacket, hδIndex, hδBase, hδβ⟩
  obtain ⟨rate, hrate, δ, hδ, hcapδ, F, aL, hR, hWeight, hND, hNative, hReg⟩ :=
    h hε hπ R hSelect (fun rate δ F aL hR ↦
      originalLocalPacket_nativeFields εL hε hπ rate δ F aL hR.1)
  exact ⟨rate, hrate, δ, hδ, hcapδ, hR.2.2.2, F, aL, hR.1,
    hIndex F aL hδ hR.2.1 hR.1, ⟨baseCap, hBase, hR.2.2.1⟩,
    hWeight, hND, hNative, hReg⟩

end JainFirst.Pairwise.NativeBaseStageLimiting
