module

public import JainFirst.Unconditional.ContinuationWeight.OrdinaryAllStages
public import JainFirst.Unconditional.ContinuationWeight.CylindricalAllEnds

/-!
# Main theorem for blueprint action `continuation-analysis--common-weight`

Combines `OrdinaryAllStages` (all stages `s : Finset E`, including the protected base stage `∅`
with `BaseStageNativeAdmissible`, `baseStage_nondegeneratePair`, sharper block-diagonal coercivity
and member-independent final-time frame decay rates) and `CylindricalAllEnds` (retained
`originalHeightData`, `originalFinalData`, and noncompact edge-first `actualSharedData` outgoing
and incoming ends) into ONE positive common weight `δ > 0` before local selection and before any
solution chart or continuation parameter `b : HilbertParameters`.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationWeight

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
  JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Uniform common-weight cap before local selection, simultaneously covering ALL required
endpoint families of `K_b` and every perturbation parameter `b : HilbertParameters`. -/
theorem continuationCommonWeightCap : ContinuationCommonWeightCap G φ := by
  intro a ha ε hε hπ edge Jref hRef upper hUpper R hR _ W a_cyl hEnd hFinite
  obtain ⟨β_ord, hβ_ord, hOrd⟩ := exists_ordinaryAllStages_cap G φ ha hε hπ
  obtain ⟨β_comp, hβ_comp, hComp⟩ :=
    exists_cylindricalCompactEnds_cap G φ edge hRef upper hUpper hR a_cyl hEnd hFinite
  obtain ⟨β_edge, hβ_edge, hEdge⟩ :=
    exists_cylindricalEdgeEnds_cap G φ edge hRef upper hUpper hR W a_cyl hEnd hFinite
  let β := min β_ord (min β_comp β_edge)
  have hβ : 0 < β := lt_min hβ_ord (lt_min hβ_comp hβ_edge)
  refine ⟨β, hβ, fun δ hδ hδβ F aL ↦ ?_⟩
  have hδo : δ < β_ord := hδβ.trans_le (min_le_left _ _)
  have hδc : δ < β_comp := hδβ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδe : δ < β_edge := hδβ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hBase, hAllOrd⟩ := hOrd δ hδ hδo F aL
  refine ⟨⟨hδ, hBase, hAllOrd, hComp δ hδ hδc, hEdge δ hδ hδe⟩, ?_, ?_, ?_⟩
  · intro P₁ P₂ s₁ s₂ K b
    exact ⟨K.family.exact_negative b, K.family.exact_positive b⟩
  · intro P s i K₁ K₂ K₃ K₄ b
    exact ⟨K₁.family.exact_negative b, K₁.family.exact_positive b,
      K₂.family.exact_negative b, K₂.family.exact_positive b,
      K₃.family.exact_negative b, K₃.family.exact_positive b,
      K₄.family.exact_negative b, K₄.family.exact_positive b⟩
  · intro s forward K b
    exact ⟨K.family.exact_negative b, K.family.exact_positive b⟩

/-- Joint selection order theorem: applying any local trine selector (such as `varying-vertex-data`)
at the common cap yields ONE retained positive weight `δ` carrying the entire local acceptance `R`
and simultaneous admissibility across every endpoint family of `K_b` and every `b`. -/
theorem continuationCommonWeightOrder : ContinuationCommonWeightOrder G φ := by
  intro a ha ε hε hπ edge Jref hRef upper hUpper R hR _ W a_cyl hEnd hFinite R_loc hsel
  obtain ⟨β, hβ, hCap⟩ :=
    continuationCommonWeightCap G φ a ha hε hπ edge hRef upper hUpper hR W a_cyl hEnd hFinite
  obtain ⟨rate, hrate, δ, hδ, hδβ, F, aL, hR_loc⟩ := hsel β hβ
  exact ⟨rate, hrate, δ, hδ, F, aL, hR_loc, hCap δ hδ hδβ F aL⟩

/-- **Action `continuation-analysis--common-weight` ("Choose the continuation end weight").** -/
theorem continuationCommonWeight : ContinuationCommonWeightAction G φ :=
  ⟨continuationCommonWeightCap G φ, continuationCommonWeightOrder G φ⟩

end JainFirst.Unconditional.ContinuationWeight
