module

public import JainFirst.Pairwise.OrdinaryStageBaseReferenceSpectral
public import JainFirst.Unconditional.SelectedWeight.Main

/-! A joint consumer of local selection at a tighter initial cap. Fix the
local height first; preserve the same selected packet, weight and rate. -/

@[expose] public noncomputable section

open TauCeti
open scoped Manifold

namespace JainFirst.Pairwise.OrdinaryStageBase

open Floer TrineAmbient JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Choose once below both native caps at the fixed local height. The
entire local selection result is retained, and the same weight is admissible
for the exact base ends and the retained height-stage analysis. -/
theorem exists_baseStage_jointSelectedWeight {axes : Dart E → Vec3}
    (haxes : GenericHeightAxes G φ axes) {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (R : ℝ → ℝ → TrineKleinHilbertHeightFamily ε → JainFirst.Analysis.HilbertParameters → Prop)
    (hsel : ∀ β : ℝ, 0 < β → ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
      ∃ (F : TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters),
        R rate δ F aL) :
    ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∃ (F : TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters),
        R rate δ F aL ∧ BaseStageNativeAdmissible G φ axes F aL δ ∧
          ∀ P : OrdinaryStageFamily G φ axes F aL, StageWeight G φ P δ := by
  obtain ⟨η,hheight⟩ := heightWeightCap_exists G φ haxes
  obtain ⟨m,hm,hbase⟩ := exists_baseStage_spectralCap_before_localSelection G φ hε hπ
  obtain ⟨rate,hrate,δ,hδ,hd,F,aL,hR⟩ := hsel (min η m) (lt_min hheight.1 hm)
  refine ⟨rate,hrate,δ,hδ,F,aL,hR,?_,fun P ↦
    stageWeight_of_cap G φ hheight hδ (hd.trans_le (min_le_left _ _)) P⟩
  intro P
  have he : δ < m := hd.trans_le (min_le_right _ _)
  change ∀ g : mixedStageChord G (P.data ∅) ∅, _
  rw [P.base]
  intro g
  obtain ⟨gap,hgap,hreal⟩ := hbase F aL g
  exact ⟨gap,⟨hδ,he.trans hgap⟩,hreal⟩

end JainFirst.Pairwise.OrdinaryStageBase

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.exists_baseStage_jointSelectedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.exists_baseStage_jointSelectedWeight
