module

public import JainFirst.Unconditional.SelectedEndJets.Main
public import JainFirst.Pairwise.NativeBaseStagePacketAmbientEndJets
public import JainFirst.Pairwise.OrdinaryStagePreglue

/-! The retained ordinary decay input on all three original chord
pairs. The base case uses the same original accepted local packet,
not an assertion that StageWeight alone controls empty-stage ends. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinarySliceCoverage

open Floer Floer.V4 NativeInterface.V2 Unconditional.OrdinaryStage
open Unconditional.SelectedWeight Unconditional.SelectedEndJets
open OrdinaryStagePreglue NativeBaseStage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}
  {δ rate γ : ℝ} {s : Finset E}

omit [Fintype V] [DecidableEq E] in
private theorem ambientEndJets_shorten_rate
    {D : StripData (sphereProductForm (Dart E))} {i o : mixedStageChord G D s}
    (h : AmbientEndJets G D s i o rate) (hγ : γ ≤ rate) :
    AmbientEndJets G D s i o γ := by
  intro u out k
  obtain ⟨C,R,hC,hR,hJet⟩ := h u out k
  refine ⟨C,R,hC,hR,fun x t ht hx ↦ (hJet x t ht hx).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  simpa only [neg_mul] using
    neg_le_neg (mul_le_mul_of_nonneg_right hγ (abs_nonneg x))

/-- The selected packet and the retained stage weight give one common
physical rate greater than δ for all three pairs of a broken strip. -/
theorem exists_same_packet_ordinary_three_end_rates
    (hw : StageWeight G φ P δ)
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL)
    (i m o : mixedStageChord G (P.data s) s) :
    ∃ γ > δ,
      AmbientEndJets G (P.data s) s i o γ ∧
      AmbientEndJets G (P.data s) s m o γ ∧
      AmbientEndJets G (P.data s) s i m γ := by
  have hPair (a b : mixedStageChord G (P.data s) s) :
      ∃ γ > δ, AmbientEndJets G (P.data s) s a b γ := by
    by_cases hs : s = ∅
    · subst s
      exact baseStage_ambientQuotientEndJets_of_originalLocalPacket G φ F aL P hPacket a b
    · obtain ⟨γ,hPos,hδγ,_,hA,_⟩ :=
        memberEndJets_of_stageWeight G φ P hw s hs a b
      exact ⟨γ,hδγ,hA⟩
  obtain ⟨γW,hγW,hW⟩ := hPair i o
  obtain ⟨γL,hγL,hL⟩ := hPair m o
  obtain ⟨γR,hγR,hR⟩ := hPair i m
  let γ := min γW (min γL γR)
  refine ⟨γ,lt_min hγW (lt_min hγL hγR), ?_,?_,?_⟩
  · exact ambientEndJets_shorten_rate hW (min_le_left _ _)
  · exact ambientEndJets_shorten_rate hL ((min_le_right _ _).trans (min_le_left _ _))
  · exact ambientEndJets_shorten_rate hR ((min_le_right _ _).trans (min_le_right _ _))

/-- For a nonempty ordinary stage the retained StageWeight already
supplies the same three bounds, without a separate base packet. -/
theorem exists_same_ordinary_three_end_rates_of_nonempty
    (hw : StageWeight G φ P δ) (hs : s ≠ ∅) (i m o : mixedStageChord G (P.data s) s) :
    ∃ γ > δ,
      AmbientEndJets G (P.data s) s i o γ ∧
      AmbientEndJets G (P.data s) s m o γ ∧
      AmbientEndJets G (P.data s) s i m γ := by
  obtain ⟨γW,_,hγW,_,hW,_⟩ := memberEndJets_of_stageWeight G φ P hw s hs i o
  obtain ⟨γL,_,hγL,_,hL,_⟩ := memberEndJets_of_stageWeight G φ P hw s hs m o
  obtain ⟨γR,_,hγR,_,hR,_⟩ := memberEndJets_of_stageWeight G φ P hw s hs i m
  let γ := min γW (min γL γR)
  refine ⟨γ,lt_min hγW (lt_min hγL hγR), ?_,?_,?_⟩
  · exact ambientEndJets_shorten_rate hW (min_le_left _ _)
  · exact ambientEndJets_shorten_rate hL ((min_le_right _ _).trans (min_le_left _ _))
  · exact ambientEndJets_shorten_rate hR ((min_le_right _ _).trans (min_le_right _ _))

end JainFirst.Pairwise.NativeOrdinarySliceCoverage

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceCoverage.exists_same_packet_ordinary_three_end_rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceCoverage.exists_same_packet_ordinary_three_end_rates

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceCoverage.exists_same_ordinary_three_end_rates_of_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceCoverage.exists_same_ordinary_three_end_rates_of_nonempty
