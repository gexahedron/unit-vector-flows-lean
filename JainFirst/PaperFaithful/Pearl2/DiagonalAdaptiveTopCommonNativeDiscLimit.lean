module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonDiscs
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryPhaseNativeConvergence
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonDiscs
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighDiscs
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopNativeCollision
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionConvergence
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryPhaseNativeConvergence

/-! The transported top discs have the literal native minimum collision as their limit. -/

public noncomputable section

open Filter Function Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryMarkCollision FirstUnaryMorseBoundary MiddleUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2250000

private theorem twoMarkedGromov_congr_eventually {u v : ℕ → Disc triangleModel triangle}
    {mark mark' : ℕ → Fin 2 → discBoundary} {T : TwoMarkedStableDisc}
    (h : TwoMarkedDiscGromovConverges u mark T) (hu : u =ᶠ[atTop] v) (hm : mark =ᶠ[atTop] mark') :
    TwoMarkedDiscGromovConverges v mark' T := by
  rcases h with ⟨r, hdom, hclosed, hmaps, hneck, hzero, hone, henergy, hclass⟩
  refine ⟨r, hdom, hclosed, ?_, hneck, ?_, ?_, ?_, ?_⟩
  · intro j
    rcases hmaps j with ⟨hl, hd⟩
    refine ⟨hl.congr_inseparable (hu.mono (fun n hn z _ ↦ Inseparable.of_eq ?_)), ?_⟩
    · rw [hn]
    · intro x S hK hS k
      exact (hd x S hK hS k).congr (hu.mono (fun _ hn _ _ ↦ by simp only [hn]))
  · exact hzero.congr' (hm.mono (fun n hn ↦ by rw [hn]))
  · exact hone.congr' (hm.mono (fun n hn ↦ by rw [hn]))
  · exact henergy.congr' (hu.mono (fun n hn ↦ by rw [hn]))
  · filter_upwards [hclass, hu] with n hc hn
    exact hn ▸ hc

/-- Both transported infinite top approaches converge in the full native
two-marked Gromov sense to the actual old minimum stable targets. The
whole-sphere gauges, derivatives, energy, marks and integral class remain
the ones of that checked minimum geometry. -/
theorem topCommonNativeDiscLimit (i : Fin 3) (s : ℕ → ℝ) (upper : Bool)
    (h : Tendsto s atTop (if upper then atTop else atBot)) :
    TwoMarkedDiscGromovConverges
      (fun n ↦ (topCommonMarkedDisc i (s n)).map.val)
      (fun n j ↦ (topCommonMarkedDisc i (s n)).mark j) (target i upper) := by
  let w n := topGhostPhase (s n)
  have hsource : Tendsto (fun n ↦ sourcePhase (s n)) atTop (𝓝 (1 : Circle)) := by
    cases upper
    · exact sourcePhase_tendsto_top_collision_left.comp h
    · exact sourcePhase_tendsto_top_collision_right.comp h
  have hsign : (∀ᶠ n in atTop, (w n).val = sourcePhase (s n) ∧ phaseSector (w n) = upper) := by
    cases upper
    · filter_upwards [h.eventually (eventually_lt_atBot (0 : ℝ))] with n hn
      have hs : s n < 0 := hn
      refine ⟨topGhostPhase_eq _ hs.ne, Bool.eq_false_iff.mpr fun he ↦ ?_⟩
      have hp := (phaseSector_eq_true_iff (w n)).1 he
      rw [topGhostPhase_im _ hs.ne] at hp
      exact hp.not_gt (div_neg_of_neg_of_pos (by linarith only [hs]) (phaseDen_pos _))
    · filter_upwards [h.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
      have hs : 0 < s n := hn
      refine ⟨topGhostPhase_eq _ hs.ne', (phaseSector_eq_true_iff (w n)).2 ?_⟩
      rw [topGhostPhase_im _ hs.ne']
      exact div_pos (by linarith only [hs]) (phaseDen_pos _)
  have hmin := actual_collision_gromov_limit_of_phaseSector i w upper
    (hsign.mono (fun _ h ↦ h.2)) (hsource.congr' (hsign.mono (fun _ h ↦ h.1.symm)))
  have hp : ∀ᶠ n in atTop, (FirstUnaryMorseBoundary.fromPhase i (w n)).disc = topCommonMarkedDisc i (s n) := by
    filter_upwards [h.eventually (topCommonPhaseCut_tendsto_plateau i upper), hsign] with n hcut hs
    rw [topCommonMarkedDisc_at_plateau i (s n) hcut]
    change triangleTwoMarkedDisc i Incidence.axialBasePoint (secondMark (w n).val (w n).property.1) =
      triangleTwoMarkedDisc i Incidence.axialBasePoint (topCommonSecondMark (s n))
    apply congrArg (triangleTwoMarkedDisc i Incidence.axialBasePoint)
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun q : Circle ↦ (q : ℂ)) hs.1
  apply twoMarkedGromov_congr_eventually hmin
  · exact hp.mono (fun _ hn ↦ congrArg
      (fun a : MarkedDisc (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i) ↦ a.map.val) hn)
  · exact hp.mono (fun _ hn ↦ congrArg
      (fun a : MarkedDisc (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i) ↦ fun j ↦ a.mark j) hn)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
