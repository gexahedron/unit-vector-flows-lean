module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedMinimumUnaryFibre
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryPhaseNativeConvergence
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedMinimumUnaryFibre
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.RegularityMarked

/-! The same actual stabilized minimum profile has the native
two-marked ghost limit, in its physical output-first order. -/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryMorseBoundary FirstUnaryMarkCollision MiddleUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2750000

local notation "A" => sharedUnarySourceParameter sharedCommonCutoffRadius

private theorem sharedMinimumRepresentative {i : Fin 3}
    (u : SharedUnaryConfiguration A 0 0 i) (w : MinimumPhase)
    (hw : w.val = sourcePhase (-u.phase)) :
    Quotient.mk _ (FirstUnaryMorseBoundary.fromPhase i w).disc = sharedUnarySwapOrbit u.disc := by
  have h := minimumSwappedDisc_eq u
  unfold minimumOrbit at h
  have hMark : sharedUnarySecondMark (-u.phase) = secondMark w.val w.property.1 :=
    Subtype.ext hw.symm
  rw [hMark, trineShearMorsePoint_zero] at h
  exact h.symm

/-- The literal common minimum marked quotients have native convergence
in each ordered sector, retaining both marks, the physical maps, energy
and the full relative class. -/
theorem sharedCommonMinimum_nativeDiscLimit (i : Fin 3) (upper : Bool)
    (u : ℕ → SharedUnaryConfiguration A 0 0 i) (w : ℕ → MinimumPhase)
    (hw : ∀ n, (w n).val = sourcePhase (-(u n).phase))
    (hSector : ∀ᶠ n in atTop, phaseSector (w n) = upper)
    (h : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (1 : Circle))) :
    ∃ d : ℕ → MarkedDisc (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i),
      (∀ n, Quotient.mk _ (d n) = sharedUnarySwapOrbit (u n).disc) ∧
      TwoMarkedDiscGromovConverges (fun n ↦ (d n).map.val) (fun n j ↦ (d n).mark j)
        (target i upper) :=
  ⟨fun n ↦ (FirstUnaryMorseBoundary.fromPhase i (w n)).disc,
    fun n ↦ sharedMinimumRepresentative (u n) (w n) (hw n),
    actual_collision_gromov_limit_of_phaseSector i w upper hSector h⟩

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
