module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopNullaryCompatibility
public import JainFirst.PaperFaithful.Pearl2.TopUnaryFrames
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollision
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumPaperNullary
import all JainFirst.PaperFaithful.Pearl2.TriangleNullaryCarrier
import all JainFirst.PaperFaithful.Pearl2.RegularityRepresentative
import all JainFirst.J0TriangleRotations

/-! A continuous physical continuation of the positive leaf to the selected actual nullary bead. -/

public noncomputable section

open Function Metric Set TauCeti
open JainFirst.Floer
open scoped Topology unitInterval

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryOperationSelection TopUnary TriangleNullaryCarrier

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1950000

local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)

def topNullaryBasePath : Path p₃ Incidence.axialBasePoint := PathConnectedSpace.somePath _ _

/-- Each point of the evaluation path carries an actual holomorphic marked
disc in the same integral diagonal class and with the same source mark. -/
def movingTopCollisionBead (i : Fin 3) (t : I) : OneMarkedDisc (trineDiagonalBasis i) :=
  triangleRotatedReference i (basedRotation i (topNullaryBasePath t))

theorem movingTopCollisionBead_eval (i : Fin 3) (t : I) :
    (movingTopCollisionBead i t).map.val.eval ((movingTopCollisionBead i t).mark 0) = topNullaryBasePath t := by
  let p := topNullaryBasePath t
  have hm : (movingTopCollisionBead i t).mark 0 = (⟨1, by simp [discBoundary]⟩ : discBoundary) :=
    Subtype.ext (triangleRotatedReference_mark i (basedRotation i p))
  rw [hm]
  exact (basedBoundary_eval i p 1).symm.trans (basedBoundary_one i p)

private theorem continuous_basedRotation (i : Fin 3) : Continuous (basedRotation i) :=
  SU2.psuEquivSO3.symm.continuous.comp (trineHomeomorphSO3.continuous.mul continuous_const)

/-- Continuity in the compact-open topology of the entire physical disc
map, including its actual fixed source mark. -/
def movingTopCollisionClosedMaps (i : Fin 3) : C(I, C(closedDisc, TrineProduct)) := by
  let g := basedRotation i ∘ topNullaryBasePath
  have hg : Continuous g := (continuous_basedRotation i).comp topNullaryBasePath.continuous
  let u := (triangleReferenceMarkedDisc i).map.val.closedMap
  let base : I × closedDisc → TriangleRotationGroup × TrineProduct := fun a ↦ (g a.1, u a.2)
  have hb : Continuous base := (hg.comp continuous_fst).prodMk (u.continuous.comp continuous_snd)
  have h : Continuous (fun a : I × closedDisc ↦ (movingTopCollisionBead i a.1).map.val a.2) := by
    refine (continuous_triangleProjectiveRotation.comp hb).congr fun a ↦ ?_
    change triangleProjectiveRotation (g a.1) ((triangleReferenceMarkedDisc i).map.val a.2) = _
    rw [triangleReferenceMarkedDisc_apply, movingTopCollisionBead, triangleRotatedReference_apply]
    rfl
  exact (⟨_, h⟩ : C(I × closedDisc, TrineProduct)).curry

theorem movingTopCollisionClosedMaps_apply (i : Fin 3) (t : I) (z : closedDisc) :
    movingTopCollisionClosedMaps i t z = (movingTopCollisionBead i t).map.val z := by
  unfold movingTopCollisionClosedMaps
  rfl

theorem movingTopCollisionBead_zero (i : Fin 3) : movingTopCollisionBead i 0 = topCollisionDisc i := by
  rw [movingTopCollisionBead, topNullaryBasePath.source]
  unfold topCollisionDisc
  rfl

/-- At the minimum the continued leaf is the physical marked nullary disc,
with the same integral class and equality on the physical closed disc. -/
theorem movingTopCollisionBead_one (i : Fin 3) :
    (movingTopCollisionBead i 1).Reparametrized (TriangleNullaryCarrier.normalizedRaw i).disc := by
  rw [movingTopCollisionBead, topNullaryBasePath.target]
  refine ⟨DiscAutomorphism.refl, (normalizedDisc_eqOn_based i Incidence.axialBasePoint).symm, ?_⟩
  intro j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  change ((triangleRotatedReference i (basedRotation i Incidence.axialBasePoint)).mark 0 : ℂ) =
    ((TriangleNullaryCarrier.normalizedRaw i).disc.mark 0 : ℂ)
  rw [triangleRotatedReference_mark, normalizedRaw_mark]
  rfl

/-- The selected nullary solution at the endpoint keeps its actual backward ray. -/
def movingTopNullaryEndpoint (D : Family) (i : Fin 3) : (withMinimumCollisions D).moduli 0 ![] 0 :=
  (selectedMinimumNullaryEquiv D).symm ⟨i, Quotient.mk _ (TriangleNullaryCarrier.normalizedRaw i)⟩

theorem movingTopNullaryEndpoint_class (D : Family) (i : Fin 3) :
    (withMinimumCollisions D).relClass 0 ![] 0 (movingTopNullaryEndpoint D i) = trineDiagonalBasis i := by
  rw [selectedMinimumNullaryEquiv_class, movingTopNullaryEndpoint, Equiv.apply_symm_apply]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
