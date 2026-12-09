module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonDiscs
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonDiscs
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonRotation
import all JainFirst.Floer.Triangle
import all JainFirst.J0TriangleRotations
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopStableCollision
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollision
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidence
import all JainFirst.PaperFaithful.Pearl2.RegularityMarked

/-! The actual marked discs are carried by the physical ambient rotation on the entire source. -/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000

local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "H" => trineHomeomorphSO3

private theorem rotation_mul (g h : TriangleRotationGroup) (x : TrineProduct) :
    triangleProjectiveRotation (g * h) x =
      triangleProjectiveRotation g (triangleProjectiveRotation h x) := by
  apply triangleCoordinates.injective
  calc
    triangleCoordinates (triangleProjectiveRotation (g * h) x) =
        (g.val * h.val) • triangleCoordinates x := triangleProjectiveRotation_coordinates _ _
    _ = g.val • (h.val • triangleCoordinates x) := mul_smul _ _ _
    _ = g.val • triangleCoordinates (triangleProjectiveRotation h x) :=
      congrArg (g.val • ·) (triangleProjectiveRotation_coordinates h x).symm
    _ = triangleCoordinates (triangleProjectiveRotation g (triangleProjectiveRotation h x)) :=
      (triangleProjectiveRotation_coordinates g _).symm

private theorem basedRotation_transport (i : Fin 3) (a : ℝ) (q : TrineLevel) :
    basedRotation i (topCommonTrineEquiv a q) = topCommonRotation a * basedRotation i q := by
  apply SU2.psuEquivSO3.injective
  have h : H (topCommonTrineEquiv a q) = topCommonFrame a * H q :=
    trineHomeomorphSO3.apply_symm_apply _
  rw [map_mul, basedRotation, basedRotation, topCommonRotation, ContinuousMulEquiv.apply_symm_apply,
    ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply, h, mul_assoc]

/-- The normalized holomorphic disc is literally the old physical disc
after the chosen ambient simultaneous rotation on its whole closed domain. -/
theorem topCommonMarkedDisc_transport (i : Fin 3) (s : ℝ) :
    EqOn (topCommonMarkedDisc i s).map.val
      (triangleProjectiveRotation (topCommonRotation (topCommonPhaseCut i s)) ∘
        (topMarkedRepresentative i s).map.val) closedDisc := by
  intro z hz
  let a := topCommonPhaseCut i s
  change (triangleNormalizedDisc i (topCommonTrineEquiv a p₃)).map.val z =
    triangleProjectiveRotation (topCommonRotation a)
      ((triangleRotatedReference i (basedRotation i p₃)).map.val z)
  calc
    _ = (triangleRotatedReference i (basedRotation i (topCommonTrineEquiv a p₃))).map.val z :=
      normalizedDisc_eqOn_based i _ hz
    _ = _ := by
      rw [basedRotation_transport, triangleRotatedReference_apply, triangleRotatedReference_apply, rotation_mul]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
