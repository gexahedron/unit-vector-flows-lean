module

public import JainFirst.Floer.AffineHarmonicMarkedReadback
public import JainFirst.NativeInterface.V2.AffineNormalizedGaugeAnchors
import all JainFirst.Floer.AffineHarmonicMarkedReadback
import all JainFirst.Floer.AffineNeckFiniteMarks
import all JainFirst.Floer.AffineCenteredEndZones
import all JainFirst.Floer.V4.RelativeRescaling
import all JainFirst.NativeInterface.V2.AffineNormalizedGaugeAnchors
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineTreePathGauge
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc

/-! Actual normalized gauge displacement in the common output frame,
including every finite boundary mark. -/

open Complex Metric Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer Floer.UnaryStrip Floer.V4 MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid)
  (v : Fin (T.edges+1)) (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p)

local notation "d" => T.bodyDomains hT (Prod.snd p) v
local notation "D" => Subtype.val (T.affineNormalizedBodyParent hT p)
local notation "G" => T.affineNormalizedBodyGauge hT v p hp
local notation "M" => T.affineNormalizedBodyOutputMap hT v p hp

/-- The actual normalized source gauge is affine in the two output frames
on the entire closed disc away from its output. -/
theorem affineNormalizedBodyGauge_outputCoordinate {z : ℂ}
    (hz : z ∈ closedDisc) (hz₀ : z ≠ (d).puncture 0) :
    outputHalfPlaneCoordinate D ((G).toFun z) =
      (((M).scale : ℝ) : ℂ) * outputHalfPlaneCoordinate d z + ((M).offset : ℂ) := by
  let w := outputHalfPlaneCoordinate d z
  have hDisc := (outputFrame d).mapsTo_closed hz
  have hNe := outputFrame_ne_one_of_ne_output hz hz₀
  have hw : 0 ≤ w.im := inverseCayley_im_nonneg hDisc hNe
  have hSource : (outputFrame d).invFun (cayley w) = z := by
    change (outputFrame d).invFun (cayley (inverseCayley ((outputFrame d).toFun z))) = z
    rw [cayley_inverseCayley hNe,(outputFrame d).inverse.1 hz]
  have hFrame := T.affineNormalizedBodyGauge_framedCayley hT v p hp hw
  change (outputFrame D).toFun ((G).toFun ((outputFrame d).invFun (cayley w))) =
    cayley (((M).scale : ℂ) * w + ((M).offset : ℂ)) at hFrame
  rw [hSource] at hFrame
  have hW : 0 ≤ (((M).scale : ℂ) * w + ((M).offset : ℂ)).im :=
    upperAffine_im_nonneg (M).scale_pos.le hw
  change inverseCayley ((outputFrame D).toFun ((G).toFun z)) =
    ((M).scale : ℂ) * w + ((M).offset : ℂ)
  rw [hFrame,inverseCayley_cayley hW]

/-- The actual finite input determines the origin of the displacement
after applying the normalized gauge. -/
theorem affineNormalizedBodyGauge_displacement_vector (i : Fin (T.arity v)) {z : ℂ}
    (hz : z ∈ closedDisc) (hz₀ : z ≠ (d).puncture 0) :
    outputHalfPlaneCoordinate D ((G).toFun z) -
      (finiteCoordinate D (T.recoveryFlagIndex hT ⟨v,i⟩) : ℂ) =
      ((M).scale : ℂ) * (outputHalfPlaneCoordinate d z - (finiteCoordinate d i : ℂ)) := by
  let a := (d).puncture i.succ
  have ha : a ∈ closedDisc := sphere_subset_closedBall ((d).puncture_mem_discBoundary i.succ)
  have ha₀ : a ≠ (d).puncture 0 := fun h ↦ Fin.succ_ne_zero _ (polygonDomain_puncture_injective d h)
  have hA := T.affineNormalizedBodyGauge_outputCoordinate hT v p hp ha ha₀
  change outputHalfPlaneCoordinate D ((G).toFun ((d).puncture i.succ)) =
    ((M).scale : ℂ) * outputHalfPlaneCoordinate d ((d).puncture i.succ) + ((M).offset : ℂ) at hA
  rw [T.affineNormalizedBodyGauge_input hT v i p hp] at hA
  simp only [finitePuncture_coordinate] at hA
  rw [T.affineNormalizedBodyGauge_outputCoordinate hT v p hp hz hz₀,hA]
  ring

/-- Normalized distances from each measured input are the actual positive
component scale times the corresponding inverse-gauge distance. -/
theorem affineNormalizedBodyGauge_inv_displacement_norm (i : Fin (T.arity v)) {y : ℂ}
    (hy : y ∈ closedDisc) (hy₀ : y ≠ (D).puncture 0) :
    ‖outputHalfPlaneCoordinate D y - (finiteCoordinate D (T.recoveryFlagIndex hT ⟨v,i⟩) : ℂ)‖ =
      (M).scale * ‖outputHalfPlaneCoordinate d ((G).invFun y) - (finiteCoordinate d i : ℂ)‖ := by
  let z := (G).invFun y
  have hz : z ∈ closedDisc := (G).symm.mapsTo_closed hy
  have hg : (G).toFun z = y := (G).inverse.2 hy
  have hz₀ : z ≠ (d).puncture 0 := fun h ↦ hy₀
    (hg.symm.trans ((congrArg (G).toFun h).trans (T.affineNormalizedBodyGauge_output hT v p hp)))
  have hW := T.affineNormalizedBodyGauge_displacement_vector hT v p hp i hz hz₀
  change outputHalfPlaneCoordinate D ((G).toFun z) - _ = _ at hW
  rw [hg] at hW
  rw [hW,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (M).scale_pos]

end JainFirst.NativeInterface.V2.DomainTree
