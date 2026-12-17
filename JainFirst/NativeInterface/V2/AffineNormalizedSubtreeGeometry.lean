module

public import JainFirst.NativeInterface.V2.AffineSubtreeIntervalLabels
public import JainFirst.NativeInterface.V2.AffineNormalizedNeckFrame
public import JainFirst.Floer.AffineTreeCenteredMargins
import all JainFirst.NativeInterface.V2.AffineSubtreeIntervalLabels
import all JainFirst.NativeInterface.V2.AffineNormalizedNeckFrame
import all JainFirst.NativeInterface.V2.AffineNormalizedGaugeAnchors
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyRecovery
import all JainFirst.NativeInterface.V2.AffineRecoveryPositiveReadback
import all JainFirst.NativeInterface.V2.AffineNormalizedSewingRecovery
import all JainFirst.NativeInterface.V2.AffineNormalizedMarkCoordinates
import all JainFirst.NativeInterface.V2.AffineRecoveryLandmarks
import all JainFirst.NativeInterface.V2.AffineBodyExtremalFlags
import all JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.Floer.AffineHarmonicMarkedReadback
import all JainFirst.Floer.AffineTreeCenteredMargins
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc

/-! Actual external marks, subtree spans and neck distances in the
normalized parent frame of a positive moving affine chart. -/

open Complex Metric Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid)
  (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p)

local notation "d" => T.bodyDomains hT (Prod.snd p)
local notation "U" => (T.withComponentDomains d)
local notation "hU" => withComponentDomains_valid hT d
local notation "D" => Subtype.val (T.affineNormalizedBodyParent hT p)
local notation "A" => affineContract U hU p (fun e ↦ le_of_lt (hp e))
local notation "N" => stableNormalizer (T.sewnArity_stable hT) (T.affineBodyPositiveDomain hT p hp)
local notation "F" => fun v ↦ T.affineNormalizedBodyOutputMap hT v p hp

/-- The actual positive normalized gauge carries each original external
input to its measured parent mark. -/
theorem affineNormalizedBodyGauge_external (x : T.ExternalInput) :
    (T.affineNormalizedBodyGauge hT x.val.1 p hp).toFun ((d x.val.1).puncture x.val.2.succ) =
      (D).puncture (T.recoveryExternalIndex hT x).succ := by
  have h := T.affineNormalizedBodyGauge_input hT x.val.1 x.val.2 p hp
  change _ = (D).puncture (T.recoveryFlagIndex hT x.val).succ at h
  rwa [T.recoveryFlagIndex_external hT x] at h

theorem affineNormalizedBodyGauge_external_raw_mark (x : T.ExternalInput) :
    (N).invFun ((D).puncture (T.recoveryExternalIndex hT x).succ) =
      ((A).gauge x.val.1).toFun ((d x.val.1).puncture x.val.2.succ) := by
  let z := ((A).gauge x.val.1).toFun ((d x.val.1).puncture x.val.2.succ)
  have hMark := T.affineNormalizedBodyGauge_external hT p hp x
  change (N).toFun z = (D).puncture (T.recoveryExternalIndex hT x).succ at hMark
  rw [← hMark]
  exact (N).inverse.1 (((A).gauge x.val.1).mapsTo_closed
    (sphere_subset_closedBall ((d x.val.1).puncture_mem_discBoundary x.val.2.succ)))

set_option maxHeartbeats 1800000 in
/-- The normalized endpoint difference is the real subtree width
multiplied by the actual gauge dilation of its owner. -/
theorem affineNormalizedBody_subtreeSpan (v : Fin (T.edges+1)) :
    finiteCoordinate D (T.recoveryWidthIndex hT v) - finiteCoordinate D (T.recoveryFirstIndex hT v) =
      ((F v).scale) * (U).assembledWidth hU p.1 v := by
  let l := T.firstFlag hT v
  let r := T.lastFlag hT v
  have hIndex := affineBodyExternalIndex_eq_recoveryExternalIndex T hT p hp
  have hExt (x : T.ExternalInput) :
      finiteCoordinate D (T.recoveryExternalIndex hT x) =
        normalizedParentExternalCoordinate (U) hU p hp x := by
    rw [← hIndex]
    exact (normalizedBodyExternalCoordinate_eq T hT p hp x).symm
  have hL : (U).leftmostExternal hU l = T.leftmostExternal hT l :=
    Subtype.ext (leftmostExternal_withComponentDomains T hT d l)
  have hR : (U).rightmostExternal hU r = T.rightmostExternal hT r :=
    Subtype.ext (rightmostExternal_withComponentDomains T hT d r)
  have hFirst : finiteCoordinate D (T.recoveryFirstIndex hT v) =
      (U).normalizedParentFlagCoordinate hU p hp l := by
    change finiteCoordinate D (T.recoveryExternalIndex hT (T.leftmostExternal hT l)) =
      normalizedParentExternalCoordinate (U) hU p hp ((U).leftmostExternal hU l)
    rw [hL]
    exact hExt _
  have hLast : finiteCoordinate D (T.recoveryWidthIndex hT v) =
      normalizedParentExternalCoordinate (U) hU p hp ((U).rightmostExternal hU r) := by
    rw [hR]
    exact hExt _
  have h := (U).normalizedParentFullWidth_eq hU p hp v
  change (normalizedParentExternalCoordinate (U) hU p hp ((U).rightmostExternal hU r) -
    (U).normalizedParentFlagCoordinate hU p hp l) / (U).normalizedParentComponentScale hU p hp v =
      (U).assembledWidth hU p.1 v at h
  rw [← hLast,← hFirst,← T.affineNormalizedBodyOutputMap_scale hT v p hp] at h
  exact ((div_eq_iff (F v).scale_pos.ne').mp h).trans (mul_comm _ _)

theorem affineNormalizedBody_childScale (e : Fin T.edges) :
    (F e.succ).scale = (F (T.parent e)).scale * (U).edgeDilation hU p.1 e := by
  have h := (U).edgeDilation_eq_normalizedParentComponentScale_ratio hU p hp e
  change (U).edgeDilation hU p.1 e =
    (U).normalizedParentComponentScale hU p hp e.succ /
      (U).normalizedParentComponentScale hU p hp (T.parent e) at h
  rw [← T.affineNormalizedBodyOutputMap_scale hT e.succ p hp,
    ← T.affineNormalizedBodyOutputMap_scale hT (T.parent e) p hp] at h
  exact ((eq_div_iff (F (T.parent e)).scale_pos.ne').mp h).symm.trans (mul_comm _ _)

/-- In the common normalized parent, the center of an edge is its
child's leftmost external mark and its radial distance has the
positive scale of the parent component. -/
theorem affineNormalizedBody_neckDistance (e : Fin T.edges) {y : ℂ}
    (hy : y ∈ closedDisc) (hy₀ : y ≠ (D).puncture 0) :
    ‖outputHalfPlaneCoordinate D y - (finiteCoordinate D (T.recoveryFirstIndex hT e.succ) : ℂ)‖ =
      (F (T.parent e)).scale *
        (U).affineCenteredNodeDistance hU p (fun f ↦ (hp f).le) e ((N).invFun y) := by
  have h := T.affineNormalizedBodyGauge_inv_displacement_norm hT (T.parent e) p hp (T.slot e) hy hy₀
  change ‖outputHalfPlaneCoordinate D y - (finiteCoordinate D (T.recoveryFlagIndex hT (T.nodalInput e)) : ℂ)‖ =
    _ at h
  rw [T.recoveryFlagIndex_nodalInput hT e] at h
  exact h

end JainFirst.NativeInterface.V2.DomainTree
