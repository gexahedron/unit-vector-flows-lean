module

public import JainFirst.NativeInterface.V2.AffineHarmonicThinLocations
public import JainFirst.NativeInterface.V2.AffineHarmonicExteriorMargin
public import JainFirst.NativeInterface.V2.ConsecutiveBlockSeparation
import all JainFirst.NativeInterface.V2.AffineHarmonicThinLocations
import all JainFirst.NativeInterface.V2.AffineHarmonicNormalizedCollars
import all JainFirst.NativeInterface.V2.AffineHarmonicCollarMargins
import all JainFirst.NativeInterface.V2.AffineSubtreeIntervalLabels
import all JainFirst.NativeInterface.V2.AffineNormalizedSubtreeGeometry
import all JainFirst.NativeInterface.V2.AffineRecoveryIntervals
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.Floer.AffineHarmonicBodyParameters
import all JainFirst.Floer.AffineBodyCompressionWithRadii
import all JainFirst.Floer.ConsecutiveMarkBlockMasks
import all JainFirst.Floer.V4.RelativeRescaling
import all JainFirst.NativeInterface.Coherence

/-! Every point of every literal positive thin patch is in the unit
plateau of its actual complete-interval global mask. -/

open Complex Metric Set TauCeti

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.V4 MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

@[expose] def NormalizedThinCollar.blockInterval {n : ℕ} {D : Domain n} (C : NormalizedThinCollar D) :
    ConsecutiveMarkBlock n :=
  ⟨(C.first,C.last),C.ordered.le⟩

namespace DomainTree

variable {O : Type} (T : DomainTree O) (hT : T.Valid)
  (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p)

local notation "R" => T.affineHarmonicBodyEndRadii hT
local notation "q" => T.affineHarmonicBodyCompressedParameters hT p
local notation "hq" => T.affineBodyCompressedParametersWith_positive hT R p hp
local notation "d" => T.bodyDomains hT (Prod.snd q)
local notation "U" => (T.withComponentDomains d)
local notation "hU" => withComponentDomains_valid hT d
local notation "D" => Subtype.val (T.affineNormalizedBodyParent hT q)
local notation "N" => stableNormalizer (T.sewnArity_stable hT) (T.affineBodyPositiveDomain hT q hq)
local notation "δ" => edgeDilation U hU (Prod.fst q)
local notation "L" => T.affineNormalizedHarmonicCollar hT p hp

set_option maxHeartbeats 1500000 in
theorem affineNormalizedHarmonicCollar_inner_gt_fifteen_eighths (e : Fin T.edges) :
    (15 / 8 : ℝ) * (finiteCoordinate D (L e).last - finiteCoordinate D (L e).first) < (L e).innerRadius := by
  let f := T.affineNormalizedBodyOutputMap hT (T.parent e) q hq
  let M := (R q.2 e.succ).output
  let W := (U).assembledWidth hU q.1 e.succ
  let W₀ := T.affineBodyBaseInputWidth hT p.2 e.succ
  have hBody : q.2 = p.2 := T.affineBodyCompressedParametersWith_body hT R p
  have hM : M = 2 * W₀ := by
    unfold M W₀
    rw [hBody]
    exact harmonicAffineEndRadii_output _ _
  have hW : W < (33 / 32 : ℝ) * W₀ := by
    unfold W
    rw [hBody]
    exact T.affineHarmonicCompressed_assembledWidth_lt hT p hp e.succ
  have hW₀ := T.affineBodyBaseInputWidth_pos hT p.2 e.succ
  have hI : (15 / 8 : ℝ) * W < M := by linarith only [hW,hW₀,hM]
  have hδ := edgeDilation_pos (U) hU q.1 (fun a ↦ (hq a).le) e (hq e)
  have hWidth :=
    (T.affineNormalizedBody_subtreeSpan hT q hq e.succ).trans
      (congrArg (fun a : ℝ ↦ a * W) (T.affineNormalizedBody_childScale hT q hq e))
  change (15 / 8 : ℝ) * (finiteCoordinate D (T.recoveryWidthIndex hT e.succ) -
    finiteCoordinate D (T.recoveryFirstIndex hT e.succ)) < f.scale * (δ e * M)
  rw [hWidth]
  calc
    (15 / 8 : ℝ) * ((f.scale * δ e) * W) = f.scale * (δ e * ((15 / 8 : ℝ) * W)) := by ring
    _ < _ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hI hδ) f.scale_pos

set_option maxHeartbeats 1800000 in
theorem affineNormalizedHarmonicCollar_exterior_ge_factor (c : ℝ) (hc : c ∈ Ico 1 3)
    (e : Fin T.edges) (j : Fin T.sewnArity) (hj : j ∉ Icc (L e).first (L e).last) :
    c * (L e).outerRadius ≤ ‖(finiteCoordinate D j : ℂ) - (finiteCoordinate D (L e).first : ℂ)‖ := by
  let f := T.affineNormalizedBodyOutputMap hT (T.parent e) q hq
  let ρ := (U).affineEdgeOuterRadius hU (R q.2) e
  let x := (T.recoveryExternalIndex hT).symm j
  let a : (U).KeptInput {i | q.1 i = 0} := ⟨x.val,by
    unfold keepsInput
    exact fun i _ h ↦ x.property ⟨i,h⟩⟩
  have hJ : T.recoveryExternalIndex hT x = j := (T.recoveryExternalIndex hT).apply_symm_apply j
  have hApart : ¬ Nonempty ((U).DownPath e.succ a.val.1) := by
    rintro ⟨P⟩
    have H := T.recoveryExternalIndex_mem_widthInterval hT e.succ x P.ofWithDomains
    rw [hJ] at H
    apply hj
    exact ⟨H.1,H.2⟩
  have hB : ∀ i, δ i * (R q.2 i.succ).output < (U).affineEdgeOuterRadius hU (R q.2) i :=
    T.affineBodyCompressedParametersWith_inner_lt_outer_actual hT R p hp
  have hRadii : R q.2 = fun v ↦ harmonicAffineEndRadii ((U).domain v) (hU.1 v) := by
    unfold affineHarmonicBodyEndRadii
    rfl
  rw [hRadii] at hB
  have hClear := (U).affineHarmonic_externalMark_ge_factor_outer hU c hc q hq hB e a hApart
  rw [← hRadii] at hClear
  let y := (D).puncture j.succ
  have hy : y ∈ closedDisc := sphere_subset_closedBall ((D).puncture_mem_discBoundary j.succ)
  have hy₀ : y ≠ (D).puncture 0 := fun h ↦ Fin.succ_ne_zero _ (polygonDomain_puncture_injective D h)
  have hDist := T.affineNormalizedBody_neckDistance hT q hq e hy hy₀
  have hRaw := T.affineNormalizedBodyGauge_external_raw_mark hT q hq x
  rw [hJ] at hRaw
  change (N).invFun y = _ at hRaw
  rw [hRaw] at hDist
  change ‖outputHalfPlaneCoordinate D ((D).puncture j.succ) - _‖ = _ at hDist
  rw [outputHalfPlaneCoordinate_finitePuncture] at hDist
  change c * (f.scale * ρ) ≤ ‖(finiteCoordinate D j : ℂ) -
    (finiteCoordinate D (T.recoveryFirstIndex hT e.succ) : ℂ)‖
  rw [hDist]
  calc
    c * (f.scale * ρ) = f.scale * (c * ρ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hClear f.scale_pos.le

/-- The complete child block of the actual normalized harmonic neck
has unit mask throughout its literal thin annulus. -/
theorem affineNormalizedHarmonicCollar_blockMask_eq_one (e : Fin T.edges) {y : ℂ}
    (hy : y ∈ (D).surface) (hc : (L e).contains y) :
    blockMask (finiteCoordinate D) (L e).blockInterval (outputHalfPlaneCoordinate D y) = 1 := by
  let B := (L e).blockInterval
  have hrad : 0 < B.radius (finiteCoordinate D) (outputHalfPlaneCoordinate D y) :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (outputHalfPlaneCoordinate_ne_mark D hy B.first))
  change (L e).innerRadius < B.radius (finiteCoordinate D) (outputHalfPlaneCoordinate D y) ∧
    B.radius (finiteCoordinate D) (outputHalfPlaneCoordinate D y) < (L e).outerRadius at hc
  apply blockMask_one (coordinate_strictMono D) hrad
  · have H := T.affineNormalizedHarmonicCollar_inner_gt_fifteen_eighths hT p hp e
    change (15 / 8 : ℝ) * B.width (finiteCoordinate D) < (L e).innerRadius at H
    linarith only [H,hc.1]
  · intro j hj
    have H := T.affineNormalizedHarmonicCollar_exterior_ge_factor hT p hp
      (9 / 4) (by constructor <;> norm_num) e j (ConsecutiveMarkBlock.neighbor_outside hj)
    rw [← ofReal_sub,norm_real,Real.norm_eq_abs] at H
    have hFirst : B.first = (L e).first := by
      simp [B,NormalizedThinCollar.blockInterval,ConsecutiveMarkBlock.first]
    rw [hFirst]
    linarith only [H,hc.2]

end DomainTree

end JainFirst.NativeInterface.V2
