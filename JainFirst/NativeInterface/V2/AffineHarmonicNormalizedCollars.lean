module

public import JainFirst.NativeInterface.V2.AffineNormalizedSubtreeGeometry
public import JainFirst.NativeInterface.V2.AffineHarmonicExternalClearance
public import JainFirst.NativeInterface.V2.AffineCollarBlockSeparation
public import JainFirst.Floer.AffineHarmonicBodyParameters
public import JainFirst.Floer.AffineCenteredCutFamily
import all JainFirst.NativeInterface.V2.AffineHarmonicExternalClearance
import all JainFirst.NativeInterface.V2.AffineHarmonicCollarMargins
import all JainFirst.NativeInterface.V2.AffineNormalizedSubtreeGeometry
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.AffineRecoveryIntervals
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.Floer.AffineBodyCompressionWithRadii
import all JainFirst.Floer.AffineHarmonicBodyParameters
import all JainFirst.Floer.AffineCenteredEndZones
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.Floer.AffineCenteredCutFamily
import all JainFirst.Floer.AffineTreeCenteredMargins
import all JainFirst.Floer.V4.RelativeRescaling
import all JainFirst.NativeInterface.Coherence

/-! The harmonic collar inequalities expressed in one normalized
parent frame, with the complete ordered child marking interval. -/

open Complex Function Metric Set

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.V4 MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

theorem outputHalfPlaneCoordinate_finitePuncture {n : ℕ} (d : Domain n) (j : Fin n) :
    outputHalfPlaneCoordinate d (d.puncture j.succ) = (finiteCoordinate d j : ℂ) := by
  unfold outputHalfPlaneCoordinate
  rw [outputFrame_input]
  change inverseCayley (cayley (finiteCoordinate d j : ℂ)) = _
  exact inverseCayley_cayley (by simp)

/-- The interval and radii read in the common normalized parent frame. -/
structure NormalizedThinCollar {n : ℕ} (D : Domain n) where
  first : Fin n
  last : Fin n
  ordered : first < last
  innerRadius : ℝ
  outerRadius : ℝ
  span_lt : finiteCoordinate D last - finiteCoordinate D first < outerRadius / 4
  inner_gt : (3 / 2 : ℝ) * (finiteCoordinate D last - finiteCoordinate D first) < innerRadius
  exterior (j : Fin n) (hj : j ∉ Icc first last) :
    2 * outerRadius ≤ ‖(finiteCoordinate D j : ℂ) - (finiteCoordinate D first : ℂ)‖

namespace NormalizedThinCollar

variable {n : ℕ} {D : Domain n} (C : NormalizedThinCollar D)

private def mark (D : Domain n) (j : Fin n) : ℂ := finiteCoordinate D j

private theorem mark_injective (D : Domain n) : Function.Injective (mark D) :=
  Complex.ofReal_injective.comp (coordinate_strictMono D).injective

private def block : Set ℂ := mark D '' Icc C.first C.last

/-- The thin annulus with the actual normal-form radii. -/
@[expose] def contains (y : ℂ) : Prop :=
  let r := ‖outputHalfPlaneCoordinate D y - (finiteCoordinate D C.first : ℂ)‖
  C.innerRadius < r ∧ r < C.outerRadius

private theorem block_diameter :
    ∀ x ∈ C.block, ∀ y ∈ C.block,
      dist x y ≤ finiteCoordinate D C.last - finiteCoordinate D C.first := by
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  have hIL := (coordinate_strictMono D).monotone hi.1
  have hIR := (coordinate_strictMono D).monotone hi.2
  have hJL := (coordinate_strictMono D).monotone hj.1
  have hJR := (coordinate_strictMono D).monotone hj.2
  unfold mark
  rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.2 ⟨by linarith only [hIL,hJR],by linarith only [hIR,hJL]⟩

private theorem block_exterior :
    ∀ x ∈ range (mark D) \ C.block, 2 * C.outerRadius ≤ dist x (mark D C.first) := by
  rintro _ ⟨⟨i,rfl⟩,hi⟩
  simpa only [dist_eq_norm,mark] using C.exterior i (fun h ↦ hi ⟨i,h,rfl⟩)

/-- Intersecting thin annuli have exactly the same two ordered endpoints
in the normalized parent. -/
theorem endpoints_eq_of_contains (C' : NormalizedThinCollar D) {y : ℂ}
    (h : C.contains y) (h' : C'.contains y) : C.first = C'.first ∧ C.last = C'.last := by
  have hi : C.first ∈ Icc C.first C.last := ⟨le_rfl,C.ordered.le⟩
  have hj : C'.first ∈ Icc C'.first C'.last := ⟨le_rfl,C'.ordered.le⟩
  have huv : C.innerRadius < dist (outputHalfPlaneCoordinate D y) (mark D C.first) ∧
      dist (outputHalfPlaneCoordinate D y) (mark D C.first) < C.outerRadius := by
    simpa only [dist_eq_norm,mark,contains] using h
  have hvu : C'.innerRadius < dist (outputHalfPlaneCoordinate D y) (mark D C'.first) ∧
      dist (outputHalfPlaneCoordinate D y) (mark D C'.first) < C'.outerRadius := by
    simpa only [dist_eq_norm,mark,contains] using h'
  have hEq : C.block = C'.block :=
    affineCollarBlock_eq_of_common_thin
      (image_subset_range _ _) (image_subset_range _ _) ⟨C.first,hi,rfl⟩ ⟨C'.first,hj,rfl⟩
      C.block_diameter C'.block_diameter C.block_exterior C'.block_exterior
      C.span_lt C'.span_lt C.inner_gt C'.inner_gt huv hvu
  have hI : Icc C.first C.last = Icc C'.first C'.last := by
    have H := congrArg (fun s ↦ (mark D) ⁻¹' s) hEq
    simpa only [block,preimage_image_eq _ (mark_injective D)] using H
  have hfi : C.first ∈ Icc C'.first C'.last := hI ▸ hi
  have hfj : C'.first ∈ Icc C.first C.last := hI.symm ▸ hj
  have hli : C.last ∈ Icc C'.first C'.last := hI ▸ (show C.last ∈ Icc C.first C.last from ⟨C.ordered.le,le_rfl⟩)
  have hlj : C'.last ∈ Icc C.first C.last := hI.symm ▸
    (show C'.last ∈ Icc C'.first C'.last from ⟨C'.ordered.le,le_rfl⟩)
  exact ⟨le_antisymm hfj.1 hfi.1,le_antisymm hli.2 hlj.2⟩

end NormalizedThinCollar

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

set_option maxHeartbeats 2200000 in
/-- The normalized collar is constructed from the exact moving harmonic
bodies and the actual compressed sewing parameter. -/
def affineNormalizedHarmonicCollar (e : Fin T.edges) : NormalizedThinCollar D := by
  let f := T.affineNormalizedBodyOutputMap hT (T.parent e) q hq
  let ρ := (U).affineEdgeOuterRadius hU (R q.2) e
  let M := (R q.2 e.succ).output
  let W := (U).assembledWidth hU q.1 e.succ
  have hBody : q.2 = p.2 := T.affineBodyCompressedParametersWith_body hT R p
  have hSpan : δ e * W < ρ / 4 := by
    unfold W ρ
    rw [hBody]
    exact T.affineHarmonicCompressed_childSpan_lt_quarter_outer hT p hp e
  have hInner : (3 / 2 : ℝ) * (δ e * W) < δ e * M := by
    unfold W M
    rw [hBody]
    exact T.affineHarmonicCompressed_inner_gt_three_halves_span hT p hp e
  have hWidth :=
    (T.affineNormalizedBody_subtreeSpan hT q hq e.succ).trans
      (congrArg (fun a : ℝ ↦ a * W) (T.affineNormalizedBody_childScale hT q hq e))
  refine {
    first := T.recoveryFirstIndex hT e.succ
    last := T.recoveryWidthIndex hT e.succ
    ordered := T.recoveryFirstIndex_lt_width hT e.succ
    innerRadius := f.scale * (δ e * M)
    outerRadius := f.scale * ρ
    span_lt := ?_
    inner_gt := ?_
    exterior := ?_ }
  · rw [hWidth]
    calc
      (f.scale * δ e) * W = f.scale * (δ e * W) := mul_assoc _ _ _
      _ < f.scale * (ρ / 4) := mul_lt_mul_of_pos_left hSpan f.scale_pos
      _ = (f.scale * ρ) / 4 := by ring
  · rw [hWidth]
    calc
      (3 / 2 : ℝ) * ((f.scale * δ e) * W) = f.scale * ((3 / 2 : ℝ) * (δ e * W)) := by ring
      _ < f.scale * (δ e * M) := mul_lt_mul_of_pos_left hInner f.scale_pos
  · intro j hj
    let x := (T.recoveryExternalIndex hT).symm j
    let a : (U).KeptInput {i | q.1 i = 0} := ⟨x.val,by
      unfold keepsInput
      exact fun i _ h ↦ x.property ⟨i,h⟩⟩
    have hJ : T.recoveryExternalIndex hT x = j := (T.recoveryExternalIndex hT).apply_symm_apply j
    have hApart : ¬ Nonempty ((U).DownPath e.succ a.val.1) := by
      rintro ⟨P⟩
      have H := T.recoveryExternalIndex_mem_widthInterval hT e.succ x (P.ofWithDomains)
      rw [hJ] at H
      apply hj
      exact ⟨H.1,H.2⟩
    have hB : ∀ i, δ i * (R q.2 i.succ).output < (U).affineEdgeOuterRadius hU (R q.2) i :=
      T.affineBodyCompressedParametersWith_inner_lt_outer_actual hT R p hp
    have hRadii : R q.2 = fun v ↦ harmonicAffineEndRadii ((U).domain v) (hU.1 v) := by
      unfold affineHarmonicBodyEndRadii
      rfl
    rw [hRadii] at hB
    have hClear := (U).affineHarmonic_externalMark_ge_two_outer hU q hq hB e a hApart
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
    rw [hDist]
    calc
      2 * (f.scale * ρ) = f.scale * (2 * ρ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hClear f.scale_pos.le

theorem affineNormalizedHarmonicCollar_first (e : Fin T.edges) :
    (T.affineNormalizedHarmonicCollar hT p hp e).first = T.recoveryFirstIndex hT e.succ := by
  unfold affineNormalizedHarmonicCollar
  rfl

theorem affineNormalizedHarmonicCollar_last (e : Fin T.edges) :
    (T.affineNormalizedHarmonicCollar hT p hp e).last = T.recoveryWidthIndex hT e.succ := by
  unfold affineNormalizedHarmonicCollar
  rfl

set_option maxHeartbeats 1700000 in
/-- This normalized annulus represents exactly the raw overlap between
an outer centered collar and the exterior of its inner collar. -/
theorem affineNormalizedHarmonicCollar_contains_iff (e : Fin T.edges) {y : ℂ}
    (hy : y ∈ (D).surface) :
    (T.affineNormalizedHarmonicCollar hT p hp e).contains y ↔
      (N).invFun y ∈ (U).affineCenteredOuterCollar hU (R q.2) q hq e ∧
        (N).invFun y ∉ (U).affineCenteredInnerCollar hU (R q.2) q hq e := by
  let K := T.affineBodyPositiveDomain hT q hq
  let f := T.affineNormalizedBodyOutputMap hT (T.parent e) q hq
  have hy' : y ≠ (D).puncture 0 := fun he ↦ hy.2 ⟨0,he.symm⟩
  have hDist := T.affineNormalizedBody_neckDistance hT q hq e hy.1 hy'
  have hN : y ∈ (stableNormalizedDomain (T.sewnArity_stable hT) K).val.surface := by
    rw [← affineNormalizedBodyParent_positive T hT q hq]
    exact hy
  have hRawK : (N).invFun y ∈ K.surface :=
    (stableNormalizedDomain (T.sewnArity_stable hT) K).val.mapsTo_surface_of_punctures
      (N).symm (stableNormalizer_inv_puncture _ K) hN
  have hRaw : (N).invFun y ∈ ((U).affineParentDomain hU q hq).surface :=
    (T.affineBodyPositiveDomain_surface hT q hq) ▸ hRawK
  change f.scale * (δ e * (R q.2 e.succ).output) <
      ‖outputHalfPlaneCoordinate D y - (finiteCoordinate D (T.recoveryFirstIndex hT e.succ) : ℂ)‖ ∧
      ‖outputHalfPlaneCoordinate D y - (finiteCoordinate D (T.recoveryFirstIndex hT e.succ) : ℂ)‖ <
        f.scale * (U).affineEdgeOuterRadius hU (R q.2) e ↔ _
  rw [hDist]
  constructor
  · rintro ⟨hi,ho⟩
    refine ⟨⟨hRaw,lt_of_mul_lt_mul_left ho f.scale_pos.le⟩,?_⟩
    intro h
    exact (lt_of_mul_lt_mul_left hi f.scale_pos.le).not_ge h.2
  · rintro ⟨ho,hi⟩
    exact ⟨mul_lt_mul_of_pos_left (lt_of_not_ge (fun ha ↦ hi ⟨hRaw,ha⟩)) f.scale_pos,
      mul_lt_mul_of_pos_left ho.2 f.scale_pos⟩

end DomainTree

end JainFirst.NativeInterface.V2
