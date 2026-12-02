module

public import JainFirst.Pairwise.TrineGlobalStrips
public import JainFirst.Pairwise.TrineLocalStripLift
public import JainFirst.Pairwise.TrineArcFibre
public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
import JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# A native spatial strip tube around each explicit trine arc

One real angular branch contains the whole compactified semicircle. Its
two boundary subspaces stay fixed in the translated fibre coordinates.
The sphere-valued tube is the actual branch chart on that translation.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology ZeroAtInfty

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "IS" => 𝓘(ℝ, Space)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

/-- The extra domain conditions where the global perturbation reads as the
balanced circle model. -/
private def arcGuard : Opens ambientDomain :=
  ⟨{z | ambientMap z ∈ globalTube ∧ |sphereCoordinate 2 (ambientMap z).1| < 1 / 2}, by
    have hc : Continuous (fun z : ambientDomain ↦ sphereCoordinate 2 (ambientMap z).1) :=
      (contMDiff_sphereCoordinate 2).continuous.comp contMDiff_ambientMap.continuous.fst
    exact (globalTube.isOpen.preimage contMDiff_ambientMap.continuous).inter
      (isOpen_lt hc.abs continuous_const)⟩

private def arcPairChart (negative : Bool) :
    PartialDiffeomorph IS I₃ ambientDomain TrineProduct ∞ :=
  (pairChart (arcLo negative) (arcHi negative) (arcLength negative)).restrOpen arcGuard
    arcGuard.isOpen

private def arcDomainInclusion : PartialDiffeomorph IS IS ambientDomain Space ∞ :=
  PartialDiffeomorph.subtypeVal IS ∞ ambientDomain ⟨axisPoint 0⟩

/-- The actual global circle map in a fixed real angular branch containing the arc. -/
def trineArcChart (other negative : Bool) : PartialDiffeomorph IS I₃ Space TrineProduct ∞ :=
  (arcDomainInclusion.symm.trans (arcPairChart negative)).trans (modelSwap other).toPartialDiffeomorph

theorem trineArcChart_source_iff (other negative : Bool) (x : Space) :
    x ∈ (trineArcChart other negative).source ↔
      ∃ z : ambientDomain, (z : Space) = x ∧
        z ∈ pairSource (arcLo negative) (arcHi negative) (arcLength negative) ∧
        ambientMap z ∈ globalTube ∧ |sphereCoordinate 2 (ambientMap z).1| < 1 / 2 := by
  have htarget : arcDomainInclusion.target = (ambientDomain : Set Space) :=
    PartialDiffeomorph.subtypeVal_target _ _
  have hswap : (modelSwap other).toPartialDiffeomorph.source = univ := rfl
  have hs : (trineArcChart other negative).source =
      (ambientDomain : Set Space) ∩ arcDomainInclusion.symm ⁻¹' (arcPairChart negative).source := by
    rw [trineArcChart, PartialDiffeomorph.trans_source, hswap, preimage_univ,
      inter_univ, PartialDiffeomorph.trans_source]
    change arcDomainInclusion.target ∩ _ = _
    rw [htarget]
  rw [hs]
  constructor
  · intro hx
    let z : ambientDomain := ⟨x, hx.1⟩
    have hz : arcDomainInclusion.symm x = z :=
      PartialDiffeomorph.subtypeVal_symm_apply _ _ hx.1
    have hz' : z ∈ (arcPairChart negative).source := hz ▸ hx.2
    rw [arcPairChart, PartialDiffeomorph.restrOpen_source] at hz'
    exact ⟨z, rfl, hz'⟩
  · rintro ⟨z, rfl, hz, hg⟩
    refine ⟨z.property, ?_⟩
    change arcDomainInclusion.symm (z : Space) ∈ (arcPairChart negative).source
    rw [show arcDomainInclusion.symm (z : Space) = z from
      PartialDiffeomorph.subtypeVal_symm_apply_coe _ _ z,
      arcPairChart, PartialDiffeomorph.restrOpen_source]
    exact ⟨hz, hg⟩

/-- Inclusion into the ambient open domain at a point of the real chart source. -/
def trineArcChartReadback (other negative : Bool) (x : Space)
    (hx : x ∈ (trineArcChart other negative).source) : ambientDomain :=
  ⟨x, ((trineArcChart_source_iff other negative x).1 hx).choose_spec.1 ▸
    ((trineArcChart_source_iff other negative x).1 hx).choose.property⟩

@[simp] theorem trineArcChartReadback_coe (other negative : Bool) (x : Space)
    (hx : x ∈ (trineArcChart other negative).source) :
    (trineArcChartReadback other negative x hx : Space) = x := by
  unfold trineArcChartReadback
  rfl

theorem trineArcChart_readback_spec (other negative : Bool) (x : Space)
    (hx : x ∈ (trineArcChart other negative).source) :
    let z := trineArcChartReadback other negative x hx
    z ∈ pairDomain ∧ ambientMap z ∈ globalTube ∧ |sphereCoordinate 2 (ambientMap z).1| < 1 / 2 := by
  obtain ⟨z, hxz, hz, hg⟩ := (trineArcChart_source_iff other negative x).1 hx
  have he : z = trineArcChartReadback other negative x hx := Subtype.ext hxz
  change z ∈ (pairChart (arcLo negative) (arcHi negative) (arcLength negative)).source at hz
  rw [pairChart, PartialDiffeomorph.restrOpen_source] at hz
  exact he ▸ ⟨hz.2, hg⟩

/-- The lifted chart has exactly the circle map as its forward map on the ambient domain. -/
theorem trineArcChart_apply_coe (other negative : Bool) (z : ambientDomain) :
    trineArcChart other negative (z : Space) = circleMap other z := by
  unfold trineArcChart
  simp only [PartialDiffeomorph.coe_trans, Function.comp_apply,
    show arcDomainInclusion.symm (z : Space) = z from
      PartialDiffeomorph.subtypeVal_symm_apply_coe _ _ z, arcPairChart,
    PartialDiffeomorph.coe_restrOpen, pairChart_apply]
  exact modelSwap_ambientMap other z

theorem trineArcChart_mfderiv_coe (other negative : Bool) (z : ambientDomain) :
    (mfderiv IS I₃ (trineArcChart other negative) (z : Space) :
      Space →L[ℝ] TangentSpace I₃ (circleMap other z)) =
      mfderiv IS I₃ (circleMap other) z := by
  have hMap : (trineArcChart other negative : Space → TrineProduct) ∘
      (Subtype.val : ambientDomain → Space) = circleMap other :=
    funext (trineArcChart_apply_coe other negative)
  apply ContinuousLinearMap.ext
  intro v
  have h := (Manifold.mfderiv_comp_subtype_val_apply (f := trineArcChart other negative)
    (x := z) v (I := I₃) (J := IS)).symm
  rw [hMap] at h
  exact h

/-- The actual derivative equivalence of the circle chart. -/
def trineArcChartDerivative (other negative : Bool) (x : Space)
    (hx : x ∈ (trineArcChart other negative).source) :
    Space ≃L[ℝ] TangentSpace I₃ (trineArcChart other negative x) :=
  ((trineArcChart other negative).isLocalDiffeomorphAt IS I₃ ∞ hx).mfderivToContinuousLinearEquiv
    (by simp)

theorem trineArcChartDerivative_eq_mfderiv (other negative : Bool) (x : Space)
    (hx : x ∈ (trineArcChart other negative).source) :
    (trineArcChartDerivative other negative x hx).toContinuousLinearMap =
      mfderiv IS I₃ (trineArcChart other negative) x :=
  ((trineArcChart other negative).isLocalDiffeomorphAt IS I₃ ∞ hx).mfderivToContinuousLinearEquiv_coe
    (by simp)

/-- The compactified arc reference in the actual six real coordinates. -/
def trineArcReference (negative : Bool) (ε : ℝ) (hε : 0 < ε) : C(Square, Space) :=
  ⟨fun z ↦ (globalArcSource negative ε hε z : Space),
    continuous_subtype_val.comp (globalArcSource negative ε hε).continuous⟩

theorem trineArcReference_finite (negative : Bool) (ε : ℝ) (hε : 0 < ε) (w : Point) :
    trineArcReference negative ε hε (stripParameter w.1, chordParameter w.2) =
      ((arcAngle negative ε w.1, 0), ((0, 0), (0, 0))) :=
  nativeArcSource_finite negative ε hε w

theorem contDiff_trineArcReference_finite (negative : Bool) (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (fun w : Point ↦
      trineArcReference negative ε hε (stripParameter w.1, chordParameter w.2)) :=
  contMDiff_iff_contDiff.mp (contMDiff_subtype_val.comp (globalArcSource_smooth negative ε hε))

/-- The closed lifted semicircle covered by the fixed real branch. -/
def trineArcAngleInterval (negative : Bool) : Set ℝ :=
  if negative then Icc (-Real.pi) 0 else Icc 0 Real.pi

theorem isCompact_trineArcAngleInterval (negative : Bool) :
    IsCompact (trineArcAngleInterval negative) := by
  cases negative <;> exact isCompact_Icc

theorem flatArc_angle_mem_trineArcAngleInterval (negative : Bool) (ε : ℝ) (hε : 0 < ε)
    (q : Square) : (flatArc negative ε hε q).1 ∈ trineArcAngleInterval negative := by
  cases negative
  · exact positiveCompactifiedAngle_mem ε hε q
  · exact negativeCompactifiedAngle_mem ε hε q

theorem trineArcReference_axis (negative : Bool) (ε : ℝ) (hε : 0 < ε) (q : Square) :
    trineArcReference negative ε hε q = trineArcAxis (flatArc negative ε hε q).1 := by
  change (globalArcSource negative ε hε q : Space) = _
  rw [globalArcSource_axis, axisPoint_coe, trineArcAxis]

theorem trineArcAxis_mem_chart (other negative : Bool) {q : ℝ}
    (hq : q ∈ trineArcAngleInterval negative) :
    trineArcAxis q ∈ (trineArcChart other negative).source := by
  have hq' : q ∈ Ioo (arcLo negative) (arcHi negative) := by
    cases negative
    · change q ∈ Icc 0 Real.pi at hq
      change q ∈ Ioo (-Real.pi / 4) (5 * Real.pi / 4)
      constructor <;> linarith [hq.1, hq.2, Real.pi_pos]
    · change q ∈ Icc (-Real.pi) 0 at hq
      change q ∈ Ioo (-5 * Real.pi / 4) (Real.pi / 4)
      constructor <;> linarith [hq.1, hq.2, Real.pi_pos]
  exact (trineArcChart_source_iff other negative _).2
    ⟨axisPoint q, rfl, axisPoint_mem_pairSource _ _ _ _ hq',
      axisPoint_mem_globalTube q, axisPoint_firstHeight q⟩

private theorem exists_trineArcRadius (other negative : Bool) :
    ∃ r : ℝ, 0 < r ∧ ∀ q ∈ trineArcAngleInterval negative,
      ∀ v ∈ closedBall (0 : TrineArcFibre) r,
        trineArcAxis q + trineArcCoordinates v ∈ (trineArcChart other negative).source := by
  let f (z : ℝ × TrineArcFibre) := trineArcAxis z.1 + trineArcCoordinates z.2
  have hAxis : Continuous trineArcAxis := by
    change Continuous (fun q : ℝ ↦ (((q, 0), ((0, 0), (0, 0))) : Space))
    fun_prop
  have hc : Continuous f :=
    (hAxis.comp continuous_fst).add (trineArcCoordinates.continuous.comp continuous_snd)
  have hopen : IsOpen (f ⁻¹' (trineArcChart other negative).source) :=
    (trineArcChart other negative).open_source.preimage hc
  have hZero : trineArcAngleInterval negative ×ˢ ({0} : Set TrineArcFibre) ⊆
      f ⁻¹' (trineArcChart other negative).source := by
    rintro ⟨q, v⟩ ⟨hq, hv⟩
    change v = 0 at hv
    subst v
    change trineArcAxis q + trineArcCoordinates 0 ∈ (trineArcChart other negative).source
    rw [map_zero, add_zero]
    exact trineArcAxis_mem_chart other negative hq
  obtain ⟨U, V, _, hV, hKU, h0V, hUV⟩ :=
    generalized_tube_lemma (isCompact_trineArcAngleInterval negative) isCompact_singleton hopen hZero
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV 0 (h0V (mem_singleton 0))
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro q hq v hv
  have hp : (q, v) ∈ U ×ˢ V :=
    ⟨hKU hq, hball (closedBall_subset_ball (half_lt_self hr) hv)⟩
  exact hUV hp

/-- A positive radius working along the whole compactified arc, independently of
the speed, strip location and Sobolev weight. The closed ball fits in the chart. -/
def trineArcRadius (other negative : Bool) : ℝ :=
  (exists_trineArcRadius other negative).choose

theorem trineArcRadius_pos (other negative : Bool) : 0 < trineArcRadius other negative :=
  (exists_trineArcRadius other negative).choose_spec.1

theorem trineArcAxis_add_mem_chart (other negative : Bool) {q : ℝ}
    (hq : q ∈ trineArcAngleInterval negative) {v : TrineArcFibre}
    (hv : v ∈ closedBall (0 : TrineArcFibre) (trineArcRadius other negative)) :
    trineArcAxis q + trineArcCoordinates v ∈ (trineArcChart other negative).source :=
  (exists_trineArcRadius other negative).choose_spec.2 q hq v hv

section Tube

variable (other negative : Bool) (ε : ℝ) (hε : 0 < ε)

/-- The literal translated position over the compactified strip. -/
def trineArcTranslation (q : Square) (v : TrineArcFibre) : Space :=
  trineArcReference negative ε hε q + trineArcCoordinates v

theorem trineArcTranslation_mem_chart (q : Square) {v : TrineArcFibre}
    (hv : v ∈ closedBall (0 : TrineArcFibre) (trineArcRadius other negative)) :
    trineArcTranslation negative ε hε q v ∈ (trineArcChart other negative).source := by
  rw [trineArcTranslation, trineArcReference_axis]
  exact trineArcAxis_add_mem_chart other negative
    (flatArc_angle_mem_trineArcAngleInterval negative ε hε q) hv

/-- The actual translated fibre derivative at a point in the fixed angular branch. -/
def trineArcFibreDerivative (x : Space)
    (hx : x ∈ (trineArcChart other negative).source) :
    TrineArcFibre ≃L[ℝ] TangentSpace I₃ (trineArcChart other negative x) :=
  trineArcCoordinates.trans (trineArcChartDerivative other negative x hx)

theorem trineArcFibreDerivative_eq_mfderiv (q : Square) (v : TrineArcFibre)
    (hx : trineArcTranslation negative ε hε q v ∈ (trineArcChart other negative).source) :
    (trineArcFibreDerivative other negative _ hx).toContinuousLinearMap =
      mfderiv 𝓘(ℝ, TrineArcFibre) I₃
        (fun a ↦ trineArcChart other negative (trineArcTranslation negative ε hε q a)) v := by
  let F : TrineArcFibre → Space := trineArcTranslation negative ε hε q
  have hF : HasFDerivAt F trineArcCoordinates.toContinuousLinearMap v :=
    (trineArcCoordinates.toContinuousLinearMap.hasFDerivAt).const_add _
  have hφ : MDifferentiableAt IS I₃ (trineArcChart other negative) (F v) := by
    let C := trineArcChart other negative
    have hc := (C.contMDiffOn (F v) hx).contMDiffAt (C.open_source.mem_nhds hx)
    exact hc.mdifferentiableAt (by simp)
  have hF' : MDifferentiableAt 𝓘(ℝ, TrineArcFibre) IS F v := hF.differentiableAt.mdifferentiableAt
  have hcomp := mfderiv_comp v hφ hF'
  change _ = mfderiv 𝓘(ℝ, TrineArcFibre) I₃
    ((trineArcChart other negative : Space → TrineProduct) ∘ F) v
  rw [hcomp, mfderiv_eq_fderiv, hF.fderiv]
  apply ContinuousLinearMap.ext
  intro a
  change trineArcChartDerivative other negative (F v) hx (trineArcCoordinates a) =
    mfderiv IS I₃ (trineArcChart other negative) (F v) (trineArcCoordinates a)
  exact DFunLike.congr_fun (trineArcChartDerivative_eq_mfderiv other negative (F v) hx)
    (trineArcCoordinates a)

/-- Compactified sphere-valued tube in the fixed real chart. -/
def trineArcCompactTube (p : Square × TrineArcFibre) : TrineProduct :=
  trineArcChart other negative (trineArcTranslation negative ε hε p.1 p.2)

/-- Finite strip readout of the compactified tube. -/
def trineArcTube (p : Point × TrineArcFibre) : TrineProduct :=
  trineArcCompactTube other negative ε hε ((stripParameter p.1.1, chordParameter p.1.2), p.2)

private theorem continuousOn_trineArcCompactTube :
    ContinuousOn (trineArcCompactTube other negative ε hε)
      (univ ×ˢ ball (0 : TrineArcFibre) (trineArcRadius other negative)) := by
  have ht : Continuous (fun p : Square × TrineArcFibre ↦ trineArcTranslation negative ε hε p.1 p.2) :=
    ((trineArcReference negative ε hε).continuous.comp continuous_fst).add
      (trineArcCoordinates.continuous.comp continuous_snd)
  exact (trineArcChart other negative).contMDiffOn.continuousOn.comp ht.continuousOn
    (fun p hp ↦ trineArcTranslation_mem_chart other negative ε hε p.1 (ball_subset_closedBall hp.2))

private theorem contMDiffOn_trineArcTube :
    ContMDiffOn 𝓘(ℝ, Point × TrineArcFibre) I₃ ∞ (trineArcTube other negative ε hε)
      (closedStrip ×ˢ ball (0 : TrineArcFibre) (trineArcRadius other negative)) := by
  have ht : ContDiff ℝ ∞ (fun p : Point × TrineArcFibre ↦
      trineArcTranslation negative ε hε (stripParameter p.1.1, chordParameter p.1.2) p.2) :=
    ((contDiff_trineArcReference_finite negative ε hε).comp contDiff_fst).add
      (trineArcCoordinates.contDiff.comp contDiff_snd)
  exact (trineArcChart other negative).contMDiffOn.comp ht.contDiffOn.contMDiffOn
    (fun p hp ↦ trineArcTranslation_mem_chart other negative ε hε
      (stripParameter p.1.1, chordParameter p.1.2) (ball_subset_closedBall hp.2))

private theorem trineArcTube_injective (w : Point) :
    InjOn (fun v ↦ trineArcTube other negative ε hε (w, v))
      (ball (0 : TrineArcFibre) (trineArcRadius other negative)) := by
  intro v hv u hu he
  let q : Square := (stripParameter w.1, chordParameter w.2)
  have hSource (a : TrineArcFibre)
      (ha : a ∈ ball (0 : TrineArcFibre) (trineArcRadius other negative)) :=
    trineArcTranslation_mem_chart other negative ε hε q (ball_subset_closedBall ha)
  have h := (trineArcChart other negative).toPartialEquiv.injOn (hSource v hv) (hSource u hu) he
  exact trineArcCoordinates.injective (add_left_cancel h)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (δ : ℝ) (hδ : 0 ≤ δ)

/-- The native tube about the explicit global arc, on its actual weighted
Sobolev completion. -/
def trineArcSpatialStripTube : SpatialStripTube I₃ (M := TrineProduct) δ trineArcPlanes := by
  let R := exists_growingStrip_vanishingRepresentative δ hδ trineArcPlanes
  refine
    { value := R.choose
      value_smooth := R.choose_spec.1
      radius := trineArcRadius other negative
      radius_pos := trineArcRadius_pos other negative
      tube := trineArcTube other negative ε hε
      compactTube := trineArcCompactTube other negative ε hε
      compactTube_continuous := continuousOn_trineArcCompactTube other negative ε hε
      compactTube_pullback := fun _ _ ↦ rfl
      tube_smooth := contMDiffOn_trineArcTube other negative ε hε
      tube_injective := trineArcTube_injective other negative ε hε
      tube_frame := fun w v hv ↦ (trineArcFibreDerivative other negative _
        (trineArcTranslation_mem_chart other negative ε hε
          (stripParameter w.1, chordParameter w.2) (ball_subset_closedBall hv))).symm
      tube_frame_symm := fun w v hv a ↦ ?_ }
  exact DFunLike.congr_fun
    (trineArcFibreDerivative_eq_mfderiv other negative ε hε
      (stripParameter w.1, chordParameter w.2) v
      (trineArcTranslation_mem_chart other negative ε hε
        (stripParameter w.1, chordParameter w.2) (ball_subset_closedBall hv))) a

local notation "T" => trineArcSpatialStripTube other negative ε hε δ hδ

theorem trineArcSpatialStripTube_radius :
    (T).radius = trineArcRadius other negative := by
  unfold trineArcSpatialStripTube
  rfl

theorem trineArcSpatialStripTube_tube_apply (w : Point) (v : TrineArcFibre) :
    (T).tube (w, v) =
      trineArcChart other negative (trineArcTranslation negative ε hε
        (stripParameter w.1, chordParameter w.2) v) := by
  unfold trineArcSpatialStripTube trineArcTube trineArcCompactTube
  rfl

theorem trineArcSpatialStripTube_compactTube_apply (q : Square) (v : TrineArcFibre) :
    (T).compactTube (q, v) =
      trineArcChart other negative (trineArcTranslation negative ε hε q v) := by
  unfold trineArcSpatialStripTube trineArcCompactTube
  rfl

theorem trineArcSpatialStripTube_tube_frame (w : Point) (v : TrineArcFibre)
    (hv : v ∈ ball (0 : TrineArcFibre) (T).radius) :
    ((T).tube_frame w v hv : TrineArcFibre ≃L[ℝ] TrineArcFibre) =
      (trineArcFibreDerivative other negative
        (trineArcTranslation negative ε hε (stripParameter w.1, chordParameter w.2) v)
        (trineArcTranslation_mem_chart other negative ε hε
          (stripParameter w.1, chordParameter w.2)
          (ball_subset_closedBall (trineArcSpatialStripTube_radius other negative ε hε δ hδ ▸ hv)))).symm := by
  unfold trineArcSpatialStripTube
  rfl

theorem trineArcSpatialStripTube_map_zero :
    (T).map 0 = (globalArcStrip other negative ε hε).map := by
  apply ContinuousMap.ext
  intro q
  rw [SpatialStripTube.map_zero, trineArcSpatialStripTube_compactTube_apply,
    trineArcTranslation, map_zero, add_zero]
  exact trineArcChart_apply_coe other negative (globalArcSource negative ε hε q)

theorem trineArcSpatialStripTube_value_mem_planes
    (b : StripW1p δ trineArcPlanes 4) (side : Bool) (s : ℝ) :
    (T).value b ⟨(s, if side then 1 else 0), by cases side <;> simp [closedStrip]⟩ ∈
      trineArcPlanes side s :=
  (exists_growingStrip_vanishingRepresentative δ hδ trineArcPlanes).choose_spec.2 b side s

/-- The actual strip map of every smooth realized section in the tube core. -/
theorem trineArcSpatialStripTube_core_formula
    {b : StripW1p δ trineArcPlanes 4} (hb : b ∈ (T).core) (ξ : Point → TrineArcFibre)
    (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hjet : (b.val : Point → TrineArcFibre × TrineArcFibre × TrineArcFibre) =ᵐ[
      volume.restrict openStrip] stripJet δ ξ)
    {w : Point} (hw : w ∈ closedStrip) :
    stripMap ((T).map b) w = trineArcChart other negative
      (trineArcTranslation negative ε hε (stripParameter w.1, chordParameter w.2) (ξ w)) := by
  rw [(T).stripMap_eq_tube ((T).core_subset_region hb) hw,
    (T).value_smooth ξ b hξ hjet ⟨w, hw⟩, trineArcSpatialStripTube_tube_apply]

theorem trineArcSpatialStripTube_tube_mem_stripLabels_iff
    (side : Bool) (s : ℝ) {v : TrineArcFibre} (hv : v ∈ ball (0 : TrineArcFibre) (T).radius) :
    (T).tube ((s, if side then 1 else 0), v) ∈ stripLabels globalTrine globalEquators side ↔
      v ∈ trineArcPlanes side s := by
  let w : Point := (s, if side then 1 else 0)
  let q : Square := (stripParameter w.1, chordParameter w.2)
  let x := trineArcTranslation negative ε hε q v
  have hx : x ∈ (trineArcChart other negative).source :=
    trineArcTranslation_mem_chart other negative ε hε q (ball_subset_closedBall hv)
  let z := trineArcChartReadback other negative x hx
  have hpair : z ∈ pairDomain := (trineArcChart_readback_spec other negative x hx).1
  have hz : (z : Space) = trineArcAxis (flatArc negative ε hε q).1 + trineArcCoordinates v := by
    change trineArcTranslation negative ε hε q v = _
    rw [trineArcTranslation, trineArcReference_axis]
  have hMap : (T).tube (w, v) = circleMap other z := trineArcChart_apply_coe other negative z
  change (T).tube (w, v) ∈ stripLabels globalTrine globalEquators side ↔ _
  rw [hMap]
  cases side
  · change circleMap other z ∈ globalTrine ↔ _
    rw [circleMap_trine_iff other z hpair, trineArcPlanes_false_iff, hz]
    simp [trineArcAxis]
  · change circleMap other z ∈ globalEquators ↔ _
    rw [circleMap_equators_iff other z, trineArcPlanes_true_iff, hz]
    simp [trineArcAxis]

end Tube

end JainFirst.Pairwise.TrineAmbient
