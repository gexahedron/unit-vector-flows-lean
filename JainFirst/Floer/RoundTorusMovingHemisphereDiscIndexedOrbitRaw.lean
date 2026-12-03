module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedReadouts
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFredholm
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFrame
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscPhysicalCartesian
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Analysis.Complex.Circle
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedDomain
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFredholm
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarFields
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscFrameRead
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarTube
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscAffineSphere
import all JainFirst.Floer.RoundDiscProductRawCoordinates
import all JainFirst.Floer.RoundDiscProductTube
import all JainFirst.Floer.RoundDiscRawLinearCoordinates

/-! The two source modes as exact fields of the genuine original indexed
raw completion, before reading their physical sphere velocity. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 85000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "E" => (Fin 3 → F)
local notation "T" => (F × F × F)
local notation "K" => closedDisc
local notation "Iℝ" => 𝓘(ℝ, ℂ)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "U" => RoundTorusMovingHemisphereDiscIndexedGraph (q := q)
local notation "P" => roundTorusMovingHemisphereDiscNativePlanes
local notation "Q" => roundDiscEquatorNativePlanes
local notation "R₂" => (fun z ↦ Submodule.prod (Q z) (Q z))
local notation "L" => roundDiscEquatorModelLinear
local notation "e" => roundTorusMovingHemisphereDiscIndexedLinear
local notation "g" => roundTorusMovingHemisphereDiscNativeEquiv (q := q)
local notation "G" => roundTorusMovingHemisphereDiscIndexedDomainEquiv (q := q)
local notation "gt" => roundTorusMovingHemisphereDiscIndexedTupleEquiv (q := q)
local notation "u" => roundTorusMovingHemisphereDiscIndexedMap
local notation "m" => roundTorusMovingHemisphereDiscNativeMap
local notation "fm" => roundTorusMovingHemisphereDiscNativeFrame
local notation "t" => roundTorusMovingHemisphereDiscPhysicalFibre
local notation "B" => roundTorusMovingHemisphereDiscFrameAt
local notation "S" => roundTorusMovingHemisphereDiscSpherePoint
local notation "A" => roundTorusMovingHemisphereDiscAffineDerivative
local notation "V" => roundTorusMovingHemisphereDiscNativeValue
local notation "orb" => roundTorusMovingHemisphereDiscIndexedOrbit
local notation "o" => roundTorusMovingHemisphereDiscScalarOrbitField

/-- Literal right-hand-side complex source vector fields fixing mark one. -/
def roundTorusMovingHemisphereDiscSourceField (j : Fin 2) (z : ℂ) : ℂ :=
  if j = 0 then 1 - z ^ 2 else I * (1 - z) ^ 2

local notation "s" => roundTorusMovingHemisphereDiscSourceField

theorem roundTorusMovingHemisphereDiscOrbitField_eq (j : Fin 2) (z : ℂ) :
    o j z = -I * s j z := by
  by_cases hj : j = 0
  · simp only [roundTorusMovingHemisphereDiscScalarOrbitField, roundTorusMovingHemisphereDiscSourceField, ite_eq_left hj]
  · simp only [roundTorusMovingHemisphereDiscScalarOrbitField, roundTorusMovingHemisphereDiscSourceField, ite_eq_right hj]
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

private theorem join_raw {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P₁ : ℂ → Submodule ℝ X} {P₂ : ℂ → Submodule ℝ Y}
    (x : RealCompactDiscW1p (p := (q : ℝ≥0∞)) P₁) (y : RealCompactDiscW1p (p := (q : ℝ≥0∞)) P₂)
    {ξ : ℂ → X} {η : ℂ → Y}
    (hξ : ContDiffOn ℝ ∞ ξ K) (hη : ContDiffOn ℝ ∞ η K)
    (hx : (x.val : ℂ → X × X × X) =ᵐ[μ] jet ξ)
    (hy : (y.val : ℂ → Y × Y × Y) =ᵐ[μ] jet η) :
    (((roundDiscProductDomainEquiv P₁ P₂).symm (x, y)).val :
      ℂ → (X × Y) × (X × Y) × (X × Y)) =ᵐ[μ] jet (fun z ↦ (ξ z, η z)) := by
  let G₀ := roundDiscProductDomainEquiv (p := (q : ℝ≥0∞)) P₁ P₂
  let R₀ := roundDiscProductRawEquiv («E» := X) («F» := Y) (p := (q : ℝ≥0∞))
  let p := G₀.symm (x, y)
  have hh : (x.val, y.val) = R₀ p.val := by
    have H := roundDiscProductDomainEquiv_val P₁ P₂ p
    rw [show G₀ p = (x, y) from G₀.apply_symm_apply _] at H
    exact H
  have he : R₀.symm (x.val, y.val) = p.val := by rw [hh, R₀.symm_apply_apply]
  have hz : ∀ᵐ z ∂μ, z ∈ K := by
    unfold surfaceMeasure
    exact (ae_restrict_mem isOpen_ball.measurableSet).mono fun _ hz ↦ ball_subset_closedBall hz
  change (p.val : ℂ → (X × Y) × (X × Y) × (X × Y)) =ᵐ[μ] _
  rw [← he]
  change roundDiscProductRawJoinL (x.val, y.val) =ᵐ[μ] _
  filter_upwards [roundDiscProductRawJoinL_ae (x.val, y.val), hx, hy, hz] with z h hleft hright hclosed
  rw [h, show x.val z = jet ξ z from hleft, show y.val z = jet η z from hright,
    ← roundDiscProductJet ξ η hξ hη z hclosed, roundDiscProductSlotEquiv.symm_apply_apply]

theorem roundTorusMovingHemisphereDiscIndexedOrbit_raw_model (hq : 2 < q) (j : Fin 2) :
    ((orb hq j).val : ℂ → E × E × E) =ᵐ[μ]
      jet (fun z ↦ ![(L).symm (o j z), (0 : F), (0 : F)]) := by
  let x := roundTorusMovingHemisphereDiscScalarOrbit hq j
  let y := (g).symm x
  let ξ : ℂ → F := (L).symm ∘ o j
  have hξ : ContDiffOn ℝ ∞ ξ K :=
    (L).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
      (((differentiable_roundTorusMovingHemisphereDiscScalarOrbitField j).contDiff.restrict_scalars ℝ).contDiffOn)
  have hR : (y.val : ℂ → F × F × F) =ᵐ[μ] jet ξ := by
    have H := compactDiscRawSlotMapLp_represented (L).symm.toContinuousLinearMap x.val
      (((differentiable_roundTorusMovingHemisphereDiscScalarOrbitField j).contDiff.restrict_scalars ℝ).contDiffOn)
      (roundTorusMovingHemisphereDiscScalarOrbit_spec hq j).1
    have he := realCompactDiscJetEquiv_val (L) (fun _ _ _ ↦ Iff.rfl) y
    change (g y).val = _ at he
    rw [show g y = x from (g).apply_symm_apply _] at he
    rwa [he, compactDiscRawSlotMapLp_symm_left] at H
  have hz : ((0 : RoundDiscEquatorNativeGraph (q := q)).val : ℂ → F × F × F) =ᵐ[μ] jet (0 : ℂ → F) := by
    filter_upwards [Lp.coeFn_zero (F × F × F) q μ] with z H
    change (0 : Lp (F × F × F) q μ) z = jet (0 : ℂ → F) z
    rw [H]
    simp [surfaceJet, compactDiscNorm]
    rfl
  let w := (roundDiscProductDomainEquiv (p := (q : ℝ≥0∞)) Q Q).symm (0, 0)
  have hw := join_raw (P₁ := Q) (P₂ := Q) 0 0 contDiffOn_const contDiffOn_const hz hz
  let p := (roundDiscProductDomainEquiv (p := (q : ℝ≥0∞)) P R₂).symm (y, w)
  have hp := join_raw y w hξ (contDiffOn_const.prodMk contDiffOn_const) hR hw
  have heGp : gt (orb hq j) = p := by
    change gt ((gt).symm p) = p
    exact (gt).apply_symm_apply _
  have ho := roundTorusMovingHemisphereDiscIndexedTupleEquiv_val (orb hq j)
  rw [heGp] at ho
  have H := compactDiscRawSlotMapLp_represented (e).symm.toContinuousLinearMap p.val
    (hξ.prodMk (contDiffOn_const.prodMk contDiffOn_const)) hp
  rw [ho, compactDiscRawSlotMapLp_symm_left] at H
  have hh : ((e).symm ∘ fun z ↦ (ξ z, (0 : F), (0 : F))) = fun z ↦ ![(L).symm (o j z), (0 : F), (0 : F)] := by
    funext z
    exact roundTorusMovingHemisphereDiscIndexedLinear_symm_apply _
  change ((orb hq j).val : ℂ → E × E × E) =ᵐ[μ] jet ((e).symm ∘ fun z ↦ (ξ z, (0 : F), (0 : F))) at H
  rwa [hh] at H

end JainFirst.NativeInterface.V2
