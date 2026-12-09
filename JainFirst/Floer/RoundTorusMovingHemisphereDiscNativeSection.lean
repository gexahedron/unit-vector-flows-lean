module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscFrameRead
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscPhysicalCartesian
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscClosedLp
public import JainFirst.Floer.RoundDiscProductSection
import all Mathlib.Basic.Complex.Basic
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscFrameRead
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarTube
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscFrameBounds
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube
import all JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.RoundDiscRawLinearCoordinates

/-! The selected moving spherical factor has the literal nonlinear
physical section in its true native coordinates. The exact quadratic
defect is bounded and smooth on the whole native Banach carrier, and
its state derivative at the actual zero is the checked Cartesian operator. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 150000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : ℂ) 1
local notation "W" => RoundTorusMovingHemisphereDiscNativeGraph (q := q)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "L" => roundDiscEquatorModelLinear
local notation "G" => roundTorusMovingHemisphereDiscNativeEquiv (q := q)
local notation "J" => TiltedTorus.sphereStructure
local notation "Iℝ" => 𝓘(ℝ, ℂ)
local notation "V" => roundTorusMovingHemisphereDiscNativeValue
local notation "t" => roundTorusMovingHemisphereDiscPhysicalFibre
local notation "B" => roundTorusMovingHemisphereDiscFrameAt
local notation "fr" => roundTorusMovingHemisphereDiscNativeFrame
local notation "u" => roundTorusMovingHemisphereDiscNativeMap
local notation "Q" => roundTorusMovingHemisphereDiscCartesianCoeff
local notation "D" => roundTorusMovingHemisphereDiscNativeResidual (q := q)

private def roundTorusMovingHemisphereDiscClosedCoeff : C(K, ℂ) :=
  ⟨fun z ↦ Q z, contDiff_roundTorusMovingHemisphereDiscCartesianCoeff.continuous.comp continuous_subtype_val⟩

private def roundTorusMovingHemisphereDiscNativeComplexValue (hq : 2 < q) : W →L[ℝ] C(K, ℂ) :=
  ((L).toContinuousLinearMap.compLeftContinuous ℝ K).comp (V hq)

local notation "Y" => roundTorusMovingHemisphereDiscNativeComplexValue
local notation "C₁" => roundTorusMovingHemisphereDiscClosedCoeff

/-- The state-dependent part of the actual physical CR section is exactly
quadratic before applying the bounded true target writeout. -/
def roundTorusMovingHemisphereDiscNativeSection (hq : 2 < q) (x : W) : Lp F q μ :=
  D x + (roundDiscEquatorTargetEquiv (q := q)).symm
    (roundTorusMovingHemisphereDiscClosedLp (((Y hq x) * (Y hq x)) * C₁))

theorem contDiff_roundTorusMovingHemisphereDiscNativeSection (hq : 2 < q) :
    ContDiff ℝ ∞ (roundTorusMovingHemisphereDiscNativeSection hq) := by
  have hc : ContDiff ℝ ∞ (fun x : W ↦ (Y hq x * Y hq x) * C₁) :=
    ((Y hq).contDiff.mul (Y hq).contDiff).mul contDiff_const
  let w : C(K, ℂ) →L[ℝ] Lp ℂ q μ := roundTorusMovingHemisphereDiscClosedLp
  let e := (roundDiscEquatorTargetEquiv (q := q)).symm
  have he : ContDiff ℝ ∞ (fun x : W ↦ e (w ((Y hq x * Y hq x) * C₁))) :=
    e.toContinuousLinearMap.contDiff.comp (w.contDiff.comp hc)
  exact (D).contDiff.add he

@[simp] theorem roundTorusMovingHemisphereDiscNativeSection_zero (hq : 2 < q) :
    roundTorusMovingHemisphereDiscNativeSection hq 0 = 0 := by
  simp [roundTorusMovingHemisphereDiscNativeSection]

theorem hasFDerivAt_roundTorusMovingHemisphereDiscNativeSection (hq : 2 < q) :
    HasFDerivAt (roundTorusMovingHemisphereDiscNativeSection hq) D 0 := by
  have hy : HasFDerivAt (fun x : W ↦ Y hq x * Y hq x)
      (0 : W →L[ℝ] C(K, ℂ)) (0 : W) := by
    have h := (Y hq).hasFDerivAt.fun_mul ((Y hq).hasFDerivAt (x := (0 : W)))
    simpa only [map_zero, zero_smul, add_zero] using h
  have h : HasFDerivAt (fun x : W ↦ (Y hq x * Y hq x) * C₁)
      (0 : W →L[ℝ] C(K, ℂ)) (0 : W) := by
    simpa only [smul_zero] using hy.mul_const C₁
  let w : C(K, ℂ) →L[ℝ] Lp ℂ q μ := roundTorusMovingHemisphereDiscClosedLp
  let e := (roundDiscEquatorTargetEquiv (q := q)).symm
  have H := (e.toContinuousLinearMap.comp w).hasFDerivAt.comp 0 h
  have H' := ((D).hasFDerivAt (x := (0 : W))).add H
  rw [ContinuousLinearMap.comp_zero, add_zero] at H'
  exact H'

private theorem core_represented (hq : 2 < q) {x : W}
    (hx : x ∈ roundTorusMovingHemisphereDiscNativeCore hq) :
    ∃ ξ : ℂ → F, ContDiffOn ℝ ∞ ξ closedDisc ∧ (x.val : ℂ → F × F × F) =ᵐ[μ] jet ξ := by
  obtain ⟨η, hη, hraw⟩ := hx.2
  refine ⟨(L).symm ∘ η, (L).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hη, ?_⟩
  have H := compactDiscRawSlotMapLp_represented (L).symm.toContinuousLinearMap (G x).val hη hraw
  have hh : (G x).val = compactDiscRawSlotMapLp (L).toContinuousLinearMap x.val :=
    realCompactDiscJetEquiv_val _ _ x
  rwa [hh, compactDiscRawSlotMapLp_symm_left] at H

/-- The selected original core is smooth through the actual closed boundary. -/
theorem roundTorusMovingHemisphereDiscNativeCore_smooth (hq : 2 < q) (a : Circle) {x : W}
    (hx : x ∈ roundTorusMovingHemisphereDiscNativeCore hq) :
    ContMDiffOn Iℝ (𝓡 2) ∞ (u hq a x) closedDisc := by
  obtain ⟨ξ, hξ, hraw⟩ := core_represented hq hx
  have hval (z : K) : V hq x z = ξ z := roundTorusMovingHemisphereDiscNativeValue_of_represented hq x hξ hraw z
  have hp : ContDiffOn ℝ ∞ (fun z : ℂ ↦ (z, ξ z)) closedDisc := contDiffOn_id.prodMk hξ
  have hmap : MapsTo (fun z : ℂ ↦ (z, ξ z)) closedDisc roundTorusMovingHemisphereDiscFibreDomain := by
    intro z hz
    change ‖L (ξ z)‖ < 1
    rw [← hval ⟨z, hz⟩]
    exact roundTorusMovingHemisphereDiscHalfBall _ (roundTorusMovingHemisphereDiscNativeValue_lt hq hx.1 ⟨z, hz⟩)
  apply ((contMDiffOn_roundTorusMovingHemisphereDiscPhysicalFibre a).comp hp.contMDiffOn hmap).congr
  intro z hz
  rw [roundTorusMovingHemisphereDiscNativeMap_apply hq a x ⟨z, hz⟩, hval ⟨z, hz⟩]
  rfl

private theorem frame_congr (a : Circle) (z : ℂ) {v w : F} (h : v = w)
    (hv : ‖L v‖ < 1) (hw : ‖L w‖ < 1) (p : F) :
    B a z v hv p = B a z w hw p := by
  subst w
  rfl

/-- The completed section reads the full physical displaced-state residual
almost everywhere, not just its zero equation. -/
theorem roundTorusMovingHemisphereDiscNativeSection_ae_physical (hq : 2 < q) (a : Circle)
    {x : W} (hx : x ∈ roundTorusMovingHemisphereDiscNativeCore hq) :
    roundTorusMovingHemisphereDiscNativeSection hq x =ᵐ[μ] fun z ↦ roundDiscPhysicalResidual
      (u hq a x) z (fr hq a x z) J := by
  obtain ⟨ξ, hξ, hraw⟩ := core_represented hq hx
  have hval (z : K) : V hq x z = ξ z := roundTorusMovingHemisphereDiscNativeValue_of_represented hq x hξ hraw z
  have hmap : EqOn (u hq a x) (fun z ↦ t a z (ξ z)) closedDisc := by
    intro z hz
    rw [roundTorusMovingHemisphereDiscNativeMap_apply hq a x ⟨z, hz⟩, hval ⟨z, hz⟩]
  have hz : ∀ᵐ z ∂μ, z ∈ openDisc := by
    unfold surfaceMeasure
    exact ae_restrict_mem isOpen_ball.measurableSet
  let c := (Y hq x * Y hq x) * C₁
  let n : Lp ℂ q μ := roundTorusMovingHemisphereDiscClosedLp c
  let e := (L).symm.toContinuousLinearMap
  have hN := e.coeFn_compLpL n
  filter_upwards [roundTorusMovingHemisphereDiscNativeResidual_represented x hξ hraw,
    hz, roundTorusMovingHemisphereDiscClosedLp_ae (q := q) c, hN, Lp.coeFn_add (D x) (e.compLpL q μ n)] with z hres hz hn he hadd
  let w : K := ⟨z, ball_subset_closedBall hz⟩
  let hv₀ := roundTorusMovingHemisphereDiscHalfBall _ (roundTorusMovingHemisphereDiscNativeValue_lt hq hx.1 w)
  have hv : ‖L (ξ z)‖ < 1 := by rw [← hval w]; exact hv₀
  let b := B a z (ξ z) hv
  have hfr (v : F) : fr hq a x z v = b v :=
    (roundTorusMovingHemisphereDiscNativeFrame_read hq a hx.1 w v).trans (frame_congr a z (hval w) hv₀ hv v)
  have hd (c : TangentSpace Iℝ z) :
      (mfderivWithin Iℝ (𝓡 2) (u hq a x) closedDisc z c : F) =
        mfderivWithin Iℝ (𝓡 2) (fun s : ℂ ↦ t a s (ξ s)) closedDisc z c :=
    DFunLike.congr_fun (mfderivWithin_congr_of_mem hmap w.property) c
  have hJ (v : F) : (J (u hq a x z) v : F) = J (t a z (ξ z)) v :=
    congrArg (fun p : UnitSphere ↦ (J p v : F)) (hmap w.property)
  have hn' : n z = L (ξ z) * L (ξ z) * Q z := by
    rw [hn w.property]
    change (L (V hq x w) * L (V hq x w)) * Q w = _
    rw [hval w]
  change ((D x) + e.compLpL q μ n : Lp F q μ) z = _
  rw [hadd, Pi.add_apply, hres, he, hn', roundDiscPhysicalResidual, hfr, hd, hd, hJ]
  let c₀ : ℂ := L (fderivWithin ℝ ξ closedDisc z I) -
    I * L (fderivWithin ℝ ξ closedDisc z 1)
  let c₁ : ℂ := L (ξ z) * L (ξ z) * Q z
  calc
    _ = e (c₀ + c₁) := (map_add e c₀ c₁).symm
    _ = _ := by
      simpa only [e, b, c₀, c₁, ContinuousLinearEquiv.coe_coe, pow_two] using
        (roundTorusMovingHemisphereDiscPhysicalFibre_cartesian a hξ hz hv).symm

end JainFirst.NativeInterface.V2
