module

public import JainFirst.NativeInterface.V2.HarmonicSourceAmbient
public import JainFirst.NativeInterface.V2.HarmonicPolygonSobolev
public import JainFirst.NativeInterface.PolygonSourceFrame
import all JainFirst.NativeInterface.V2.HarmonicSourceAmbient
import all JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport
import all JainFirst.NativeInterface.V2.HarmonicPolygonSobolev
import all JainFirst.NativeInterface.V2.AffinePolygonSobolev
import all JainFirst.NativeInterface.V2.AffineCylindricalSourceFrame
import all JainFirst.NativeInterface.V2.AffineEndDifferential
import all JainFirst.Floer.UnaryStripPerturbations
import Mathlib.Analysis.Normed.Operator.Banach

/-! Both transported cylindrical directions and the physical complex partner. -/

open Complex Filter Function Set
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)

local notation "A" => harmonicNormalizedSource hn d₀
local notation "B" => (Fin (n-2) → ℝ)
local notation "S" => harmonicPolygonSobolevData d₀.val hn δ
local notation "R" => harmonicAffineEndRadii d₀.val hn

private theorem cylindricalFactor_contDiffAt_of_ne {w : ℂ} (hw : w + I ≠ 0) :
    ContDiffAt ℝ ∞ (cylindricalFactor d₀.val) w := by
  have hden : ContDiff ℝ ∞ (fun z : ℂ ↦ (z + I)^2) := (contDiff_id.add contDiff_const).pow 2
  have hf : ContDiffAt ℝ ∞ (fun z : ℂ ↦ (2 * I) / (z + I)^2) w :=
    UnaryStrip.contDiffAt_complex_div contDiffAt_const hden.contDiffAt (pow_ne_zero 2 hw)
  exact (contDiffAt_const.mul hf).mul contDiffAt_const

private theorem harmonicFirstSlot_contDiffAt {q : B × ℂ}
    (hq : q ∈ harmonicSourceAmbientGuard hn d₀) : ContDiffAt ℝ ∞ (fun x : B × ℂ ↦ (S).first x.2) q := by
  have hW := harmonicSourceAmbientGuard_input_contDiffAt d₀ hq.1
  exact ((cylindricalFactor_contDiffAt_of_ne d₀ hq.2.1).comp q hW).mul
    ((R).interpolatedDisplacement_contDiff.contDiffAt.comp q hW)

private theorem harmonicSourceFrame_contDiffAt {q : B × ℂ}
    (hq : q ∈ harmonicSourceAmbientGuard hn d₀) :
    ContDiffAt ℝ ∞ (fun x : B × ℂ ↦ (S).sourceFrame x.2) q := by
  have h₁ := harmonicFirstSlot_contDiffAt hn d₀ δ hq
  have h₂ : ContDiffAt ℝ ∞ (fun x : B × ℂ ↦ (S).second x.2) q := contDiffAt_const.mul h₁
  unfold SobolevData.sourceFrame
  exact ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.contDiffAt.comp q h₁).add
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.contDiffAt.comp q h₂)

/-- Push both original jet directions to the varying physical source using the actual transport. -/
def harmonicTransportedFrame (q : B × ℂ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  (harmonicSourceSpatialDerivative hn d₀ q).comp ((S).sourceFrame q.2)

theorem harmonicTransportedFrame_contDiffAt {q : B × ℂ}
    (hq : q ∈ harmonicSourceAmbientGuard hn d₀) :
    ContDiffAt ℝ ∞ (harmonicTransportedFrame hn d₀ δ) q :=
  (harmonicSourceSpatialDerivative_contDiffAt hn d₀ hq).clm_comp
    (harmonicSourceFrame_contDiffAt hn d₀ δ hq)

theorem harmonicTransportedFrame_eq_within (p : B) {z : ℂ} (hz : z ∈ d₀.val.surface) :
    harmonicTransportedFrame hn d₀ δ (p,z) =
      (fderivWithin ℝ ((A).discTransport p) d₀.val.surface z).comp ((S).sourceFrame z) := by
  rw [harmonicTransportedFrame, harmonicSourceSpatialDerivative_eq_within hn d₀ p hz]

theorem harmonicTransportedFrame_first (p : B) {z : ℂ} (hz : z ∈ d₀.val.surface) :
    harmonicTransportedFrame hn d₀ δ (p,z) (1,0) = polygonSourceDirection (S) d₀.val ((A).discTransport p) z := by
  rw [harmonicTransportedFrame_eq_within hn d₀ δ p hz, ContinuousLinearMap.comp_apply,
    SobolevData.sourceFrame_apply]
  simp [polygonSourceDirection]

theorem harmonicTransportedFrame_second (p : B) {z : ℂ} (hz : z ∈ d₀.val.surface) :
    harmonicTransportedFrame hn d₀ δ (p,z) (0,1) =
      fderivWithin ℝ ((A).discTransport p) d₀.val.surface z ((S).second z) := by
  rw [harmonicTransportedFrame_eq_within hn d₀ δ p hz, ContinuousLinearMap.comp_apply,
    SobolevData.sourceFrame_apply]
  simp

private theorem harmonicTransportDerivative_invertible {p : B} (hp : p ∈ (A).transportParameters)
    {z : ℂ} (hz : z ∈ d₀.val.surface) : (harmonicSourceSpatialDerivative hn d₀ (p,z)).IsInvertible := by
  let τ := (A).discTransport p
  let σ := (A).discTransportInverse p
  let e := (A).domain p
  have hR := harmonicNormalizedSource_transport_realized hn d₀ hp
  have hMapsInv : MapsTo σ e.surface d₀.val.surface := (A).discTransportInverse_mapsTo hp
  have hD := fderivWithin_polygonTransport_leftInverse hR.2.2.2.2.1 hR.2.2.2.2.2 hR.1.1 hR.2.1 hz
  have hE := fderivWithin_polygonTransport_leftInverse hR.2.2.2.2.2 hR.2.2.2.2.1 hMapsInv
    hR.2.2.1 (hR.1.1 hz)
  rw [hR.2.1 hz] at hE
  let D := fderivWithin ℝ τ d₀.val.surface z
  let C := fderivWithin ℝ σ e.surface (τ z)
  have hL : LeftInverse C D := fun u ↦ DFunLike.congr_fun hD u
  have hR' : RightInverse C D := fun u ↦ DFunLike.congr_fun hE u
  let U : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hL.injective) (LinearMap.range_eq_top.mpr hR'.surjective)
  rw [harmonicSourceSpatialDerivative_eq_within hn d₀ p hz]
  exact ⟨U,rfl⟩

theorem harmonicTransportedFrame_invertible {p : B} (hp : p ∈ (A).transportParameters)
    {z : ℂ} (hz : z ∈ d₀.val.surface) : (harmonicTransportedFrame hn d₀ δ (p,z)).IsInvertible := by
  obtain ⟨T,hT⟩ := harmonicTransportDerivative_invertible hn d₀ hp hz
  obtain ⟨V,hV⟩ := (S).sourceFrame_isInvertible (harmonicPolygonSobolevData_valid d₀.val hn δ) hz
  refine ⟨V.trans T,?_⟩
  unfold harmonicTransportedFrame
  rw [← hT, ← hV]
  rfl

/-- Open ambient domain where the pushed basis really has an inverse. -/
def harmonicTransportedFrameGuard : Set (B × ℂ) :=
  {q ∈ harmonicSourceAmbientGuard hn d₀ | (harmonicTransportedFrame hn d₀ δ q).IsInvertible}

theorem harmonicTransportedFrameGuard_of_surface {p : B} (hp : p ∈ (A).transportParameters)
    {z : ℂ} (hz : z ∈ d₀.val.surface) : (p,z) ∈ harmonicTransportedFrameGuard hn d₀ δ :=
  ⟨harmonicSourceAmbientGuard_of_surface hn d₀ p hz, harmonicTransportedFrame_invertible hn d₀ δ hp hz⟩

theorem isOpen_harmonicTransportedFrameGuard : IsOpen (harmonicTransportedFrameGuard hn d₀ δ) := by
  apply isOpen_iff_mem_nhds.2
  intro q hq
  have h := (harmonicTransportedFrame_contDiffAt hn d₀ δ hq.1).continuousAt
  filter_upwards [(isOpen_harmonicSourceAmbientGuard hn d₀).mem_nhds hq.1,
    h.preimage_mem_nhds hq.2.eventually_nhds] with q' hq' hi
  exact ⟨hq',hi⟩

/-- Coefficients of the true complex partner in the two native jet slots. -/
def harmonicTransportedPartner (q : B × ℂ) : ℝ × ℝ :=
  let F := harmonicTransportedFrame hn d₀ δ q
  F.inverse (I * F (1,0))

theorem harmonicTransportedPartner_contDiffAt {q : B × ℂ}
    (hq : q ∈ harmonicTransportedFrameGuard hn d₀ δ) :
    ContDiffAt ℝ ∞ (harmonicTransportedPartner hn d₀ δ) q := by
  have hF := harmonicTransportedFrame_contDiffAt hn d₀ δ hq.1
  exact (hq.2.contDiffAt_map_inverse.comp q hF).clm_apply
    (contDiffAt_const.mul (hF.clm_apply contDiffAt_const))

theorem harmonicTransportedPartner_eq_physical {p : B} (hp : p ∈ (A).transportParameters)
    {z : ℂ} (hz : z ∈ d₀.val.surface) :
    harmonicTransportedPartner hn d₀ δ (p,z) = polygonPartnerCoordinates (S) d₀.val ((A).domain p)
      ((A).discTransport p) ((A).discTransportInverse p) z := by
  let τ := (A).discTransport p
  let σ := (A).discTransportInverse p
  let e := (A).domain p
  have hC := harmonicNormalizedSource_transport_realized hn d₀ hp
  have hMaps : MapsTo σ e.surface d₀.val.surface := (A).discTransportInverse_mapsTo hp
  have hD := fderivWithin_polygonTransport_leftInverse hC.2.2.2.2.2 hC.2.2.2.2.1 hMaps
    hC.2.2.1 (hC.1.1 hz)
  rw [hC.2.1 hz] at hD
  have hF := harmonicTransportedFrame_invertible hn d₀ δ hp hz
  apply hF.injective
  conv_lhs => rw [harmonicTransportedPartner, hF.self_apply_inverse]
  rw [harmonicTransportedFrame_first hn d₀ δ p hz,
    harmonicTransportedFrame_eq_within hn d₀ δ p hz, ContinuousLinearMap.comp_apply,
    sourceFrame_polygonPartnerCoordinates (harmonicPolygonSobolevData_valid d₀.val hn δ) _ _ hz]
  exact (DFunLike.congr_fun hD (I * polygonSourceDirection (S) d₀.val τ z)).symm

end JainFirst.NativeInterface.V2
