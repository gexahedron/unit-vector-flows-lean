module

public import JainFirst.Floer.RoundDiscProductEquatorPhysical
public import JainFirst.Floer.RoundDiscProductSection
public import JainFirst.Floer.RoundDiscProductEquatorFrameRead
import all JainFirst.Floer.RoundDiscProductEquatorPhysical
import all JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.RoundDiscProductEquatorFrame
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube
import all JainFirst.Floer.RoundDiscRawLinearCoordinates

/-! The actual nonlinear constant sphere state map, its exact variation, and
its physical CR section on the genuine represented smooth core. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : ℂ) 1
local notation "W" => RoundDiscEquatorNativeGraph (q := q)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "L" => roundDiscEquatorModelLinear
local notation "G" => roundDiscEquatorNativeEquiv (q := q)
local notation "J" => TiltedTorus.sphereStructure
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "V" => roundDiscEquatorNativeValue
local notation "t" => roundDiscEquatorPhysicalFibre
local notation "fr" => roundDiscEquatorNativeFrame
local notation "u" => roundDiscEquatorNativeMap

private theorem core_represented (hq : 2 < q) {x : W} (hx : x ∈ roundDiscEquatorNativeCore hq) :
    ∃ ξ : ℂ → F, ContDiffOn ℝ ∞ ξ closedDisc ∧ (x.val : ℂ → F × F × F) =ᵐ[μ] jet ξ := by
  obtain ⟨η, hη, hraw⟩ := hx.2
  refine ⟨(L).symm ∘ η, (L).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hη, ?_⟩
  have H := compactDiscRawSlotMapLp_represented (L).symm.toContinuousLinearMap (G x).val hη hraw
  have hh : (G x).val = compactDiscRawSlotMapLp (L).toContinuousLinearMap x.val :=
    realCompactDiscJetEquiv_val _ _ x
  rwa [hh, compactDiscRawSlotMapLp_symm_left] at H

/-- Equality of finite coordinates gives the same inverse vertical frame in
its preferred model, without rewriting under its proof argument. -/
private theorem frame_congr (a : Circle) {v w : F} (h : v = w)
    (hv : ‖v‖ < 1 / 2) (hw : ‖w‖ < 1 / 2) (p : F) :
    roundDiscEquatorFrameAt a v hv p = roundDiscEquatorFrameAt a w hw p := by
  subst w
  rfl

/-- The full physical off-shell residual is the actual completed operator,
not just its zero equation or its derivative at the reference. -/
theorem roundDiscEquatorNativeResidual_ae_physical (hq : 2 < q) (a : Circle) {x : W}
    (hx : x ∈ roundDiscEquatorNativeCore hq) :
    roundDiscEquatorNativeResidual x =ᵐ[μ] fun z ↦ roundDiscPhysicalResidual
      (u hq a x) z (fr hq a x z) J := by
  obtain ⟨ξ, hξ, hraw⟩ := core_represented hq hx
  have hval (z : K) : V hq x z = ξ z := roundDiscEquatorNativeValue_of_represented hq x hξ hraw z
  have hmap : EqOn (u hq a x) (t a ∘ ξ) closedDisc := by
    intro z hz
    rw [roundDiscEquatorNativeMap_apply hq a x ⟨z, hz⟩, hval ⟨z, hz⟩]
    rfl
  have hz : ∀ᵐ z ∂μ, z ∈ openDisc := by
    unfold surfaceMeasure
    exact ae_restrict_mem isOpen_ball.measurableSet
  filter_upwards [roundDiscEquatorNativeResidual_represented x hξ hraw, hz] with z hres hz
  let w : K := ⟨z, ball_subset_closedBall hz⟩
  let hv₀ := roundDiscEquatorNativeValue_lt hq hx.1 w
  have hv : ‖ξ z‖ < 1 / 2 := by
    change ‖ξ (w : ℂ)‖ < 1 / 2
    rw [← hval w]
    exact hv₀
  let b := roundDiscEquatorFrameAt a (ξ z) hv
  have hfr (v : F) : fr hq a x z v = b v :=
    (roundDiscEquatorNativeFrame_read hq a hx.1 w v).trans (frame_congr a (hval w) hv₀ hv v)
  have hd (c : TangentSpace Iℂ z) :
      (mfderivWithin Iℂ (𝓡 2) (u hq a x) closedDisc z c : F) =
        mfderivWithin Iℂ (𝓡 2) (t a ∘ ξ) closedDisc z c :=
    DFunLike.congr_fun (mfderivWithin_congr_of_mem hmap w.property) c
  have hJ (v : F) : (J (u hq a x z) v : F) = J (t a (ξ z)) v :=
    congrArg (fun p : UnitSphere ↦ (J p v : F)) (hmap w.property)
  rw [hres, roundDiscPhysicalResidual, hfr, hd, hd, hJ]
  exact (roundDiscEquatorPhysicalFibre_cartesian a hξ hz hv).symm


end JainFirst.NativeInterface.V2
