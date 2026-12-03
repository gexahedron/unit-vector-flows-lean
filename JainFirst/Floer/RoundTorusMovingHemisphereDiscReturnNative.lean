module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarFields
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscReturnCoordinate
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscClosedLp
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarTube
import all Mathlib.Basic.Complex.Basic
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarFields
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarFredholm
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarTube
import all JainFirst.Native.CompactDiscWeakCompletion

/-! The explicit moving-disc return is continuous in the actual native
completion, with all three jet slots, not merely in its compact uniform
map topology. The two fixed mark conditions are literal. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option synthInstance.maxHeartbeats 145000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "P" => roundTorusMovingHemisphereDiscScalarPlanes
local notation "W" => CompactDiscW1p (p := (q : ℝ≥0∞)) P
local notation "K" => closedBall (0 : ℂ) 1
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "V" => roundTorusMovingHemisphereDiscScalarValue
local notation "R" => roundTorusMovingHemisphereDiscReturnCoordinate
private def roundTorusMovingHemisphereDiscReturnDifferential :
    ℝ × ℂ → ((ℝ × ℂ) →L[ℝ] ℂ) := fderiv ℝ (fun p : ℝ × ℂ ↦ R p.1 p.2)

local notation "dR" => roundTorusMovingHemisphereDiscReturnDifferential
local notation "G" => roundTorusMovingHemisphereDiscNativeEquiv (q := q)
local notation "Raw" => Lp (ℂ × ℂ × ℂ) q μ

private theorem continuous_roundTorusMovingHemisphereDiscReturn_jet :
    Continuous (fun p : ℝ × K ↦ (R p.1 p.2, dR (p.1, p.2) (0, 1), dR (p.1, p.2) (0, I))) := by
  let e : ℝ × K → ℝ × ℂ := fun p ↦ (p.1, p.2)
  have he : Continuous e := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have h := (contDiff_roundTorusMovingHemisphereDiscReturnCoordinate.contDiff_fderiv_apply
    (m := 0) (by simp)).continuous
  exact (contDiff_roundTorusMovingHemisphereDiscReturnCoordinate.continuous.comp he).prodMk
    ((h.comp (he.prodMk continuous_const)).prodMk (h.comp (he.prodMk continuous_const)))

private def roundTorusMovingHemisphereDiscReturn_continuousJet (r : ℝ) : C(K, ℂ × ℂ × ℂ) :=
  ⟨fun z ↦ (R r z, dR (r, z) (0, 1), dR (r, z) (0, I)),
    continuous_roundTorusMovingHemisphereDiscReturn_jet.comp (continuous_const.prodMk continuous_id)⟩

private theorem roundTorusMovingHemisphereDiscReturn_continuousJet_continuous :
    Continuous roundTorusMovingHemisphereDiscReturn_continuousJet :=
  ContinuousMap.continuous_of_continuous_uncurry _
    continuous_roundTorusMovingHemisphereDiscReturn_jet

private theorem contDiff_roundTorusMovingHemisphereDiscReturn_fixed (r : ℝ) : ContDiff ℝ ∞ (R r) :=
  contDiff_roundTorusMovingHemisphereDiscReturnCoordinate.comp (contDiff_const.prodMk contDiff_id)

private def roundTorusMovingHemisphereDiscReturnRaw (r : ℝ) : Raw :=
  roundTorusMovingHemisphereDiscClosedLp (roundTorusMovingHemisphereDiscReturn_continuousJet r)

private theorem roundTorusMovingHemisphereDiscReturnRaw_ae (r : ℝ) :
    roundTorusMovingHemisphereDiscReturnRaw (q := q) r =ᵐ[μ] jet (R r) := by
  have hz : ∀ᵐ z ∂μ, z ∈ openDisc := by
    unfold surfaceMeasure
    exact ae_restrict_mem isOpen_ball.measurableSet
  filter_upwards [roundTorusMovingHemisphereDiscClosedLp_ae
    (q := q) (roundTorusMovingHemisphereDiscReturn_continuousJet r), hz] with z h hz
  have hn : closedDisc ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  have hE : HasFDerivAt (fun ζ : ℂ ↦ (r, ζ)) (ContinuousLinearMap.inr ℝ ℝ ℂ) z :=
    (hasFDerivAt_const (𝕜 := ℝ) r z).prodMk (hasFDerivAt_id z)
  have hD : fderiv ℝ (R r) z = (dR (r, z)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) :=
    ((contDiff_roundTorusMovingHemisphereDiscReturnCoordinate.differentiable (by simp)
      (r, z)).hasFDerivAt.comp z hE).fderiv
  unfold roundTorusMovingHemisphereDiscReturnRaw
  rw [h (ball_subset_closedBall hz)]
  simp [roundTorusMovingHemisphereDiscReturn_continuousJet, surfaceJet, compactDiscNorm,
    fderivWithin_of_mem_nhds hn, hD]

/-- Every small physical normalized return has its true native smooth jets. -/
def roundTorusMovingHemisphereDiscScalarReturn (hq : 2 < q) (r : ℝ) : W := by
  refine ⟨roundTorusMovingHemisphereDiscReturnRaw r, ?_⟩
  have hb (z : Circle) : R r z ∈ rotatingLine 2 z :=
    (roundTorusMovingHemisphereDisc_scalar_boundary _ _).2
      ⟨r, roundTorusMovingHemisphereDiscReturnCoordinate_boundary r z⟩
  obtain ⟨x, hx, _, _⟩ := exists_roundTorusMovingHemisphereDiscScalarField hq _
    (contDiff_roundTorusMovingHemisphereDiscReturn_fixed r) hb
  have he : roundTorusMovingHemisphereDiscReturnRaw (q := q) r = x.val :=
    Lp.ext ((roundTorusMovingHemisphereDiscReturnRaw_ae r).trans hx.symm)
  exact he.symm ▸ x.property

theorem continuous_roundTorusMovingHemisphereDiscScalarReturn (hq : 2 < q) :
    Continuous (roundTorusMovingHemisphereDiscScalarReturn hq) :=
  (roundTorusMovingHemisphereDiscClosedLp.continuous.comp
    roundTorusMovingHemisphereDiscReturn_continuousJet_continuous).subtype_mk _

theorem roundTorusMovingHemisphereDiscScalarReturn_value (hq : 2 < q) (r : ℝ) (z : K) :
    V hq (roundTorusMovingHemisphereDiscScalarReturn hq r) z = R r z :=
  representativeL_compactDiscWeakL_of_represented P hq (roundTorusMovingHemisphereDiscScalarReturn hq r)
    _ (contDiff_roundTorusMovingHemisphereDiscReturn_fixed r).continuous.continuousOn
    (roundTorusMovingHemisphereDiscReturnRaw_ae r) z

@[simp] theorem roundTorusMovingHemisphereDiscScalarReturn_zero (hq : 2 < q) :
    roundTorusMovingHemisphereDiscScalarReturn hq 0 = 0 := by
  apply Subtype.ext
  change roundTorusMovingHemisphereDiscReturnRaw 0 = (0 : Raw)
  apply Lp.ext
  have h := roundTorusMovingHemisphereDiscReturnRaw_ae (q := q) 0
  rw [show R 0 = 0 from funext roundTorusMovingHemisphereDiscReturnCoordinate_zero_parameter] at h
  filter_upwards [h, Lp.coeFn_zero (ℂ × ℂ × ℂ) q μ] with z h₁ h₂
  rw [h₁, h₂]
  simp [surfaceJet, compactDiscNorm]

/-- The same return in the original real moving sphere completion. -/
def roundTorusMovingHemisphereDiscNativeReturn (hq : 2 < q) (r : ℝ) :
    RoundTorusMovingHemisphereDiscNativeGraph (q := q) :=
  (G).symm (roundTorusMovingHemisphereDiscScalarReturn hq r)

theorem continuous_roundTorusMovingHemisphereDiscNativeReturn (hq : 2 < q) :
    Continuous (roundTorusMovingHemisphereDiscNativeReturn hq) :=
  (G).symm.continuous.comp (continuous_roundTorusMovingHemisphereDiscScalarReturn hq)

theorem roundTorusMovingHemisphereDiscNativeReturn_value (hq : 2 < q) (r : ℝ) (z : K) :
    roundDiscEquatorModelLinear
      (roundTorusMovingHemisphereDiscNativeValue hq (roundTorusMovingHemisphereDiscNativeReturn hq r) z) = R r z := by
  rw [roundTorusMovingHemisphereDiscNativeValue_complex, roundTorusMovingHemisphereDiscNativeReturn,
    (G).apply_symm_apply, roundTorusMovingHemisphereDiscScalarReturn_value]

@[simp] theorem roundTorusMovingHemisphereDiscNativeReturn_zero (hq : 2 < q) :
    roundTorusMovingHemisphereDiscNativeReturn hq 0 = 0 := by
  simp [roundTorusMovingHemisphereDiscNativeReturn]

end JainFirst.NativeInterface.V2
