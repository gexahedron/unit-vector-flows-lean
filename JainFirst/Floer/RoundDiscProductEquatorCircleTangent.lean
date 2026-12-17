module

public import JainFirst.Floer.RoundDiscProductTrineEquatorBrane
public import JainFirst.Floer.RoundDiscProductEquatorBoundaryFrame
import all JainFirst.Floer.RoundDiscProductEquatorLiftedChart
import all JainFirst.Floer.RoundDiscProductTrineEquatorBrane
import all JainFirst.Floer.RoundDiscProductEquatorBoundaryFrame
import all JainFirst.Floer.RoundDiscProductEquatorCoordinates
import all JainFirst.Floer.RoundDiscProductConstantEquator

/-! Identify the actual native circle brane tangent with the real Cayley
curve's derivative range used by the physical constant factor frame. -/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 120000

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩

local notation "V" => EuclideanSpace ℝ (Fin 1)
local notation "e" => (fun a : Circle ↦ Subtype.val (roundDiscSphereEquatorPoint a))
local notation "Iℝ" => 𝓘(ℝ)
local notation "Iₑ" => (𝓡 1)

/-- The actual smooth circle lift has full rank everywhere in its finite
Cayley domain, not only at the reference mark. -/
theorem roundDiscEquatorCircleCurve_surjective_fderiv (a : Circle) (s : ℝ) :
    Surjective (mfderiv Iℝ Iₑ (roundDiscEquatorCircleCurve a) s) := by
  let c := roundDiscEquatorCircleCurve a
  let k := roundDiscEquatorCircleRead a
  let D := mfderiv Iℝ Iₑ c s
  let L := mfderiv Iₑ Iℝ k (c s)
  have hc := ((contMDiff_roundDiscEquatorCircleCurve a) s).mdifferentiableAt (by simp)
  have hp : (s : ℂ) ∈ (roundDiscEquatorCayley a).target := add_I_ne_zero_of_im_nonneg (by simp)
  have hns : (a : ℂ) + (c s : ℂ) ≠ 0 := (roundDiscEquatorCayley a).map_target hp
  have h := (contDiffAt_I_mul_sub_div_add (n := ∞) (a : ℂ) hns).restrict_scalars ℝ
  have hh := Complex.reCLM.contDiff.contDiffAt.comp (c s : ℂ) h
  have hRead : ContMDiffAt Iₑ Iℝ ∞ k (c s) :=
    hh.contMDiffAt.comp (c s) (contMDiff_coe_sphere (n := 1) (c s))
  have hcomp := mfderiv_comp s (hRead.mdifferentiableAt (by simp)) hc
  change mfderiv Iℝ Iℝ (roundDiscEquatorCircleRead a ∘ roundDiscEquatorCircleCurve a) s = L.comp D at hcomp
  rw [circleRead_curve a, mfderiv_id] at hcomp
  have hleft : LeftInverse L D := fun v ↦ (DFunLike.congr_fun hcomp v).symm
  have hrank : Module.finrank ℝ (TangentSpace Iℝ s) = Module.finrank ℝ (TangentSpace Iₑ (c s)) := by
    change Module.finrank ℝ ℝ = Module.finrank ℝ V
    simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) hrank).1 hleft.injective

/-- The actual finite real sphere curve runs through the full embedded
circle tangent at its true lifted circle point. -/
theorem roundDiscEquatorRealPoint_tangent_range (a : Circle) (s : ℝ) :
    (mfderiv Iℝ (𝓡 2) (fun r : ℝ ↦ (roundDiscEquatorRealPoint a r).val) s).range =
      (mfderiv Iₑ (𝓡 2) e (roundDiscEquatorCircleCurve a s)).range := by
  let c := roundDiscEquatorCircleCurve a
  let D := mfderiv Iℝ Iₑ c s
  let B := mfderiv Iₑ (𝓡 2) e (c s)
  have he : (fun r : ℝ ↦ (roundDiscEquatorRealPoint a r).val) = e ∘ c :=
    funext fun r ↦ (roundDiscEquatorCircleCurve_embed a r).symm
  have hc := ((contMDiff_roundDiscEquatorCircleCurve a) s).mdifferentiableAt (by simp)
  have hb := (contMDiff_roundDiscEquatorEndpointBrane (c s)).mdifferentiableAt (by simp)
  have hD : mfderiv Iℝ (𝓡 2) (fun r : ℝ ↦ (roundDiscEquatorRealPoint a r).val) s = B.comp D := by
    rw [he]
    exact mfderiv_comp s hb hc
  ext w
  change (∃ r, mfderiv Iℝ (𝓡 2) (fun r : ℝ ↦ (roundDiscEquatorRealPoint a r).val) s r = w) ↔
    ∃ b, B b = w
  rw [hD]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨D r, hr⟩
  · rintro ⟨b, hb'⟩
    obtain ⟨r, hr⟩ := roundDiscEquatorCircleCurve_surjective_fderiv a s b
    refine ⟨r, ?_⟩
    change B (D r) = w
    rw [show D r = b from hr, hb']

/-- The native equator tangent at the physical point is exactly the literal
range of the true smooth circle's embedding differential. -/
theorem roundDiscEquatorEndpointBrane_tangentAt (y : Circle) (w : TangentSpace (𝓡 2) (e y)) :
    w ∈ (mfderiv Iₑ (𝓡 2) e y).range ↔ roundDiscEquatorEndpointBrane.TangentAt (e y) w := by
  have hInjective : Injective e := TiltedTorus.sphereCoordinates.injective.comp
    (OnePoint.coe_injective.comp Subtype.val_injective)
  constructor
  · intro hw
    exact ⟨y, rfl, ⟨w, hw, rfl⟩⟩
  · rintro ⟨z, hz, v, hv, he⟩
    have hzy : z = y := hInjective hz
    subst z
    change v = w at he
    exact he ▸ hv

end JainFirst.NativeInterface.V2
