module

public import JainFirst.Floer.V4.PairExistence.SphereProductStripFiniteEnergy
public import JainFirst.Floer.StripVaryingConfinement
public import JainFirst.Unconditional.Extraction.SmallEnergy.StripCharts
public import JainFirst.StripCompactnessEnergy
public import Mathlib.MeasureTheory.Function.L2Space
import all JainFirst.Native.BlockF2ClosedCore

/-!
# The actual ambient longitudinal derivative of a native strip is in L²

The original smooth time-dependent tame structure has a uniform coercivity
constant on the compact time interval and sphere product. This is obtained
from the existing constant-family strip estimate. Applying that estimate to
the complex image of a tangent vector controls the vector itself. The true
strip equation then identifies the corresponding quadratic form with the
original integrable physical energy density.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Floer.V4

open Floer JainFirst.Unconditional.Extraction.SmallEnergy
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

variable (D : Type) [Fintype D]

local notation "Mₛ" => D → UnitSphere
local notation "Iₛ" => sphereProductModel D
local notation "Ambient" => D → Vec3
local notation "Point" => ℝ × ℝ
local notation "σ" => sphereProductForm D
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

private theorem sphereProduct_strip_actual_tame_bound (A : StripData σ) :
    ∃ B > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ (x : Mₛ) (v : TangentSpace Iₛ x),
      ‖mvfderiv Iₛ (sphereProductInclusion D) x v‖ ^ 2 ≤
        B * (σ).eval₂ x v (A.complexStructure.tangentEndomorphism (t, x) v) := by
  let : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : Vec3) 1)
  obtain ⟨B, hB, hbound⟩ := exists_uniform_strip_ambient_complex_tame_bound
    (P := fun _ ↦ A) ((sphereProductInclusion_contMDiff D).of_le (by simp))
    (stripLower_halfChartDataConvergeWithin_const
      (sphereProductForm_isSymplectic D).isNondegenerate A _)
    (stripUpper_halfChartDataConvergeWithin_const
      (sphereProductForm_isSymplectic D).isNondegenerate A _)
  refine ⟨B, hB, fun t ht x v ↦ ?_⟩
  have h := hbound (OnePoint.infty : OnePoint ℕ) t ht x
    (A.complexStructure.tangentEndomorphism (t, x) v)
  change ‖mvfderiv Iₛ (sphereProductInclusion D) x
      (A.complexStructure.tangentEndomorphism (t, x)
        (A.complexStructure.tangentEndomorphism (t, x) v))‖ ^ 2 ≤
    B * (σ).eval₂ x (A.complexStructure.tangentEndomorphism (t, x) v)
      (A.complexStructure.tangentEndomorphism (t, x)
        (A.complexStructure.tangentEndomorphism (t, x) v)) at h
  rw [A.invariant t x v (A.complexStructure.tangentEndomorphism (t, x) v)] at h
  simpa only [A.complexStructure.tangentEndomorphism_apply_apply, map_neg, norm_neg] using h

/-- Every original finite-energy strip has a square-integrable actual
ambient longitudinal derivative, for its original time-dependent datum. -/
theorem sphereProduct_strip_longitudinal_memLp_two
    (A : StripData σ) {L₀ L₁ : Set Mₛ} {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output) :
    MemLp (fun z ↦ fderiv ℝ (sphereProductInclusion D ∘ stripMap u.map) z (1, 0)) 2 ν := by
  obtain ⟨B, _hB, hbound⟩ := sphereProduct_strip_actual_tame_bound D A
  have ho : IsOpen (Floer.openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
  have hy : ContDiffOn ℝ (∞ : ℕ∞ω) (sphereProductInclusion D ∘ stripMap u.map) Floer.openStrip :=
    ((sphereProductInclusion_contMDiff D).comp_contMDiffOn
      (u.smooth.mono (fun _ hz ↦ Ioo_subset_Icc_self hz))).contDiffOn
  have hv : ContinuousOn
      (fun z ↦ fderiv ℝ (sphereProductInclusion D ∘ stripMap u.map) z (1, 0)) Floer.openStrip :=
    (hy.continuousOn_fderiv_of_isOpen ho (by simp)).clm_apply continuousOn_const
  have hm := hv.aestronglyMeasurable (μ := volume) ho.measurableSet
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hm₂ : AEStronglyMeasurable
      (fun z ↦ ‖fderiv ℝ (sphereProductInclusion D ∘ stripMap u.map) z (1, 0)‖ ^ 2) ν :=
    (hv.norm.pow 2).aestronglyMeasurable (μ := volume) ho.measurableSet
  apply (u.finiteEnergy.const_mul B).mono' hm₂
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _), u.density_eq_tame_square hz]
  have hd : MDifferentiableAt 𝓘(ℝ, Point) Iₛ (stripMap u.map) z :=
    (u.smooth.mdifferentiableOn (by simp) z (Ioo_subset_Icc_self hz)).mdifferentiableAt
      (stripClosed_mem_nhds hz)
  have hc := mfderiv_comp z ((sphereProductInclusion_contMDiff D).mdifferentiableAt (by simp)) hd
  rw [mfderiv_eq_fderiv] at hc
  have heq : fderiv ℝ (sphereProductInclusion D ∘ stripMap u.map) z (1, 0) =
      mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) (stripMap u.map z)
        (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0)) :=
    DFunLike.congr_fun hc (1, 0)
  rw [heq]
  exact hbound z.2 (Ioo_subset_Icc_self hz) (stripMap u.map z) _

end JainFirst.Floer.V4
