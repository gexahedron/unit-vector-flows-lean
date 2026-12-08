module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceSharedOffset
public import JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
public import JainFirst.Analysis.BoundedOpenComposition

/-! The exact original offset on the same supplied spatial tube,
derived from the true compact support of its physical centre residual.
There is no older completed section or alternate tube in this construction. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear

open Floer NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)

variable {E Z H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- The zeroth coefficient at the centre is the genuine frame read
of the original residual. It is not assumed to vanish inside support. -/
theorem supplied_spatial_pair_zeroth_at_centre
    (A : StripData form) (S : SpatialStripTube I (M := M) δ planes)
    {z : Point} (hz : z ∈ openStrip) :
    S.pairZerothResidualInFrame A z 0 = S.frame 0 z (stripResidual A (S.map 0) z) := by
  have hjet : ((0 : StripW1p δ planes 4).val : Point → E × E × E) =ᵐ[μ]
      stripJet δ (fun _ : Point ↦ (0 : E)) :=
    (Lp.coeFn_zero (E × E × E) 4 (volume.restrict Floer.openStrip)).trans
      (Eventually.of_forall fun z ↦ by simp [stripJet]; rfl)
  have h := S.frame_stripResidual_eq_pairCoefficients A S.zero_mem_core
    (fun _ ↦ 0) contDiffOn_const hjet hz
  simpa only [fderivWithin_const_apply, zero_apply, map_zero, zero_add] using h.symm

variable [FiniteDimensional ℝ E]

/-- A compactly supported genuine centre residual produces weighted L⁴
offset membership for exactly S, for the retained weight and measure. -/
theorem exists_supplied_spatial_weighted_centre_offset
    (A : StripData form) (S : SpatialStripTube I (M := M) δ planes)
    (bg : Point →ᵇ Z) (U : Set Z) (hBg : bg ∈ boundedCompositionDomain U)
    (F : Z × E → E) (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 S.radius))
    (hCoe : ∀ z ∈ openStrip, F (bg z,0) = S.pairZerothResidualInFrame A z 0)
    (K : Set Point) (hK : IsCompact K)
    (hSupp : ∀ z ∈ openStrip, z ∉ K → stripResidual A (S.map 0) z = 0) :
    ∃ e : StripLp (E := E) 4,
      (e : Point → E) =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) • F (bg z,0) := by
  let g : Point → E := fun z ↦ Real.exp (δ * |z.1|) • F (bg z,0)
  have hArg : MapsTo (fun z : Point ↦ (bg z, (0 : E))) univ (U ×ˢ ball 0 S.radius) := by
    intro z _
    exact ⟨hBg (subset_closure (mem_range_self z)), mem_ball_self S.radius_pos⟩
  have hg : Continuous g := by
    have hC : Continuous (fun z : Point ↦ F (bg z, 0)) :=
      continuousOn_univ.1 <| hF.continuousOn.comp
        (bg.continuous.prodMk continuous_const).continuousOn hArg
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)).smul hC
  have hZero (z : Point) (hz : z ∈ openStrip) (hzK : z ∉ K) : g z = 0 := by
    change Real.exp (δ * |z.1|) • F (bg z,0) = (0:E)
    rw [hCoe z hz, supplied_spatial_pair_zeroth_at_centre A S hz, hSupp z hz hzK, map_zero, smul_zero]
  exact exists_stripLp_of_continuous_eq_zero_outside_compact hK hg hZero

end JainFirst.Unconditional.DiscNonlinear

/-- info: 'JainFirst.Unconditional.DiscNonlinear.supplied_spatial_pair_zeroth_at_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.supplied_spatial_pair_zeroth_at_centre

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_supplied_spatial_weighted_centre_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.exists_supplied_spatial_weighted_centre_offset
