module

public import JainFirst.Unconditional.NativeLimitUniqueness.DiscEnergyCore

/-!
# Positive captured mass of the original marked disc

The limiting density is evaluated in the original Cayley chart at the
disc's own marked point.  Its integral is the area of that same disc.
Combining this identity with native compact-core convergence supplies a
positive mass in one retained shrinking ball, with no change of reading.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeLimitUniqueness

open Floer Floer.V4 StripCompactness DiscCollarPreglueCloseness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "HP" => boundaryHalfPlane

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {x : HamiltonianChord A L₀ L₁} {upper : Bool} {v : ℂ → M} {area : ℝ}
  {w : ℕ → Strip A x x}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [BoundarylessManifold I M] [CompactSpace M] in
/-- Positive area on the actual half-plane excludes a constant reading.
This uses its literal density integral; no independent disc representative
or nonconstancy witness is assumed. -/
theorem halfPlane_nonconstant_of_positive_area
    (harea : (∫ z in HP, boundaryAreaDensity form v HP z) = area)
    (hpos : 0 < area) :
    ∃ z ∈ HP, ∃ z' ∈ HP, v z ≠ v z' := by
  by_contra hn
  have hzero : (0 : ℂ) ∈ HP := by simp [boundaryHalfPlane]
  have hconst : EqOn v (fun _ ↦ v 0) HP := by
    intro z hz
    by_contra hne
    exact hn ⟨z, hz, 0, hzero, hne⟩
  have hIntegral : (∫ z in HP, boundaryAreaDensity form v HP z) = 0 := by
    calc
      (∫ z in HP, boundaryAreaDensity form v HP z) = ∫ z in HP, (0 : ℝ) := by
        apply setIntegral_congr_fun
          (isClosed_le continuous_const Complex.continuous_im).measurableSet
        intro z hz
        simp only [boundaryAreaDensity, mfderivWithin_congr_of_mem hconst hz,
          mfderivWithin_const, ContinuousLinearMap.comp_zero]
        exact SmoothBundleForm.eval₂_zero_left form (v z) 0
      _ = 0 := by simp
  exact hpos.ne' (harea.symm.trans hIntegral)

/-- Positive disc area is captured inside one physical shrinking ball
whose centre and scale remain the fields of the supplied native reading. -/
theorem physicalDisc_positiveCore
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (w : ℕ → Strip A x x) (upper : Bool) (node scale : ℕ → ℝ)
    (hscale : ∀ n, 0 < scale n) (hscale₀ : Tendsto scale atTop (𝓝 0))
    (hv : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ v HP)
    (hval : ∀ K : Set ℂ, IsCompact K → K ⊆ HP →
      TendstoUniformlyOn
        (fun n z ↦ (w n).complexMap (boundaryAffine upper (node n) (scale n) z)) v atTop K)
    (hjet : ∀ K : Set ℂ, IsCompact K → K ⊆ HP → ∀ q : M,
      (∀ z ∈ K, v z ∈ (extChartAt I q).source) → ∀ k : ℕ,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (fun z ↦ extChartAt I q
          ((w n).complexMap (boundaryAffine upper (node n) (scale n) z))) HP)
        (iteratedFDerivWithin ℝ k (extChartAt I q ∘ v) HP) atTop K)
    (hI : IntegrableOn (boundaryAreaDensity form v HP) HP)
    (harea : (∫ z in HP, boundaryAreaDensity form v HP z) = area)
    (hpos : 0 < area) :
    ∃ radius > (0 : ℝ), ∀ᶠ n in atTop,
      area / 2 ≤ ∫ z in closedBall (boundaryAffine upper (node n) 1 0)
        (scale n * radius), (w n).complexDensity z := by
  let K (k : ℕ) := HP ∩ closedBall (0 : ℂ) ((k : ℝ) + 1)
  let mass (k : ℕ) := ∫ z in K k, boundaryAreaDensity form v HP z
  have hClosed : IsClosed HP := isClosed_le continuous_const Complex.continuous_im
  have hEx : Tendsto mass atTop (𝓝 area) := by
    have H := tendsto_integral_closedBall_nat (hI.integrable_indicator hClosed.measurableSet)
    simpa only [mass, K, setIntegral_indicator hClosed.measurableSet,
      integral_indicator hClosed.measurableSet, inter_comm, harea] using H
  obtain ⟨k, hk⟩ := (hEx.eventually (lt_mem_nhds (half_lt_self hpos))).exists
  have hCore := physicalDisc_coreMass_tendsto hω he he' w upper node scale hscale hscale₀ hv hval hjet
    ((isCompact_closedBall (0 : ℂ) ((k : ℝ) + 1)).inter_left hClosed) inter_subset_left
  refine ⟨(k : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [hCore.eventually (lt_mem_nhds hk)] with n hn
  apply hn.le.trans
  apply setIntegral_mono_set (w n).integrable_complexDensity.integrableOn
    (Eventually.of_forall (w n).complexDensity_nonneg)
  apply Eventually.of_forall
  rintro z ⟨ζ, hζ, rfl⟩
  rw [mem_closedBall, boundaryAffine_dist_same_node, abs_of_pos (hscale n)]
  exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hζ.2) (hscale n).le

end JainFirst.Unconditional.NativeLimitUniqueness
