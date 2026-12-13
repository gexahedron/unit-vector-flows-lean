module

public import JainFirst.Unconditional.CompactCompositionFrames.Sections
public import JainFirst.Unconditional.CompactCompositionInverse.Stationary
import all JainFirst.Analysis.SpatialChartMixedDifferential

/-! Differentiation in the displacement variable commutes uniformly with the zero-perturbation limit on compact sets of first jets. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactCompositionInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.NativeInterface JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {P : StripData form} {L₀ L₁ : Set M} {δ : ℝ}

local notation "Jet" => E × E × E
local notation "Endo" => E →L[ℝ] E
local notation "Symbol" => Lp ((E × E × E) →L[ℝ] E) ∞ ν


theorem compact_parameter_limit {Z V : Type} [MetricSpace Z] [NormedAddCommGroup V]
    {K : Set Z} (hK : IsCompact K) (f : ℝ × Z → V)
    (hc : ∀ t, ∀ z ∈ K, ContinuousAt f (t,z))
    {a : ℝ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ T in atTop, ∀ z ∈ K, ‖f (a T,z) - f (0,z)‖ ≤ ε := by
  intro ε hε
  let S := Icc (-1 : ℝ) 1 ×ˢ K
  have hu : UniformContinuousOn f S :=
    (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous fun q hq ↦
      (hc q.1 q.2 hq.2).continuousWithinAt
  obtain ⟨r,hr,h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  have hz : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) zero_lt_one
  filter_upwards [ha.eventually (ball_mem_nhds (0 : ℝ) hr),
    ha.eventually hz] with T ht ht'
  intro z hzk
  rw [← dist_eq_norm]
  exact (h (x := (a T,z)) ⟨ht',hzk⟩ (y := (0,z)) ⟨⟨by norm_num,zero_le_one⟩,hzk⟩
    (by rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]; exact ht)).le

theorem vertical_limit {Z U V : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set Z} (hK : IsCompact K)
    (H : U × Z × V → V) (p : ℝ → U) (hp : Continuous p)
    (hH : ∀ u, ∀ z ∈ K, ContDiffAt ℝ ∞ H (u,z,0))
    {a : ℝ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ T in atTop, ∀ z ∈ K,
      ‖fderiv ℝ (fun x ↦ H (p (a T),z,x)) 0 -
        fderiv ℝ (fun x ↦ H (p 0,z,x)) 0‖ ≤ ε := by
  let v := (ContinuousLinearMap.inr ℝ U (Z × V)).comp (ContinuousLinearMap.inr ℝ Z V)
  let f (q : ℝ × Z) := (fderiv ℝ H (p q.1,q.2,0)).comp v
  have hc (t : ℝ) (z : Z) (hz : z ∈ K) : ContinuousAt f (t,z) := by
    have hh := ((hH (p t) z hz).fderiv_right (m := ∞) (by simp)).continuousAt
    have hp' : Continuous (fun q : ℝ × Z ↦ (p q.1,q.2,(0 : V))) :=
      (hp.comp continuous_fst).prodMk (continuous_snd.prodMk continuous_const)
    exact (hh.comp (x := (t,z)) hp'.continuousAt).clm_comp continuousAt_const
  have he (t : ℝ) (z : Z) (hz : z ∈ K) :
      fderiv ℝ (fun x ↦ H (p t,z,x)) 0 = f (t,z) := by
    have hd : HasFDerivAt (fun x : V ↦ (p t,z,x)) v 0 := by
      exact
        (hasFDerivAt_insertFibre (p t) (z,(0 : V))).comp (0 : V) (hasFDerivAt_insertFibre z 0)
    exact (((hH (p t) z hz).differentiableAt (by simp)).hasFDerivAt.comp (0 : V) hd).fderiv
  intro ε hε
  filter_upwards [compact_parameter_limit hK f hc ha ε hε] with T ht z hz
  rw [he _ _ hz,he _ _ hz]
  exact ht z hz

end JainFirst.Unconditional.CompactCompositionInverse
