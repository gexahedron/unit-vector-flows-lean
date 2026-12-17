module

public import JainFirst.Floer.FixedTransitionLimit
public import JainFirst.Floer.ContinuationFamilies
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedSmoothFamily
public import JainFirst.Pairwise.NativeRelativeContinuationMovingCurvature
public import JainFirst.Pairwise.NativeRelativeContinuationMovingTracks
import all JainFirst.Floer.FixedTransitionLimit
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.ContinuationPlanarCollar
import all JainFirst.Floer.ContinuationCurvature
import all JainFirst.Floer.ContinuationEnergy
import all JainFirst.Floer.PlanarGraphContinuation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.BigOperators.Fin

/-! The two source measures have different exceptional sets. Use the same scalar parameter and the same confined maps in both integrals. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Interval Manifold Topology

namespace JainFirst.Unconditional.MovingTransitionIntegral

open Floer Floer.FixedTransition Floer.PlanarGraphContinuation
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationMoving
  ContinuationHomotopySmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "Plane" => ℝ × ℝ
local notation "PathM" => C(ChordInterval, M)
local notation "Projection" => C^∞⟮I, M; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯

def termAt (π : Projection) (σ₀ σ₁ ρ : ℝ → ℝ) (D : ContinuationData form)
    (w : Plane → M) : ℝ :=
  (∫ s : ℝ, deriv ρ s * primitive σ₀ σ₁ (π (w (s,0))).1) -
    ∫ z in openStrip, D.curvature z (w z)

theorem termAt_native (π : Projection) (σ₀ σ₁ ρ : ℝ → ℝ)
    (u : ContinuationStrip D lower upper input output) :
    termAt π σ₀ σ₁ ρ D (stripMap u.map) = transition π σ₀ σ₁ ρ u := rfl

theorem scalar_limit {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] {μ : Measure X}
    {S A Z : Set X} (hS : MeasurableSet S) (hvol : μ S ≠ ⊤)
    (hSA : S ⊆ A) (hA : IsCompact A) (hZ : μ Z = 0)
    {C : Set M} (hC : IsCompact C)
    {a : ℕ → ℝ} {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    (f : ℝ → X → M → ℝ)
    (hf : Continuous (fun p : (ℝ × X) × M ↦ f p.1.1 p.1.2 p.2))
    (v : ℕ → X → M) (u : X → M)
    (hv : ∀ n, Continuous (v n)) (hc : ∀ n, MapsTo (v n) S C)
    (ht : ∀ x ∈ S, x ∉ Z → Tendsto (fun n ↦ v n x) atTop (𝓝 (u x))) :
    Tendsto (fun n ↦ ∫ x in S, f (a n) x (v n x) ∂μ) atTop
      (𝓝 (∫ x in S, f a₀ x (u x) ∂μ)) := by
  obtain ⟨B, hB⟩ := ((ha.isCompact_insert_range.prod hA).prod hC).exists_bound_of_continuousOn hf.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ B) (fun n ↦ ?_)
    (integrableOn_const hvol) (fun n ↦ ?_) ?_
  · exact (hf.comp ((continuous_const.prodMk continuous_id).prodMk (hv n))).aestronglyMeasurable
  · exact ae_restrict_of_forall_mem hS fun x hx ↦ hB ((a n,x), v n x)
      ⟨⟨mem_insert_of_mem _ (mem_range_self n),hSA hx⟩,hc n hx⟩
  · filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae
      (measure_eq_zero_iff_ae_notMem.mp hZ)] with x hx hx'
    exact (hf.tendsto ((a₀,x),u x)).comp ((ha.prodMk_nhds tendsto_const_nhds).prodMk_nhds (ht x hx hx'))


end JainFirst.Unconditional.MovingTransitionIntegral
