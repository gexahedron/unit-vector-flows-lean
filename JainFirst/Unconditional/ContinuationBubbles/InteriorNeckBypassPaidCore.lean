module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentEstimate
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! A band may intersect tails of old bubble charts.
Exact fixed-core and growing-paid-energy limits absorb those overlaps
without asserting that any old bubble contributes zero total area. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000

/-- Choose one fixed paid core whose mass is close to that of all old
represented charts. Every original test in the residual domain avoiding
that core can include arbitrary portions of the growing old footprint:
only the small *difference* of the two accounted energies is added. -/
theorem exists_fixed_paid_core_absorbs_native_tail_overlap
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : ℕ → X → ℝ} (hg : ∀ n, Integrable (g n) μ) (hg₀ : ∀ n z, 0 ≤ g n z)
    {old allowed : ℕ → Set X} (hOldMeas : ∀ n, MeasurableSet (old n))
    {core : ℕ → ℕ → Set X} (hCoreMeas : ∀ m n, MeasurableSet (core m n))
    (hCoreOld : ∀ m, ∀ᶠ n in atTop, core m n ⊆ old n)
    {E : ℝ} {energy : ℕ → ℝ}
    (hOld : Tendsto (fun n ↦ ∫ z in old n,g n z ∂μ) atTop (𝓝 E))
    (hCore : ∀ m, Tendsto (fun n ↦ ∫ z in core m n,g n z ∂μ) atTop (𝓝 (energy m)))
    (hExhaust : Tendsto energy atTop (𝓝 E))
    (hResidual : Tendsto (fun n ↦ ∫ z in allowed n \ old n,g n z ∂μ) atTop (𝓝 0))
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ m : ℕ, ∀ {T : ℕ → Set X},
      (∀ᶠ n in atTop, T n ⊆ allowed n) →
      (∀ᶠ n in atTop, Disjoint (T n) (core m n)) →
      ∀ᶠ n in atTop, (∫ z in T n,g n z ∂μ) < θ := by
  obtain ⟨m,hm⟩ :=
    (hExhaust.eventually (Ioi_mem_nhds (show E-θ/4 < E by linarith))).exists
  have hTail : ∀ᶠ n in atTop,
      (∫ z in old n,g n z ∂μ) - (∫ z in core m n,g n z ∂μ) < θ/2 :=
    ((hOld.sub (hCore m)).eventually
      (Iio_mem_nhds (show E-energy m < θ/2 by
        change E-θ/4 < energy m at hm
        linarith)))
  have hR : ∀ᶠ n in atTop, (∫ z in allowed n \ old n,g n z ∂μ) < θ/2 :=
    hResidual.eventually (Iio_mem_nhds (half_pos hθ))
  refine ⟨m,?_⟩
  intro T hTA hTC
  filter_upwards [hCoreOld m,hTail,hR,hTA,hTC] with n hCO hT hR hTA hTC
  have hIncl : T n ⊆ (allowed n \ old n) ∪ (old n \ core m n) := by
    intro z hz
    by_cases ho : z ∈ old n
    · exact Or.inr ⟨ho,fun hc ↦ Set.disjoint_left.1 hTC hz hc⟩
    · exact Or.inl ⟨hTA hz,ho⟩
  have hDis : Disjoint (allowed n \ old n) (old n \ core m n) :=
    Set.disjoint_left.2 fun _ hRO hOC ↦ hRO.2 hOC.1
  have hM := setIntegral_mono_set (μ := μ) (hg n).integrableOn (Eventually.of_forall (hg₀ n))
    hIncl.eventuallySubset
  rw [setIntegral_union hDis ((hOldMeas n).diff (hCoreMeas m n))
      (hg n).integrableOn (hg n).integrableOn,
    setIntegral_sdiff (hCoreMeas m n) (hg n).integrableOn hCO] at hM
  linarith

/-- A fixed clean lens test need only avoid *each fixed* old core
eventually. No unjustified claim of avoidance of the growing old
trim of the same sequence index is needed. -/
theorem tendsto_native_mass_zero_of_fixed_paid_core_avoidance
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : ℕ → X → ℝ} (hg : ∀ n, Integrable (g n) μ) (hg₀ : ∀ n z, 0 ≤ g n z)
    {old allowed : ℕ → Set X} (hOldMeas : ∀ n, MeasurableSet (old n))
    {core : ℕ → ℕ → Set X} (hCoreMeas : ∀ m n, MeasurableSet (core m n))
    (hCoreOld : ∀ m, ∀ᶠ n in atTop, core m n ⊆ old n)
    {E : ℝ} {energy : ℕ → ℝ}
    (hOld : Tendsto (fun n ↦ ∫ z in old n,g n z ∂μ) atTop (𝓝 E))
    (hCore : ∀ m, Tendsto (fun n ↦ ∫ z in core m n,g n z ∂μ) atTop (𝓝 (energy m)))
    (hExhaust : Tendsto energy atTop (𝓝 E))
    (hResidual : Tendsto (fun n ↦ ∫ z in allowed n \ old n,g n z ∂μ) atTop (𝓝 0))
    {T : ℕ → Set X} (hTA : ∀ᶠ n in atTop, T n ⊆ allowed n)
    (hTC : ∀ m, ∀ᶠ n in atTop, Disjoint (T n) (core m n)) :
    Tendsto (fun n ↦ ∫ z in T n,g n z ∂μ) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun θ hθ ↦ Eventually.of_forall fun n ↦
    hθ.trans_le (integral_nonneg (hg₀ n)),fun θ hθ ↦ ?_⟩
  obtain ⟨m,hm⟩ := exists_fixed_paid_core_absorbs_native_tail_overlap
    hg hg₀ hOldMeas hCoreMeas hCoreOld hOld hCore hExhaust hResidual hθ
  exact hm hTA (hTC m)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_fixed_paid_core_absorbs_native_tail_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_fixed_paid_core_absorbs_native_tail_overlap

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.tendsto_native_mass_zero_of_fixed_paid_core_avoidance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.tendsto_native_mass_zero_of_fixed_paid_core_avoidance
