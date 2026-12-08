module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestConstruction
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalPackingResidual
import all JainFirst.StripCompactnessRescaling
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadMaximalResidualSmall

/-! Actual attaching points lie in the source domain of their ancestor.
For a boundary ancestor this is obtained from the literal signed strip
fence, even when the child center itself is a deleted test point. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles
open Floer StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

theorem PhysicalAffinePacking.exists_native_test_point
    (P : PhysicalAffinePacking u δ N) (i : Fin N) :
    ∃ w : ℂ, w ∈ P.domain i \ (P.attachment i : Set ℂ) := by
  have hInf : (range (fun n : ℕ ↦ (n : ℂ))).Infinite :=
    infinite_range_of_injective fun _ _ h ↦ by exact_mod_cast h
  have hs : range (fun n : ℕ ↦ (n : ℂ)) ⊆ P.domain i := by
    rcases P.domain_native i with h | h
    · rw [h]; exact subset_univ _
    · rw [h]
      rintro _ ⟨n,rfl⟩
      change 0 ≤ (n : ℂ).im
      simp
  by_contra! h
  apply hInf ((P.attachment i).finite_toSet.subset ?_)
  intro w hw
  by_contra hn
  exact h w ⟨hs hw,hn⟩

/-- Even if the center is a puncture of the child, any single genuine
regular child test point in the original strip has the very same limiting
coordinate in the parent. Closure of the signed fence puts that coordinate
in the parent's actual plane or half-plane. -/
theorem PhysicalAffinePacking.ancestor_attachment_in_domain
    (P : PhysicalAffinePacking u δ N) {i j : Fin N} {z : ℂ}
    (hFence : NativeAffineSourceFence (P.center j) (P.scale j) (P.domain j))
    (hScale : NativeScaleBelow P.scale i j)
    (hCenter : Tendsto (fun n ↦ (P.center i n - P.center j n) / (P.scale j n : ℂ))
      atTop (𝓝 z)) :
    z ∈ P.domain j := by
  obtain ⟨w,hw⟩ := P.exists_native_test_point i
  rw [← iUnion_trimmedBubbleDomain] at hw
  obtain ⟨m,hm⟩ := mem_iUnion.1 hw
  have hStrip : ∀ᶠ n in atTop, P.center i n + (P.scale i n : ℂ)*w ∈ complexStrip := by
    filter_upwards [P.native_test m i] with n hn
    have hs : equivRealProdCLM (P.center i n + (P.scale i n : ℂ)*w) ∈ closedStrip :=
      hn ⟨_,⟨w,hm,rfl⟩,rfl⟩
    exact hs
  have hRatio : Tendsto (fun n ↦ ((P.scale i n / P.scale j n : ℝ) : ℂ)) atTop (𝓝 0) := by
    exact_mod_cast (Complex.continuous_ofReal.continuousAt.tendsto.comp hScale)
  have hlim : Tendsto (fun n ↦ (P.center i n + (P.scale i n : ℂ)*w - P.center j n) /
      (P.scale j n : ℂ)) atTop (𝓝 z) := by
    have h := hCenter.add (hRatio.mul tendsto_const_nhds (b := w))
    rw [zero_mul,add_zero] at h
    apply h.congr'
    filter_upwards [P.scale_nonzero j] with n hn
    have hc : (P.scale j n : ℂ) ≠ 0 := by exact_mod_cast hn
    simp only [Complex.ofReal_div]
    field_simp
    ring
  exact P.domain_closed j |>.mem_of_tendsto hlim (hStrip.mono fun n hz ↦ hFence n _ hz)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_native_test_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_native_test_point

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.ancestor_attachment_in_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.ancestor_attachment_in_domain
