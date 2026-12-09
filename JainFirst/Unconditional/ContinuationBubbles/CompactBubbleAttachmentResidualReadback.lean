module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentResidualRoot
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentResidualDescendant

/-! The positive probe retains its measured neck-relative scale, and
a mark proved along the genuine terminal ray is the already packed
mark of that same chart. Nothing here declares a probe separated
or changes which curve a packed node represents. -/

@[expose] public noncomputable section

open Bornology Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7600000

local notation "R2" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {p : R2} {lo hi K : Set M} {v : ℂ → M} {S : Set ℂ}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

/-- On either native affine domain the terminal mark is characterized
by convergence along the positive real ray of that same physical map. -/
theorem FrozenPayloadOnChart.mark_along_real_ray
    (T : FrozenPayloadOnChart D p lo hi K v S) :
    Tendsto (fun r : ℝ ↦ v (r : ℂ)) atTop (𝓝 T.payload.attachmentValue) := by
  have hR (b : NativeFrozenBubblePayload D p lo hi) :
      Tendsto (fun r : ℝ ↦ (r : ℂ)) atTop b.markFilter := by
    cases b
    · exact compact_neck_real_ray_cocompact
    · exact compact_neck_real_ray_halfPlane
  exact T.mark.comp (hR T.payload)

/-- Matching the real ray of the exact chosen chart gives the frozen
payload's original marked value, not merely an equal-energy payload. -/
theorem FrozenPayloadOnChart.mark_eq_of_readback_real_ray
    (T : FrozenPayloadOnChart D p lo hi K v S)
    {w : ℂ → M} {y : M} (hMap : EqOn v w S)
    (hRay : Tendsto (fun r : ℝ ↦ w (r : ℂ)) atTop (𝓝 y)) :
    T.payload.attachmentValue = y := by
  have h : ∀ r : ℝ, (r : ℂ) ∈ S := by
    intro r
    rw [T.domain]
    cases T.payload
    · exact mem_univ _
    · change 0 ≤ (r : ℂ).im
      simp
  exact tendsto_nhds_unique (T.mark_along_real_ray.congr fun r ↦ hMap (h r)) hRay

/-- Transport the verified compact alternative to the mark of the
payload that was actually packed. On the probe branch the original
charge is unchanged. -/
theorem FrozenPayloadOnChart.mark_or_original_charge
    (T : FrozenPayloadOnChart D p lo hi K v S)
    {w : ℂ → M} {x y : M} (hMap : EqOn v w S)
    (hRay : Tendsto (fun r : ℝ ↦ w (r : ℂ)) atTop (𝓝 y))
    {C : Prop} (h : x = y ∨ C) :
    x = T.payload.attachmentValue ∨ C := by
  exact h.imp (fun hxy ↦ hxy.trans (T.mark_eq_of_readback_real_ray hMap hRay).symm) id

/-- The raw charged probe has a literal positive width and belongs to
the original selected physical sequence. Positivity and actual shrink
are consequences of the two annular radius bounds, not extra data.
Neither relative width ratio is sharpened to a vanishing limit here. -/
theorem OriginalSelectedNeckCharge.exists_literal_probe_scale
    {u : ℕ → ContinuationStrip D lower upper input output}
    {σ : ℕ → ℕ} {s : ℕ → ℝ} {A : ℂ → R2}
    {annulus : ℂ → ℝ → ℝ → Set ℂ} {probe : ℂ → ℂ → Set ℂ}
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ} {a b : ℝ}
    (h : OriginalSelectedNeckCharge u σ s A annulus probe c ε ρ a b)
    (hAnn : ∀ c α β z, z ∈ annulus c α β → α ≤ ‖z-c‖ ∧ ‖z-c‖ ≤ β)
    (hε : ∀ n, 0 < ε n) (ha : 0 < a) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    {q : ℂ} (hc : Tendsto c atTop (𝓝 q)) :
    ∃ δ > 0, ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ (z : ℕ → ℂ) (d : ℕ → ℝ),
      (∀ n, z n ∈ annulus (c (τ n)) (ε (τ n)*a/2) (2*(ρ (τ n)*b))) ∧
      (∀ n, d n = ‖z n-c (τ n)‖ ∧ 0 < d n ∧ ε (τ n)*a/2 ≤ d n ∧ d n ≤ 2*(ρ (τ n)*b)) ∧
      Tendsto d atTop (𝓝 0) ∧ Tendsto z atTop (𝓝 q) ∧
      ∀ᶠ n in atTop,
        let U := originalNeckProbeFootprint A (s (τ n)) (probe (c (τ n)) (z n))
        U ⊆ closedStrip ∧ δ ≤ ∫ x in U, continuationDensity D (u ((σ ∘ τ) n)).map x := by
  obtain ⟨δ,hδ,τ,hτ,z,hz,hMass⟩ := h
  let d := fun n ↦ ‖z n-c (τ n)‖
  have hR (n : ℕ) := hAnn _ _ _ _ (hz n)
  have hBound : Tendsto (fun n ↦ 2*(ρ (τ n)*b)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,zero_mul,mul_zero] using (((hρ₀.comp hτ.tendsto_atTop).mul_const b).const_mul 2)
  have hd : Tendsto d atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hR n).2) hBound
  have hz' : Tendsto (fun n ↦ z n-c (τ n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hd
  have hz₀ : Tendsto z atTop (𝓝 q) := by
    simpa only [Function.comp_apply,zero_add,sub_add_cancel] using hz'.add (hc.comp hτ.tendsto_atTop)
  exact ⟨δ,hδ,τ,hτ,z,d,hz,fun n ↦ ⟨rfl,(half_pos (mul_pos (hε _) ha)).trans_le (hR n).1,
    (hR n).1,(hR n).2⟩,hd,hz₀,hMass⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadOnChart.mark_along_real_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadOnChart.mark_along_real_ray

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadOnChart.mark_eq_of_readback_real_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadOnChart.mark_eq_of_readback_real_ray

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadOnChart.mark_or_original_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadOnChart.mark_or_original_charge

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.OriginalSelectedNeckCharge.exists_literal_probe_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.OriginalSelectedNeckCharge.exists_literal_probe_scale
