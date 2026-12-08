module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadGap
public import JainFirst.Unconditional.ContinuationBubbles.MaximalPhysicalPacking

/-! Native extraction confines the entire terminal map. The all-payloads
root gap then supplies the genuine area-gap field of a physical packing,
provided its area is the original terminal map area. -/

@[expose] public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "R2" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The original selected terminal theorem confines the complete sphere
or disc, not merely a marked point. Thus it lies in the quantified class
of the uniform gap, with its original energy bound unchanged. -/
theorem native_selected_physical_payload_confined
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (D : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮(𝓘(ℝ,R2).prod I),(𝓘(ℝ,R2).prod I)⟯ (R2 × M))
    (e : R2 × M → W) (K lower upper : Set M)
    (w : ℕ → ℂ → R2 × M) (p : R2) (A : ℝ)
    (h : SelectedNativePhysicalBubbleOn D G e K (fun top ↦ if top then upper else lower) w p A) :
    ∃ b : NativeFrozenBubblePayload D p lower upper,
      b.area ≤ A ∧ b.Confined K ∧ b.attachmentValue ∈ K := by
  rcases h with ⟨_,_,_,_,_,hs | hd⟩
  · rcases hs with ⟨_,s,_,hn,ha,hA,_,_,hK,_,_⟩
    exact ⟨.sphere s hn ha,hA,hK,hK OnePoint.infty⟩
  · rcases hd with ⟨top,hp,Γ,_,hd,_,_⟩
    have hp' : p.2 = if top then 1 else 0 := hp
    simp only [ContinuousLinearEquiv.apply_symm_apply] at hd
    rcases hd with ⟨d,hn,ha,hA,_,_,_,_,hK⟩
    exact ⟨.disc top hp' d hn ha,hA,hK,hK (by simp)⟩

/-- The packing gap can be assigned without a minimum over the curves
already selected into that packing. The input gap was chosen over all
possible physical payloads at the finite original roots. -/
theorem frozen_payload_gap_for_packing
    {ι : Type} {D : ι → ContinuationData form} {p : ι → R2} {K lower upper : ι → Set M}
    {η : ℝ}
    (hGap : ∀ i (b : NativeFrozenBubblePayload (D i) (p i) (lower i) (upper i)),
      b.Confined (K i) → η ≤ b.area)
    {N : ℕ} (root : Fin N → ι)
    (b : ∀ j, NativeFrozenBubblePayload (D (root j)) (p (root j)) (lower (root j)) (upper (root j)))
    (hK : ∀ j, (b j).Confined (K (root j)))
    (domain : Fin N → Set ℂ) (map : Fin N → ℂ → M)
    (hArea : ∀ j, (b j).area = ∫ z in domain j, boundaryAreaDensity form (map j) (domain j) z) :
    ∀ j, η ≤ ∫ z in domain j, boundaryAreaDensity form (map j) (domain j) z :=
  fun j ↦ (hGap (root j) (b j) (hK j)).trans_eq (hArea j)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_selected_physical_payload_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_selected_physical_payload_confined

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.frozen_payload_gap_for_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.frozen_payload_gap_for_packing
