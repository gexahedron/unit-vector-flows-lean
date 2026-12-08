module

public import JainFirst.Unconditional.ContinuationBubbles.CompactSelectedWindowsBlowup
public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsNormalization
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleExtractionData

/-! Hofer scales on the actual compact selected physical graphs. This is
the same sequence and horizontal reindexing, including a signed escaping
level, and the same native target embedding for every further limit. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  ContinuationCentralSmallEnergy ContinuationRemovable StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5700000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "I" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "ι" => sphereProductInclusion (Dart E)
local notation "Y" => (Dart E → Vec3)
local notation "R2" => (ℝ × ℝ)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I
local notation "L" => Complex.equivRealProdCLM

variable {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input output : C(ChordInterval, Dart E → UnitSphere)}

theorem compact_bubble_graph_embedding :
    IsSmoothEmbedding IG 𝓘(ℝ,R2 × Y) ∞ (Prod.map (id : R2 → R2) ι) :=
  fixed_physical_graph_smoothEmbedding compact_bubble_native_embedding

/-- A genuine point of the selected finite concentration set gives
expanding normalized embedded graph windows on a strict refinement of
exactly the selected physical sequence. -/
theorem exists_compact_selected_normalized_scales
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters)
    (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    {σ : ℕ → ℕ} {a : ℕ → ℝ} {δ : ℝ} {K : Set X} {Z : Finset R2} {v : R2 → X}
    (h : NativeSelectedBubbleWindows u σ a δ K Z v) {p : R2} (hp : p ∈ Z) :
    let e : R2 × X → R2 × Y := Prod.map id ι
    let g := compactSelectedPhysicalGraph u σ a
    ∃ (τ : ℕ → ℕ) (c : ℕ → ℂ) (ε R : ℕ → ℝ),
      StrictMono τ ∧ (∀ n, c n ∈ complexStrip) ∧ (∀ n, 0 < ε n) ∧
      Tendsto c atTop (𝓝 (Complex.equivRealProdCLM.symm p)) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto R atTop atTop ∧ Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        ε n * ‖fderivWithin ℝ (e ∘ g (τ n)) complexStrip (c n)‖ = 1 ∧
        ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
          ε n * ‖fderivWithin ℝ (e ∘ g (τ n)) complexStrip y‖ ≤ 2 := by
  obtain ⟨τ,x,hτ,hx,hxlim,hblow⟩ := compact_selected_bubble_window_gradient_blowup F b u h hp
  let e : R2 × X → R2 × Y := Prod.map id ι
  let g (n : ℕ) := e ∘ compactSelectedPhysicalGraph u σ a n
  let C := closedBall p 1 ×ˢ (ι '' (univ : Set X))
  have hC : IsCompact C :=
    (isCompact_closedBall _ _).prod (isCompact_univ.image compact_bubble_native_embedding.isEmbedding.continuous)
  have hg (n : ℕ) : ContDiffOn ℝ ∞ (g n) complexStrip := contMDiffOn_iff_contDiffOn.1
    (compact_bubble_graph_embedding.isImmersion.contMDiff.comp_contMDiffOn
      (compact_bubble_window_graph_smooth u σ a n))
  have hConf : ∀ᶠ n in atTop, MapsTo (g n) (complexStrip ∩ L ⁻¹' ball p 1) C := by
    apply Eventually.of_forall
    intro n z hz
    exact ⟨ball_subset_closedBall hz.2,mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨ρ,c,ε,R,_,hρ,hcS,hε,hc,hε₀,hR,hShrink,hScale⟩ :=
    exists_normalized_selected_window_graph_scales u σ a hτ hx hxlim hblow hg
      (contDiff_snd : ContDiff ℝ 1 (Prod.snd : R2 × Y → Y)) hC
      (Eventually.of_forall fun _ _ _ ↦ rfl) hConf
  exact ⟨ρ,c,ε,R,hρ,hcS,hε,hc,hε₀,hR,hShrink,hScale⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_bubble_graph_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_bubble_graph_embedding

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_selected_normalized_scales' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_selected_normalized_scales
