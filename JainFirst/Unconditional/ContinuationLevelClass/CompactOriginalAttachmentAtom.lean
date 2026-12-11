module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalGraphInput
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMaximalAttachmentAtom
public import JainFirst.Unconditional.ContinuationBubbles.CompactSelectedWindowsSource
import all JainFirst.Unconditional.ContinuationBubbles.CompactBubbleExtractionData

/-! A positive original atom at a stored compact-chart attachment forces
an actual represented descendant. All graph, gauge, boundary, confinement,
Hamiltonian and disc-closure inputs are produced from the same compact
comparison and its actual maximum. A stored puncture is not identified
with a represented child without this argument. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  ContinuationRemovable StripCompactness StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 800000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Y" => (Dart E → Vec3)
local notation "I" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "IdGraph" => Diffeomorph.refl IG (R2 × X) ∞

/-- The actual compact family and original retained maximum discharge
all analytic and fixed-label premises of the generic original-atom
argument. The atom can be observed on any supplied strict refinement;
the descendant is represented in the same original maximum. -/
theorem CompactActualForestPacking.descendant_of_original_attachment_atom
    {Pminus Pplus : StripData Ω}
    (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
    {L₀ L₁ : Set X} {input output : C(ChordInterval,X)}
    {u : ℕ → ContinuationStrip (F.family.data b)
      (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
    {δc δe B χ : ℝ}
    {W : CompactForestLevelReadback Pminus Pplus u δc δe B χ}
    (A : CompactActualForestPacking W)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (parent : Fin A.size) {site : ℂ} (hSite : site ∈ A.packing.attachment parent)
    (ρ₀ : ℕ → ℕ) (hρ₀ : StrictMono ρ₀)
    (hB : ∀ᶠ n in atTop, (u (A.packing.subsequence n)).energy ≤ B)
    {η : ℝ} (hη : 0 < η)
    (hAtom : ∀ r > 0, ∀ᶠ n in atTop,
      η ≤ ∫ z in ball site r,
        affineDensityPullback (A.packing.center parent (ρ₀ n))
          (A.packing.scale parent (ρ₀ n))
          (continuationBubbleComplexDensity (u (A.packing.subsequence (ρ₀ n)))) z) :
    ∃ child : Fin A.size, child ≠ parent ∧
      Tendsto (fun n ↦ (A.packing.center child n-A.packing.center parent n)/
        (A.packing.scale parent n : ℂ)) atTop (𝓝 site) ∧
      Tendsto (fun n ↦ A.packing.scale child n/A.packing.scale parent n)
        atTop (𝓝 0) := by
  classical
  have hLower := hL
  have hUpper := hU
  obtain ⟨Br₀,hM₀,hBoundary₀,hCompact₀,hLag₀,hRange₀⟩ := hL
  obtain ⟨Br₁,hM₁,hBoundary₁,hCompact₁,hLag₁,hRange₁⟩ := hU
  let _ := hM₀
  let _ := hM₁
  let _ := hBoundary₀
  let _ := hBoundary₁
  let _ := hCompact₀
  let _ := hCompact₁
  let root := A.payload.root parent
  let s := W.ordered.centre root.1 ∘ A.τ ∘ A.retains.select
  have hq : root.2.val ∈ Floer.closedStrip :=
    (W.native_windows root.1).punctures_in_strip root.2.property
  have hClosed₀ : IsClosed (range Br₀.embedding) :=
    (isCompact_range hLag₀.isImmersion.contMDiff.continuous).isClosed
  have hClosed₁ : IsClosed (range Br₁.embedding) :=
    (isCompact_range hLag₁.isImmersion.contMDiff.continuous).isClosed
  apply frozen_actual_old_descendant_of_original_parent_atom hΩ
    A.gap A.payload A.retains A.maximal A.actual parent hSite ρ₀ hρ₀ IdGraph
    (compact_bubble_native_embedding (E := E)).isEmbedding
    (compact_bubble_native_embedding (E := E)).isImmersion
    (isometry_id.prodMap (sphereProductInclusion_isometry (Dart E)))
    (compact_bubble_graph_embedding (E := E)).isImmersion
    (contDiff_snd : ContDiff ℝ 1 (Prod.snd : R2 × Y → Y))
    hLag₀ hLag₁ hClosed₀ hClosed₁ hq
    (isCompact_univ : IsCompact (univ : Set X))
    (fun _ ↦ mapsTo_univ _ _)
    (A.identity_graph_input F b rfl root.1 root.2.val)
    (compact_selected_hamiltonian_eq_at_clamped_length F b)
    (fun _ _ ↦ rfl)
    (Eventually.of_forall fun _ _ _ ↦ rfl)
    ?_ ?_ hB hη hAtom
  · apply Eventually.of_forall
    intro n z _hz
    constructor
    · intro hz
      change selectedBubbleWindowMap u A.packing.subsequence s n (L z) ∈ Br₀.support
      rw [hRange₀]
      exact compact_bubble_window_trace u A.packing.subsequence s n z false hz
    · intro hz
      change selectedBubbleWindowMap u A.packing.subsequence s n (L z) ∈ Br₁.support
      rw [hRange₁]
      exact compact_bubble_window_trace u A.packing.subsequence s n z true hz
  · intro top
    have hBrane : CompactRemovalBraneAt (if top then L₁ else L₀) := by
      cases top
      · exact hLower
      · exact hUpper
    have h : SelectedDiscClosure (hΩ).isNondegenerate (W.datum root.1) IdGraph
        (L (LInv root.2.val)) univ top (if top then L₁ else L₀) (if top then L₁ else L₀) :=
      compact_identity_selected_disc_closure (W.datum root.1)
        (K := univ) isCompact_univ (q := L (LInv root.2.val)) top hBrane
    change SelectedDiscClosure (hΩ).isNondegenerate (W.datum root.1) IdGraph
      (L (LInv root.2.val)) univ top
      (if top then Br₁.support else Br₀.support) (if top then L₁ else L₀)
    intro Γ
    simpa only [hRange₀,hRange₁] using (h (Γ := Γ))

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.descendant_of_original_attachment_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.descendant_of_original_attachment_atom
