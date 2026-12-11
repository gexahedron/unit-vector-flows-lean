module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalGraphInput
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalPlaneAttachmentFill
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalBoundaryAttachmentFill
public import JainFirst.Unconditional.ContinuationBubbles.CompactSelectedWindowsSource
import all JainFirst.Unconditional.ContinuationBubbles.CompactBubbleExtractionData
import all JainFirst.Unconditional.ContinuationLevelClass.NativeForestNearestRows

/-! Whole original compact-chart values away from actual represented
children. The identity graph, original fixed boundary labels and terminal
disc closure discharge the existing plane and boundary filling theorems.
Nearest-source rows then replace the geometric exceptional set by the
literal direct-child sites. Every original selector, center and signed
scale is retained; no separate image estimate is assumed. -/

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

/-- The original actual compact maximum converges locally uniformly
away from the sites with represented descendants. Both native plane and
signed boundary chart shapes are covered, on the original clock. -/
theorem CompactActualForestPacking.values_away_from_represented_sites
    {Pminus Pplus : StripData Ω}
    (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
    {L₀ L₁ : Set X} {input output : C(ChordInterval,X)}
    {u : ℕ → ContinuationStrip (F.family.data b)
      (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
    {δc δe B χ : ℝ}
    {W : CompactForestLevelReadback Pminus Pplus u δc δe B χ}
    (A : CompactActualForestPacking W)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (parent : Fin A.size)
    (hB : ∀ᶠ n in atTop, (u (A.packing.subsequence n)).energy ≤ B) :
    TendstoLocallyUniformlyOn
      (nativeOriginalPhysicalAffineMap u A.packing.subsequence
        (A.packing.center parent) (A.packing.scale parent))
      (A.packing.map parent) atTop
      (A.packing.domain parent \ {site | site ∈ A.packing.attachment parent ∧
        ∃ child : Fin A.size, child ≠ parent ∧
          Tendsto (fun n ↦ (A.packing.center child n-A.packing.center parent n)/
            (A.packing.scale parent n : ℂ)) atTop (𝓝 site) ∧
          Tendsto (fun n ↦ A.packing.scale child n/A.packing.scale parent n)
            atTop (𝓝 0)}) := by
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
  have hTrace : ∀ᶠ n in atTop,
      ∀ z ∈ complexStrip ∩ L ⁻¹' ball root.2.val 1,
        let w := selectedWindowGaugedComplexGraph IdGraph u A.packing.subsequence s n
        (z.im = 0 → (w z).2 ∈ range Br₀.embedding) ∧
        (z.im = 1 → (w z).2 ∈ range Br₁.embedding) := by
    apply Eventually.of_forall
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
  have hFinish : ∀ top, SelectedDiscClosure (hΩ).isNondegenerate
      (W.datum root.1) IdGraph (L (LInv root.2.val)) univ top
      (if top then range Br₁.embedding else range Br₀.embedding)
      (if top then L₁ else L₀) := by
    intro top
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
  cases hEdge : (A.actual.shapes.shape parent).edge with
  | none =>
      exact frozen_actual_plane_values_away_from_represented_sites hΩ
        A.gap A.payload A.retains A.maximal A.actual parent IdGraph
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
        hTrace hFinish hB hEdge
  | some top =>
      exact frozen_actual_boundary_values_away_from_represented_sites hΩ
        A.gap A.payload A.retains A.maximal A.actual parent IdGraph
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
        hTrace hFinish hB top hEdge

/-- Retaining the actual nearest-source rows removes every stored
attachment not occupied by a literal direct child of the same forest. -/
theorem CompactActualForestPacking.values_away_from_direct_child_sites
    {Pminus Pplus : StripData Ω}
    (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
    {L₀ L₁ : Set X} {input output : C(ChordInterval,X)}
    {u : ℕ → ContinuationStrip (F.family.data b)
      (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
    {δc δe B χ : ℝ}
    {W : CompactForestLevelReadback Pminus Pplus u δc δe B χ}
    (A : CompactActualForestPacking W)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (parent : Fin A.size)
    (hB : ∀ᶠ n in atTop, (u (A.packing.subsequence n)).energy ≤ B)
    {ρ : Type} {roots : ρ → NativeBubbleRootDatum Ω}
    (T : MatchedNativeBubbleForest A.packing roots)
    (hNearest : NativeForestNearestRows T) :
    TendstoLocallyUniformlyOn
      (nativeOriginalPhysicalAffineMap u A.packing.subsequence
        (A.packing.center parent) (A.packing.scale parent))
      (A.packing.map parent) atTop
      (A.packing.domain parent \ {site | ∃ child, T.parent child = some (parent,site)}) := by
  have hAway := A.values_away_from_represented_sites F b hL hU parent hB
  apply hAway.mono
  rintro site ⟨hDomain,hNoDirect⟩
  refine ⟨hDomain,?_⟩
  rintro ⟨hSite,child,_hNe,hAt,hSmall⟩
  obtain ⟨direct,hDirect⟩ :=
    hNearest.exists_direct_child_at_represented_puncture parent hSite child hAt hSmall
  exact hNoDirect ⟨direct,hDirect⟩

/-- Every leaf of the same nearest-source forest has whole-domain
original-map convergence, including its unrepresented stored attachments. -/
theorem CompactActualForestPacking.graph_leaf_values_locally_uniform
    {Pminus Pplus : StripData Ω}
    (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
    {L₀ L₁ : Set X} {input output : C(ChordInterval,X)}
    {u : ℕ → ContinuationStrip (F.family.data b)
      (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
    {δc δe B χ : ℝ}
    {W : CompactForestLevelReadback Pminus Pplus u δc δe B χ}
    (A : CompactActualForestPacking W)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (parent : Fin A.size)
    (hB : ∀ᶠ n in atTop, (u (A.packing.subsequence n)).energy ≤ B)
    {ρ : Type} {roots : ρ → NativeBubbleRootDatum Ω}
    (T : MatchedNativeBubbleForest A.packing roots)
    (hNearest : NativeForestNearestRows T)
    (hLeaf : ∀ child : Fin A.size, ∀ site : ℂ, T.parent child ≠ some (parent,site)) :
    TendstoLocallyUniformlyOn
      (nativeOriginalPhysicalAffineMap u A.packing.subsequence
        (A.packing.center parent) (A.packing.scale parent))
      (A.packing.map parent) atTop (A.packing.domain parent) := by
  have hAway := A.values_away_from_direct_child_sites F b hL hU parent hB T hNearest
  apply hAway.mono
  intro site hSite
  refine ⟨hSite,?_⟩
  rintro ⟨child,hParent⟩
  exact hLeaf child site hParent

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.values_away_from_represented_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.values_away_from_represented_sites

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.values_away_from_direct_child_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.values_away_from_direct_child_sites

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.graph_leaf_values_locally_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.graph_leaf_values_locally_uniform
