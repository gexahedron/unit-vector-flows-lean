module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalNearestProbeGeometry
import all JainFirst.Unconditional.ContinuationLevelClass.NativeForestNearestRows

/-! The accepted actual-root nearest-probe exclusion persists on every
later strict original clock. The actual original forest supplies root coverage on that same clock;
its parent map and finite exception sources are retained. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E H M ρ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}
  {P : PhysicalAffinePacking u δ N} {roots : ρ → NativeBubbleRootDatum form}

private theorem original_root_path_ancestry
    (F : MatchedNativeBubbleForest P roots) {i j : Fin N}
    (hPath : Relation.ReflTransGen (Function.swap F.IsParent) i j) :
    i = j ∨ NativeAffineParent P.center P.scale P.attachment i j := by
  induction hPath with
  | refl => exact Or.inl rfl
  | @tail j k _ hStep ih =>
    obtain ⟨z,hParent⟩ := hStep
    have hSite := F.parent_site hParent
    rcases ih with rfl | ⟨q,_hq,hAt,hSmall⟩
    · exact Or.inr ⟨z,hSite.1,hSite.2.2.2.1,hSite.2.2.2.2⟩
    · exact Or.inr ⟨z,hSite.1,
        original_relative_centre_via_smaller_chart (P.scale_nonzero j)
          (P.scale_nonzero k) hAt hSite.2.2.2.2 hSite.2.2.2.1,
        nativeScaleBelow_trans P.scale_nonzero hSmall hSite.2.2.2.2⟩

/-- Every intrusive old chart is covered by an actual original root.
Nearest comparison with all those roots excludes a nonzero shared lens
limit on any supplied strict original clock. -/
theorem NativeForestNearestRows.nearest_original_root_probe_excludes_intrusive_site
    (F : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows F)
    (inner : Fin N) (hRoot : F.parent inner = none)
    (sel : ℕ → ℕ) (hSel : StrictMono sel)
    (d : ℕ → ℝ) (hd : ∀ n, 0 < d n)
    (hInner : Tendsto (fun n ↦ P.scale inner (sel n)/d n) atTop (𝓝 0))
    (points : Fin N → Option ℂ)
    (hRoles : ∀ j, IntermediateLensOldChart (P.center inner ∘ sel)
      (P.center j ∘ sel) d (P.scale j ∘ sel) (P.attachment j) (points j))
    {k : Fin N} {probe : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hProbe : Tendsto (fun n ↦ (probe n-P.center inner (sel n))/(d n:ℂ))
      atTop (𝓝 z))
    (hOldPoint : Tendsto (fun n ↦
      (P.center k (sel n)-P.center inner (sel n))/(d n:ℂ)) atTop (𝓝 z))
    (hOldSmall : Tendsto (fun n ↦ P.scale k (sel n)/d n) atTop (𝓝 0))
    (hClosest : ∀ j, F.parent j = none → ∀ᶠ n in atTop,
      dist (probe n) (P.center inner (sel n)) ≤
        dist (probe n) (P.center j (sel n))) :
    False := by
  have hNZ : ∀ j, ∀ᶠ n in atTop, P.scale j (sel n) ≠ 0 :=
    fun j ↦ hSel.tendsto_atTop.eventually (P.scale_nonzero j)
  have hNoAncestor (j : Fin N) (_hj : F.parent j = none) :
      ¬ NativeAffineParent (fun j ↦ P.center j ∘ sel)
        (fun j ↦ P.scale j ∘ sel) P.attachment inner j := by
    intro h
    exact hNearest.no_ancestor inner hRoot
      ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hSel h⟩
  obtain ⟨j,hj,_hLabel,hPath⟩ := F.reaches_original_root k
  have hCovered : ∃ j ∈ {j | F.parent j = none},
      k = j ∨ NativeAffineParent (fun j ↦ P.center j ∘ sel)
        (fun j ↦ P.scale j ∘ sel) P.attachment k j := by
    refine ⟨j,hj,?_⟩
    rcases original_root_path_ancestry F hPath with hEq | ⟨q,hq,hAt,hSmall⟩
    · exact Or.inl hEq
    · exact Or.inr ⟨q,hq,hAt.comp hSel.tendsto_atTop,hSmall.comp hSel.tendsto_atTop⟩
  exact nearest_original_probe_excludes_intrusive_lens_point
    hNZ {j | F.parent j = none} inner k hd hInner points (fun j _ ↦ hRoles j)
    hNoAncestor hCovered hz hProbe hOldPoint hOldSmall hClosest

/-- Nearest comparison with every original root excludes the actual
occupied finite exceptions on any supplied strict later clock. -/
theorem OriginalMovingRootOrderedBands.nearest_root_probe_avoids_exceptions_on_refinement
    (F : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows F)
    (inner : Fin N) (hRoot : F.parent inner = none)
    {ε outer : ℕ → ℝ} (B : OriginalMovingRootOrderedBands P inner ε outer)
    (hFirst : ∀ᶠ n in atTop, ε n = |P.scale inner n|)
    (points : InteriorNeckMiddleIndex B.m → Fin N → Option ℂ)
    (hSources : ∀ i j, IntermediateLensOldChart (P.center inner ∘ B.select)
      (P.center j ∘ B.select) (B.width i.1) (P.scale j ∘ B.select)
      (P.attachment j) (points i j))
    (hF : ∀ i z, z ∈ B.F i ↔ z = 0 ∨ ∃ j, points i j = some z)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (i : InteriorNeckMiddleIndex B.m) {x : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hProbe : Tendsto
      (fun n ↦ (x n-P.center inner (B.select (τ n)))/(B.width i.1 (τ n) : ℂ))
      atTop (𝓝 z))
    (hClosest : ∀ j : Fin N, F.parent j = none → ∀ᶠ n in atTop,
      dist (x n) (P.center inner (B.select (τ n))) ≤
        dist (x n) (P.center j (B.select (τ n)))) :
    z ∉ B.F i := by
  intro hMem
  rcases (hF i z).1 hMem with hZero | ⟨k,hk⟩
  · exact hz hZero
  have hInner : Tendsto
      (fun n ↦ P.scale inner (B.select n)/B.width i.1 n) atTop (𝓝 0) := by
    apply P.original_moving_root_signed_width_rate inner (τ := B.select)
      (floor := B.width 0) (B.width_pos i.1)
    · rw [B.first]
      exact B.strict.tendsto_atTop.eventually hFirst
    · exact B.separated 0 i.1 (Fin.pos_iff_ne_zero.2 i.2.1)
  have hRole := (hSources i k).refine hτ
  rw [hk] at hRole
  cases hRole with
  | intrusive _ hPoint hSmall =>
    exact NativeForestNearestRows.nearest_original_root_probe_excludes_intrusive_site
      F hNearest inner hRoot (B.select ∘ τ) (B.strict.comp hτ)
      (B.width i.1 ∘ τ) (fun n ↦ B.width_pos i.1 (τ n))
      (hInner.comp hτ.tendsto_atTop) (points i) (fun j ↦ (hSources i j).refine hτ)
      hz hProbe hPoint hSmall hClosest

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.nearest_original_root_probe_excludes_intrusive_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.nearest_original_root_probe_excludes_intrusive_site

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedBands.nearest_root_probe_avoids_exceptions_on_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedBands.nearest_root_probe_avoids_exceptions_on_refinement
