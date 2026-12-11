module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalNearestProbeGeometry
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalNearestProbeGeometry
import all JainFirst.Unconditional.ContinuationLevelClass.NativeForestNearestRows

/-! Internal parent-junction probe geometry on the actual original packing.

The retained nearest rows rule out ancestry between direct siblings.
An old chart intrusive in a lens whose width is small relative to the
signed parent scale lies below a direct child at the same parent mark.
These consequences supply the existing generic nearest-probe theorem;
no coverage or sibling-separation conclusion is assumed. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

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
  {F : MatchedNativeBubbleForest P roots}

/-- Two recorded direct children of the same actual nearest parent
cannot be native affine ancestors of one another. Their parent marks
need not coincide. -/
theorem NativeForestNearestRows.direct_siblings_not_native_ancestor
    (hNearest : NativeForestNearestRows F) {inner j parent : Fin N} {q q' : ℂ}
    (hInnerParent : F.parent inner = some (parent,q))
    (hSibling : F.parent j = some (parent,q')) :
    ¬ NativeAffineParent P.center P.scale P.attachment inner j := by
  have hjp : NativeScaleBelow P.scale j parent := (F.parent_site hSibling).2.2.2.2
  have hjne : j ≠ parent := by
    intro heq
    subst j
    exact nativeScaleBelow_irrefl P.scale_nonzero parent hjp
  intro hAncestor
  have hpj := (hNearest.nearest inner parent q hInnerParent).2 j hAncestor hjne
  exact nativeScaleBelow_irrefl P.scale_nonzero parent
    (nativeScaleBelow_trans P.scale_nonzero hpj.choose_spec.2.2 hjp)

/-- A finite intrusive old chart in a strictly smaller parent lens has
an actual upward path to a direct child at the same original parent
mark. The signed parent scale is retained, and the original-clock
coordinate is recovered before the original forest is used. -/
theorem NativeForestNearestRows.direct_child_path_of_intrusive_parent_lens
    (hNearest : NativeForestNearestRows F) {inner parent k : Fin N} {q : ℂ}
    (hInnerParent : F.parent inner = some (parent,q))
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hParentRate : Tendsto (fun n ↦ d n/P.scale parent (σ n)) atTop (𝓝 0))
    {z : ℂ}
    (hPoint : Tendsto
      (fun n ↦ (P.center k (σ n)-P.center inner (σ n))/(d n:ℂ)) atTop (𝓝 z))
    (hSmall : Tendsto (fun n ↦ P.scale k (σ n)/d n) atTop (𝓝 0)) :
    ∃ j, F.parent j = some (parent,q) ∧
      Relation.ReflTransGen (Function.swap F.IsParent) k j := by
  have hSite := F.parent_site hInnerParent
  have hParentNZ : ∀ᶠ n in atTop, P.scale parent (σ n) ≠ 0 :=
    hσ.tendsto_atTop.eventually (P.scale_nonzero parent)
  have hAt : Tendsto
      (fun n ↦ (P.center k (σ n)-P.center parent (σ n))/(P.scale parent (σ n):ℂ))
      atTop (𝓝 q) :=
    original_relative_centre_via_smaller_chart
      (Eventually.of_forall fun n ↦ (hd n).ne') hParentNZ hPoint hParentRate
      (hSite.2.2.2.1.comp hσ.tendsto_atTop)
  have hBelow : Tendsto
      (fun n ↦ P.scale k (σ n)/P.scale parent (σ n)) atTop (𝓝 0) := by
    have h := hSmall.mul hParentRate
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hParentNZ] with n hn
    field_simp [(hd n).ne',hn]
  obtain ⟨q',_hq',hOriginalPoint,hOriginalSmall⟩ :=
    nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair k parent) hσ
      ⟨q,hSite.1,hAt,hBelow⟩
  have hq : q' = q :=
    tendsto_nhds_unique (hOriginalPoint.comp hσ.tendsto_atTop) hAt
  exact hNearest.exists_direct_child_path_at_represented_puncture parent hSite.1 k
    (hq ▸ hOriginalPoint) hOriginalSmall

/-- A probe nearest to a direct child at a fixed parent mark cannot
share a nonzero finite lens limit with an intrusive old chart. Actual
nearest rows derive both sibling non-ancestry and coverage by a direct
child; all lens limits use the caller's unchanged strict clock. -/
theorem NativeForestNearestRows.nearest_direct_child_probe_excludes_intrusive_lens_point
    (hNearest : NativeForestNearestRows F) {inner parent k : Fin N} {q : ℂ}
    (hInnerParent : F.parent inner = some (parent,q))
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hInnerRate : Tendsto (fun n ↦ P.scale inner (σ n)/d n) atTop (𝓝 0))
    (hParentRate : Tendsto (fun n ↦ d n/P.scale parent (σ n)) atTop (𝓝 0))
    (points : Fin N → Option ℂ)
    (hRoles : ∀ j, F.parent j = some (parent,q) →
      IntermediateLensOldChart (P.center inner ∘ σ) (P.center j ∘ σ)
        d (P.scale j ∘ σ) (P.attachment j) (points j))
    {x : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hProbe : Tendsto
      (fun n ↦ (x n-P.center inner (σ n))/(d n:ℂ)) atTop (𝓝 z))
    (hOldPoint : Tendsto
      (fun n ↦ (P.center k (σ n)-P.center inner (σ n))/(d n:ℂ)) atTop (𝓝 z))
    (hOldSmall : Tendsto (fun n ↦ P.scale k (σ n)/d n) atTop (𝓝 0))
    (hClosest : ∀ j, F.parent j = some (parent,q) → ∀ᶠ n in atTop,
      dist (x n) (P.center inner (σ n)) ≤ dist (x n) (P.center j (σ n))) :
    False := by
  have hNZ : ∀ j, ∀ᶠ n in atTop, P.scale j (σ n) ≠ 0 :=
    fun j ↦ hσ.tendsto_atTop.eventually (P.scale_nonzero j)
  have hNoAncestor (j : Fin N) (hj : F.parent j = some (parent,q)) :
      ¬ NativeAffineParent (fun j ↦ P.center j ∘ σ)
        (fun j ↦ P.scale j ∘ σ) P.attachment inner j := by
    intro hAncestor
    exact hNearest.direct_siblings_not_native_ancestor hInnerParent hj
      (nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hσ hAncestor)
  obtain ⟨j,hj,hPath⟩ := hNearest.direct_child_path_of_intrusive_parent_lens
    hInnerParent hσ hd hParentRate hOldPoint hOldSmall
  have hCovered : ∃ j ∈ {j | F.parent j = some (parent,q)},
      k = j ∨ NativeAffineParent (fun j ↦ P.center j ∘ σ)
        (fun j ↦ P.scale j ∘ σ) P.attachment k j := by
    refine ⟨j,hj,?_⟩
    rcases parent_path_native_relation F hPath with hEq | ⟨v,hv,hAt,hSmall⟩
    · exact Or.inl hEq
    · exact Or.inr ⟨v,hv,hAt.comp hσ.tendsto_atTop,hSmall.comp hσ.tendsto_atTop⟩
  exact nearest_original_probe_excludes_intrusive_lens_point
    hNZ {j | F.parent j = some (parent,q)} inner k hd hInnerRate points
    (fun j hj ↦ hRoles j hj) hNoAncestor hCovered hz hProbe hOldPoint hOldSmall hClosest

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.direct_siblings_not_native_ancestor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.direct_siblings_not_native_ancestor

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.direct_child_path_of_intrusive_parent_lens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.direct_child_path_of_intrusive_parent_lens

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.nearest_direct_child_probe_excludes_intrusive_lens_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.nearest_direct_child_probe_excludes_intrusive_lens_point
