module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceSources
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalNearestProbeGeometry
import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOriginalRootOccupiedSignedFences

/-! Nearest original probes avoid the actual mixed-clearance exceptions.
The nonzero condition is on the raw displacement from the selected plane
child. The transformed signed limit is allowed to be zero, so the boundary
projection is not excluded merely by the older insert-zero convention. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local notation "R2" => (ℝ × ℝ)
local notation "HP" => boundaryHalfPlane

variable {E H M ρ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}
  {P : PhysicalAffinePacking u δ N} {roots : ρ → NativeBubbleRootDatum form}

/-- The exact transformed physical exceptions are avoided by a
clearance-comparable probe nearest among all direct children at the
actual parent mark. No nonzero premise is imposed on the signed limit. -/
theorem NativePackedMixedZeroSite.nearest_direct_child_probe_avoids_clearance_exceptions
    {inner parent : Fin N} {shift : ℕ → ℝ} {q : R2} {top : Bool} {zParent : ℂ}
    (Z : NativePackedMixedZeroSite P inner parent shift q top zParent)
    (forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows forest)
    (hParent : forest.parent inner = some (parent,zParent))
    (points : Fin N → Option ℂ)
    (hSources : ∀ j, IntermediateLensOldChart (P.center inner ∘ Z.select) (P.center j ∘ Z.select)
      (Z.clearance ∘ Z.select) (P.scale j ∘ Z.select) (P.attachment j) (points j))
    (hPhysical : ∀ w, w ∈ Z.physical_excluded ↔ w = 0 ∨ ∃ j, points j = some w)
    (F : Finset ℂ) (hSigned : ∀ w, w ∈ F ↔ w ∈ HP ∧
      compactBoundaryPhysicalOffset top w+(if top then Complex.I else -Complex.I) ∈ Z.physical_excluded)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) {x : ℕ → ℂ} {v : ℂ} (hv : v ≠ 0)
    (hProbe : Tendsto (fun n ↦
      (x n-P.center inner (Z.select (τ n)))/(Z.clearance (Z.select (τ n)):ℂ)) atTop (𝓝 v))
    (hClosest : ∀ j, forest.parent j = some (parent,zParent) → ∀ᶠ n in atTop,
      dist (x n) (P.center inner (Z.select (τ n))) ≤
        dist (x n) (P.center j (Z.select (τ n)))) :
    compactBoundaryPhysicalOffset top (v-(if top then Complex.I else -Complex.I)) ∉ F := by
  intro hMem
  have hRaw := ((hSigned _).1 hMem).2
  have hBack : compactBoundaryPhysicalOffset top
      (compactBoundaryPhysicalOffset top (v-(if top then Complex.I else -Complex.I)))+
        (if top then Complex.I else -Complex.I) = v := by
    rw [compact_boundary_physical_offset_involutive top,sub_add_cancel]
  rw [hBack] at hRaw
  rcases (hPhysical v).1 hRaw with hZero | ⟨k,hk⟩
  · exact hv hZero
  have hRole := (hSources k).refine hτ
  rw [hk] at hRole
  cases hRole with
  | intrusive _ hPoint hSmall =>
    exact hNearest.nearest_direct_child_probe_excludes_intrusive_lens_point
      hParent (Z.strict.comp hτ) (fun n ↦ Z.clearance_pos (Z.select (τ n)))
      (Z.sphere_lt_clearance.comp (Z.strict.comp hτ).tendsto_atTop)
      (Z.clearance_lt_parent.comp (Z.strict.comp hτ).tendsto_atTop)
      points (fun j _ ↦ (hSources j).refine hτ) hv hProbe hPoint hSmall hClosest

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativePackedMixedZeroSite.nearest_direct_child_probe_avoids_clearance_exceptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativePackedMixedZeroSite.nearest_direct_child_probe_avoids_clearance_exceptions
