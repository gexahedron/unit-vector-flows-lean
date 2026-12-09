module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestNearestLens
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadGapRebaseAppend
public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatLensEventual

/-! Simultaneous ghost selection cannot change a literal immediate
parent or introduce a represented parent at an original-level root. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

/-- True parent detection is invariant under strict original selection.
One direction uses the pair's exact original classification; the
other restricts the two literal affine limits. -/
theorem nativeAffineParent_refineOriginal_iff
    (P : PhysicalAffinePacking u δ N) {τ : ℕ → ℕ} (hτ : StrictMono τ) (i j : Fin N) :
    let P' := P.refineOriginal τ hτ
    NativeAffineParent P'.center P'.scale P'.attachment i j ↔
      NativeAffineParent P.center P.scale P.attachment i j := by
  constructor
  · exact nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair i j) hτ
  · rintro ⟨z,hz,hP,hSmall⟩
    exact ⟨z,hz,hP.comp hτ.tendsto_atTop,hSmall.comp hτ.tendsto_atTop⟩

/-- The immediate represented parent, if any, is the same chart after
the simultaneous strict refinement. -/
theorem immediateNativeAncestor_refineOriginal_iff
    (P : PhysicalAffinePacking u δ N) {τ : ℕ → ℕ} (hτ : StrictMono τ) (i j : Fin N) :
    immediateNativeAncestor (P.refineOriginal τ hτ) i j ↔ immediateNativeAncestor P i j := by
  constructor
  · intro h
    refine ⟨(nativeAffineParent_refineOriginal_iff P hτ i j).1 h.1,fun k hk hkj ↦ ?_⟩
    exact (nativeAffineParent_refineOriginal_iff P hτ j k).1
      (h.2 k ((nativeAffineParent_refineOriginal_iff P hτ i k).2 hk) hkj)
  · intro h
    refine ⟨(nativeAffineParent_refineOriginal_iff P hτ i j).2 h.1,fun k hk hkj ↦ ?_⟩
    exact (nativeAffineParent_refineOriginal_iff P hτ j k).2
      (h.2 k ((nativeAffineParent_refineOriginal_iff P hτ i k).1 hk) hkj)

/-- The same original outer-width cap and root-versus-nearest case
feed the ordered ghost comparison after its own selected clock. -/
theorem native_ghost_hierarchy_refineOriginal
    (P : PhysicalAffinePacking u δ N) {τ : ℕ → ℕ} (hτ : StrictMono τ) (i : Fin N) {ρ : ℕ → ℝ}
    (h : (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment i j) ∨
      ∃ j, immediateNativeAncestor P i j ∧ ∃ C : ℝ,
        ∀ᶠ n in atTop, ρ n ≤ C*|P.scale j n|) :
    let P' := P.refineOriginal τ hτ
    (¬ ∃ j, NativeAffineParent P'.center P'.scale P'.attachment i j) ∨
      ∃ j, immediateNativeAncestor P' i j ∧ ∃ C : ℝ,
        ∀ᶠ n in atTop, ρ (τ n) ≤ C*|P'.scale j n| := by
  rcases h with h | ⟨j,hj,C,hC⟩
  · exact Or.inl (fun ⟨j,hj⟩ ↦ h ⟨j,(nativeAffineParent_refineOriginal_iff P hτ i j).1 hj⟩)
  · exact Or.inr ⟨j,(immediateNativeAncestor_refineOriginal_iff P hτ i j).2 hj,C,hτ.tendsto_atTop.eventually hC⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.nativeAffineParent_refineOriginal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.nativeAffineParent_refineOriginal_iff

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.immediateNativeAncestor_refineOriginal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.immediateNativeAncestor_refineOriginal_iff

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_ghost_hierarchy_refineOriginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_ghost_hierarchy_refineOriginal
