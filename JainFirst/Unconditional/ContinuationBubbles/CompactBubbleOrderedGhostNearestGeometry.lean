module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonOrdered
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestNearestLens

/-! Literal signed nearest-parent control for compact ordered ghost
lenses, independently of the maximality or energy readback. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

/-- The selected middle width is small relative to the signed
nearest-parent width once the actual outer positive width is bounded
by a fixed multiple of its absolute value. -/
theorem tendsto_interior_ghost_under_signed_outer_width
    {d ρ r : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hρ : ∀ n, 0 < ρ n)
    (hr : ∀ᶠ n in atTop, r n ≠ 0)
    (hSmall : Tendsto (fun n ↦ d n/ρ n) atTop (𝓝 0))
    {C : ℝ} (hOuter : ∀ᶠ n in atTop, ρ n ≤ C * |r n|) :
    Tendsto (fun n ↦ d n/r n) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero (fun n ↦ d n/r n)).2
  have hT : Tendsto (fun n ↦ (d n/ρ n)*C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hSmall.mul_const C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hT
  filter_upwards [hr,hOuter] with n hR hO
  change |d n/r n| ≤ (d n/ρ n)*C
  rw [abs_div,abs_of_pos (hd n)]
  have hR' : 0 < |r n| := abs_pos.2 hR
  calc
    d n / |r n| = (d n/ρ n)*(ρ n/|r n|) := by
      field_simp [(hρ n).ne',hR'.ne']
    _ ≤ (d n/ρ n)*C := mul_le_mul_of_nonneg_left ((div_le_iff₀ hR').2 hO)
      (div_nonneg (hd n).le (hρ n).le)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ : ℝ} {N : ℕ} {P : PhysicalAffinePacking u δ N}

/-- The actual outer width and the literal nearest represented parent
supply every fixed clean lens's ancestor premise even when the parent
has the upper-edge negative frame. -/
theorem native_ordered_ghost_ancestor_control_of_nearest_outer
    (inner : Fin N) {m : ℕ} (w : Fin (m+1) → ℕ → ℝ)
    (hw : ∀ i n, 0 < w i n)
    (hRadial : ∀ i j, i < j → RadialBelow (w i) (w j))
    (hHierarchy :
      (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P inner j ∧
        ∃ C : ℝ, ∀ᶠ n in atTop, w (Fin.last m) n ≤ C * |P.scale j n|) :
    ∀ (i : InteriorNeckMiddleIndex m) k z, z ∈ P.attachment k →
      Tendsto (fun n ↦ (P.center inner n-P.center k n)/(P.scale k n : ℂ)) atTop (𝓝 z) →
      Tendsto (fun n ↦ P.scale inner n/P.scale k n) atTop (𝓝 0) →
      Tendsto (fun n ↦ w i.1 n/P.scale k n) atTop (𝓝 0) := by
  intro i
  exact native_forest_lens_ancestor_control (P := P) (i := inner) (d := w i.1)
    (hHierarchy.imp id (fun ⟨j,hNear,C,hWidth⟩ ↦
      ⟨j,hNear,tendsto_interior_ghost_under_signed_outer_width
        (hw i.1) (hw (Fin.last m)) (P.scale_nonzero j)
        (hRadial _ _ (lt_of_le_of_ne (Fin.le_last _) i.2.2)) (C := C) hWidth⟩))

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.tendsto_interior_ghost_under_signed_outer_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.tendsto_interior_ghost_under_signed_outer_width

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_ordered_ghost_ancestor_control_of_nearest_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_ordered_ghost_ancestor_control_of_nearest_outer

