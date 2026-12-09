module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadChartShapesMaximal
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadAnchoredMaximalOrder
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestConstruction

/-! Classify the actual nearest edges of the typed finite packing, using
its stored affine labels and neither an invented fence nor a new chart. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "R2" => (ℝ × ℝ)

/-- The only legal edge branches (child, parent). -/
inductive NativeLegalForestEdge : Option Bool → Option Bool → Prop
  | plane : NativeLegalForestEdge none none
  | interiorIntoBoundary (top : Bool) : NativeLegalForestEdge none (some top)
  | boundarySameEdge (top : Bool) : NativeLegalForestEdge (some top) (some top)

theorem nativeLegalForestEdge_of_actual_shapes
    {α : Type} {c : α → ℕ → ℂ} {r : α → ℕ → ℝ} {S : α → Set ℂ} {Z : α → Finset ℂ} {i j : α}
    (hi : NativePhysicalChartShape (c i) (r i) (S i))
    (hj : NativePhysicalChartShape (c j) (r j) (S j))
    (hSmall : Tendsto (r j) atTop (𝓝 0)) (hNZ : ∀ᶠ n in atTop, r j n ≠ 0)
    (hParent : NativeAffineParent c r Z i j) :
    NativeLegalForestEdge hi.edge hj.edge := by
  cases hiEdge : hi.edge with
  | none =>
    cases hj.edge with
    | none => exact .plane
    | some t => exact .interiorIntoBoundary t
  | some top =>
    cases hjEdge : hj.edge with
    | none =>
      exact False.elim (no_literal_boundary_child_of_native_plane (hj.planeClearance hjEdge)
        (hi.literalEdge top hiEdge) hNZ hParent)
    | some t =>
      have hSame := native_boundary_parent_same_literal_edge
        (hi.literalEdge top hiEdge) (hj.literalEdge t hjEdge) hSmall hNZ hParent
      subst t
      exact .boundarySameEdge top

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K : ι → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ₀ δ : ℝ} {N₀ N L : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ N₀} {P : PhysicalAffinePacking u δ N}
  {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}
  {Q : FrozenPayloadPackingTrimmed D' p lo hi K P}
  {R : FrozenPayloadTrimmedPackingRetains Q₀ Q} {level : ι → Fin L} {a : Fin L → ℕ → ℝ}

/-- The literal nearest affine edges of a shaped packing are legal
and carry the same root tag. The nearest attachment coordinate is
forced by the original charts even before matching target values. -/
theorem FrozenPayloadPackingNativeShapes.classify_nearest_edge
    (h : FrozenPayloadPackingNativeShapes level a R)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ a j n - a i n) atTop atTop)
    (hUnique : Injective (fun x ↦ (level x,p x))) {i j : Fin N}
    (hNear : immediateNativeAncestor P i j) :
    Q.root i = Q.root j ∧ NativeLegalForestEdge (h.shape i).edge (h.shape j).edge := by
  obtain ⟨z,_,hPoint,hScale⟩ := hNear.1
  exact ⟨(h.anchors.root_eq_of_relative hOrder hUnique hPoint hScale).symm,
    nativeLegalForestEdge_of_actual_shapes (h.shape i) (h.shape j)
      (h.anchors.anchor j).2 (P.scale_nonzero j) hNear.1⟩

/-- Read every classified nearest edge directly from the same finite
physical shape-bearing packing; a root case has no represented ancestor. -/
theorem FrozenPayloadPackingNativeShapes.native_parent_site_or_root
    (h : FrozenPayloadPackingNativeShapes level a R)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ a j n - a i n) atTop atTop)
    (hUnique : Injective (fun x ↦ (level x,p x))) (i : Fin N) :
    (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment i j) ∨
    ∃ j z, immediateNativeAncestor P i j ∧ Q.root i = Q.root j ∧
      NativeLegalForestEdge (h.shape i).edge (h.shape j).edge ∧ z ∈ P.attachment j ∧
      Tendsto (fun n ↦ (P.center i n - P.center j n) / (P.scale j n : ℂ)) atTop (𝓝 z) := by
  rcases JainFirst.Unconditional.ContinuationBubbles.native_parent_site_or_root P i with
    hn | ⟨j,z,hNear,hActual,hLimit⟩
  · exact Or.inl hn
  · obtain ⟨hRoot,hEdge⟩ := h.classify_nearest_edge hOrder hUnique hNear
    exact Or.inr ⟨j,z,hNear,hRoot,hEdge,hActual,hLimit⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.nativeLegalForestEdge_of_actual_shapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.nativeLegalForestEdge_of_actual_shapes

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingNativeShapes.native_parent_site_or_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingNativeShapes.native_parent_site_or_root
