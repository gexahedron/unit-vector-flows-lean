module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximal

/-! The retained root injection includes every actual selected
concentration site. Its enumeration is the original compact or
cylindrical site equivalence, on the same original selection. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local notation "R2" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K : ι → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ₀ δ : ℝ} {N₀ N L : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ N₀} {P : PhysicalAffinePacking u δ N}
  {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀} {Q : FrozenPayloadPackingTrimmed D' p lo hi K P}
  {R : FrozenPayloadTrimmedPackingRetains Q₀ Q} {level : ι → Fin L} {a : Fin L → ℕ → ℝ}

/-- The selected compact or cylindrical seed is itself exhaustive.
Its trimmed form keeps the root labeling of the identical actual seed. -/
theorem FrozenPayloadPackingOn.selected_seed_root_surjective
    (seed : FrozenPayloadPackingOn D' p lo hi K P₀) (e : Fin N₀ ≃ ι) (hSite : seed.root = e) :
    Surjective (FrozenPayloadPackingTrimmed.ofFull seed).root := by
  change Surjective seed.root
  rw [hSite]
  exact e.surjective

/-- The actual index of the preserved original chart for a selected
site. It uses exactly the published root enumeration and retained
injection. This does not choose another chart at that site. -/
def FrozenPayloadTrimmedPackingRetains.retainedRootIndex
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q) (e : Fin N₀ ≃ ι) : ι ↪ Fin N :=
  ⟨fun j ↦ R.indices (e.symm j), fun _ _ h ↦ e.symm.injective (R.indices.injective h)⟩

/-- The selected root enumeration is exhaustive, regardless of how
many descendants were added to the maximal packing. -/
theorem FrozenPayloadTrimmedPackingRetains.retainedRootIndex_root
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q) (e : Fin N₀ ≃ ι) (hSite : Q₀.root = e)
    (j : ι) : Q.root (R.retainedRootIndex e j) = j := by
  change Q.root (R.indices (e.symm j)) = j
  rw [R.original_root,hSite,e.apply_symm_apply]

/-- Every originally selected concentration site occurs in the actual
maximum. In the compact and cylindrical callers, (e) is the existing
equivalence onto their full ordered concentration-site types. -/
theorem FrozenPayloadTrimmedPackingRetains.root_surjective_of_enumeration
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q) (e : Fin N₀ ≃ ι) (hSite : Q₀.root = e) :
    Surjective Q.root :=
  fun j ↦ ⟨R.retainedRootIndex e j,R.retainedRootIndex_root e hSite j⟩

/-- At that particular site index, the selected chart, native domain,
terminal curve and attachment value are the same original data. -/
theorem FrozenPayloadTrimmedPackingRetains.retainedRootIndex_data
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q) (e : Fin N₀ ≃ ι) (j : ι) :
    let i := R.retainedRootIndex e j
    let j₀ := e.symm j
    P.subsequence = P₀.subsequence ∘ R.select ∧
    P.center i = P₀.center j₀ ∘ R.select ∧ P.scale i = P₀.scale j₀ ∘ R.select ∧
    P.domain i = P₀.domain j₀ ∧ P.map i = P₀.map j₀ ∧
    (Q.terminal i).payload.attachmentValue = (Q₀.terminal j₀).payload.attachmentValue :=
  ⟨R.original_subsequence,R.original_center _,R.original_scale _,R.original_domain _,R.original_map _,
    R.original_mark _⟩

/-- The retained original site has raw physical map convergence along
the very same original further selector and in the original root
chart. Only the finite collapsed sites of this completed chart can be
removed from tests. -/
theorem FrozenPayloadPackingActualMaps.retainedRootIndex_readback
    (h : FrozenPayloadPackingActualMaps level a R) (e : Fin N₀ ≃ ι) (j : ι) :
    let i := R.retainedRootIndex e j
    let j₀ := e.symm j
    NativePhysicalAffineMapReadback u (P₀.subsequence ∘ R.select)
      (P₀.center j₀ ∘ R.select) (P₀.scale j₀ ∘ R.select) (P₀.map j₀) (P₀.domain j₀)
      (P.attachment i) := by
  dsimp only
  have hL := R.retainedRootIndex_data e j
  dsimp only at hL
  rw [← hL.1,← hL.2.1,← hL.2.2.1,← hL.2.2.2.1,← hL.2.2.2.2.1]
  exact h.maps (R.retainedRootIndex e j)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadTrimmedPackingRetains.root_surjective_of_enumeration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadTrimmedPackingRetains.root_surjective_of_enumeration

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadTrimmedPackingRetains.retainedRootIndex_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadTrimmedPackingRetains.retainedRootIndex_data

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingActualMaps.retainedRootIndex_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingActualMaps.retainedRootIndex_readback


/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingOn.selected_seed_root_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingOn.selected_seed_root_surjective
