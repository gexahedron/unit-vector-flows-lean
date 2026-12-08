module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingTrimmedAppend

/-! Maximal physical packing with the same finite root payloads, one
original further subsequence, and a threshold independent of selected
descendants. This does not postulate a new analytic chart. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7600000

local notation "R2" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K : ι → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ₀ δ : ℝ} {N₀ N : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ N₀} {P : PhysicalAffinePacking u δ N}

/-- An original root is not replaced by another curve of the same area.
Its map, domain, frozen root and mark are literal, and its affine
parameters are reindexed by the same one further original subsequence. -/
structure FrozenPayloadTrimmedPackingRetains
    (Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀)
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P) where
  select : ℕ → ℕ
  select_strict : StrictMono select
  indices : Fin N₀ ↪ Fin N
  original_subsequence : P.subsequence = P₀.subsequence ∘ select
  original_center : ∀ i, P.center (indices i) = P₀.center i ∘ select
  original_scale : ∀ i, P.scale (indices i) = P₀.scale i ∘ select
  original_domain : ∀ i, P.domain (indices i) = P₀.domain i
  original_map : ∀ i, P.map (indices i) = P₀.map i
  original_root : ∀ i, Q.root (indices i) = Q₀.root i
  original_mark : ∀ i, (Q.terminal (indices i)).payload.attachmentValue =
    (Q₀.terminal i).payload.attachmentValue

/-- The same terminal data and geometric charts under a change only
to the numerical threshold still retain the literal seed. -/
def FrozenPayloadTrimmedPackingRetains.rebaseSeed
    (Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀) (g : FrozenPayloadRootGap D' p lo hi K) :
    FrozenPayloadTrimmedPackingRetains Q₀ (Q₀.rebase g) :=
  ⟨id,strictMono_id,Function.Embedding.refl _,rfl,fun _ ↦ rfl,fun _ ↦ rfl,
    fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl⟩

variable {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀} {Q : FrozenPayloadPackingTrimmed D' p lo hi K P}

/-- A common further strict selection refines all preserved roots
simultaneously, with their original labels and marked values unchanged. -/
def FrozenPayloadTrimmedPackingRetains.refineOriginal (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    (ρ : ℕ → ℕ) (hρ : StrictMono ρ) :
    FrozenPayloadTrimmedPackingRetains Q₀ (Q.refineOriginal ρ hρ) :=
  { select := R.select ∘ ρ
    select_strict := R.select_strict.comp hρ
    indices := R.indices
    original_subsequence := congrArg (fun f ↦ f ∘ ρ) R.original_subsequence
    original_center := fun i ↦ congrArg (fun f ↦ f ∘ ρ) (R.original_center i)
    original_scale := fun i ↦ congrArg (fun f ↦ f ∘ ρ) (R.original_scale i)
    original_domain := R.original_domain
    original_map := R.original_map
    original_root := R.original_root
    original_mark := R.original_mark }

/-- Actual stronger packings are bounded in size among those which
retain the given seed, not among an unrelated sequence of curves. -/
def FrozenPayloadTrimmedPackingCardMaximal
    (Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀) (g : FrozenPayloadRootGap D' p lo hi K)
    (N : ℕ) : Prop :=
  ∀ N' (P' : PhysicalAffinePacking u g.η N') (Q' : FrozenPayloadPackingTrimmed D' p lo hi K P'),
    Nonempty (FrozenPayloadTrimmedPackingRetains Q₀ Q') → N' ≤ N

/-- The physical energy budget chooses a maximal compatible payload
packing containing the original root witnesses, with original affine
charts on one further subsequence and one uniform physical gap. -/
theorem exists_maximal_frozen_trimmed_payload_packing (Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀)
    (g : FrozenPayloadRootGap D' p lo hi K) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ᶠ n in atTop, (u n).energy ≤ B) :
    ∃ (N : ℕ) (P : PhysicalAffinePacking u g.η N) (Q : FrozenPayloadPackingTrimmed D' p lo hi K P),
      Nonempty (FrozenPayloadTrimmedPackingRetains Q₀ Q) ∧ N₀ ≤ N ∧
      FrozenPayloadTrimmedPackingCardMaximal Q₀ g N := by
  let Admissible (N : ℕ) (P : PhysicalAffinePacking u g.η N) :=
    ∃ Q : FrozenPayloadPackingTrimmed D' p lo hi K P, Nonempty (FrozenPayloadTrimmedPackingRetains Q₀ Q)
  have hSeed : Admissible N₀ (P₀.rebase (fun j ↦
    (g.universal (Q₀.root j) (Q₀.terminal j).payload (Q₀.terminal j).confined).trans_eq
      (Q₀.terminal j).area)) :=
    ⟨Q₀.rebase g,⟨FrozenPayloadTrimmedPackingRetains.rebaseSeed Q₀ g⟩⟩
  obtain ⟨N,P,⟨Q,hQ⟩,hSize,hMax⟩ :=
    exists_maximal_physical_affine_packing g.positive hB₀ hB Admissible _ hSeed
  exact ⟨N,P,Q,hQ,hSize,fun N' P' Q' hQ' ↦ hMax N' P' ⟨Q',hQ'⟩⟩

/-- The root match on an extension transports the exact frozen
structure and both native branes, not just their areas. -/
theorem FrozenPayloadTrimmedPackingRetains.original_frozen_data (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    (j : Fin N₀) :
    D' (Q.root (R.indices j)) = D' (Q₀.root j) ∧
      p (Q.root (R.indices j)) = p (Q₀.root j) ∧
      lo (Q.root (R.indices j)) = lo (Q₀.root j) ∧ hi (Q.root (R.indices j)) = hi (Q₀.root j) := by
  rw [R.original_root j]
  exact ⟨rfl,rfl,rfl,rfl⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_maximal_frozen_trimmed_payload_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_maximal_frozen_trimmed_payload_packing

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadTrimmedPackingRetains.refineOriginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadTrimmedPackingRetains.refineOriginal

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadTrimmedPackingRetains.original_frozen_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadTrimmedPackingRetains.original_frozen_data
