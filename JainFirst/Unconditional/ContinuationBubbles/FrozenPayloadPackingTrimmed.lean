module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadMaximalInsertion

/-! A compatible charged chart can have already collapsed descendants.
Its saved native area tests are then only over compact subsets away from
the finite actual attaching set. Its domain, physical curve, terminal
area, and mark at infinity are nonetheless the original complete ones. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000

local notation "R2" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K : ι → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}
  {P : PhysicalAffinePacking u δ N}

/-- The original affine-area convergence is required away from actual
collapsed points, but its limiting density is the one within the whole
native plane or half-plane, not within the compact test. -/
def NativeTrimmedFootprintReadback
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ)
    (c : ℕ → ℂ) (r : ℕ → ℝ) (v : ℂ → M) (S : Set ℂ) (Z : Finset ℂ) : Prop :=
  ∀ A : Set ℂ, IsCompact A → A ⊆ S \ (Z : Set ℂ) →
    (∀ᶠ n in atTop, physicalBubbleFootprint (c n) (r n) A ⊆ closedStrip) ∧
    Tendsto (fun n ↦ ∫ q in physicalBubbleFootprint (c n) (r n) A,
      continuationDensity D (u (σ n)).map q)
      atTop (𝓝 (∫ z in A, boundaryAreaDensity form v S z))

variable {σ : ℕ → ℕ} {c : ℕ → ℂ} {r : ℕ → ℝ} {v : ℂ → M} {S : Set ℂ} {Z Z' : Finset ℂ}

theorem NativeTrimmedFootprintReadback.of_full
    (h : NativeCompactFootprintReadback u σ c r v S) :
    NativeTrimmedFootprintReadback u σ c r v S Z :=
  fun A hA hAS ↦ h A hA (hAS.trans sdiff_subset)

theorem NativeTrimmedFootprintReadback.enlarge_exceptions
    (h : NativeTrimmedFootprintReadback u σ c r v S Z) (hZZ' : Z ⊆ Z') :
    NativeTrimmedFootprintReadback u σ c r v S Z' :=
  fun A hA hAS ↦ h A hA (hAS.trans (sdiff_subset_sdiff_right (show (Z : Set ℂ) ⊆ Z' from hZZ')))

theorem NativeTrimmedFootprintReadback.refine
    (h : NativeTrimmedFootprintReadback u σ c r v S Z) {ρ : ℕ → ℕ} (hρ : StrictMono ρ) :
    NativeTrimmedFootprintReadback u (σ ∘ ρ) (c ∘ ρ) (r ∘ ρ) v S Z := by
  intro A hA hAS
  obtain ⟨hS,hMass⟩ := h A hA hAS
  exact ⟨hρ.tendsto_atTop.eventually hS,hMass.comp hρ.tendsto_atTop⟩

theorem NativeTrimmedFootprintReadback.trimmed
    (h : NativeTrimmedFootprintReadback u σ c r v S Z) (hS : IsClosed S) (m : ℕ) :
    let A := trimmedBubbleDomain S Z m
    (∀ᶠ n in atTop, physicalBubbleFootprint (c n) (r n) A ⊆ closedStrip) ∧
    Tendsto (fun n ↦ ∫ q in physicalBubbleFootprint (c n) (r n) A,
      continuationDensity D (u (σ n)).map q)
      atTop (𝓝 (∫ z in A, boundaryAreaDensity form v S z)) :=
  h _ (trimmedBubbleDomain_isCompact hS Z m) (fun _ hz ↦
    ⟨hz.1.1,fun hZ ↦ hz.2 (self_subset_thickening (by positivity) _ hZ)⟩)

/-- Terminal charged packing with the exact original area off the
genuine finite attachment sets. The physical packing's trimmed
exhaustion continues to count every whole terminal curve. -/
structure FrozenPayloadPackingTrimmed (D' : ι → ContinuationData form)
    (p : ι → R2) (lo hi K : ι → Set M)
    {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}
    (P : PhysicalAffinePacking u δ N) where
  root : Fin N → ι
  terminal : ∀ j, FrozenPayloadOnChart (D' (root j)) (p (root j))
    (lo (root j)) (hi (root j)) (K (root j)) (P.map j) (P.domain j)
  tests : ∀ j, NativeTrimmedFootprintReadback u P.subsequence
    (P.center j) (P.scale j) (P.map j) (P.domain j) (P.attachment j)

def FrozenPayloadPackingTrimmed.ofFull (Q : FrozenPayloadPackingOn D' p lo hi K P) :
    FrozenPayloadPackingTrimmed D' p lo hi K P :=
  ⟨Q.root,Q.terminal,fun j ↦ NativeTrimmedFootprintReadback.of_full (Q.tests j)⟩

def FrozenPayloadPackingTrimmed.rebase (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (g : FrozenPayloadRootGap D' p lo hi K) :
    FrozenPayloadPackingTrimmed D' p lo hi K
      (P.rebase (fun j ↦
        (g.universal (Q.root j) (Q.terminal j).payload (Q.terminal j).confined).trans_eq
          (Q.terminal j).area)) :=
  ⟨Q.root,Q.terminal,Q.tests⟩

def FrozenPayloadPackingTrimmed.refineOriginal (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (ρ : ℕ → ℕ) (hρ : StrictMono ρ) :
    FrozenPayloadPackingTrimmed D' p lo hi K (P.refineOriginal ρ hρ) :=
  ⟨Q.root,Q.terminal,fun j ↦ (Q.tests j).refine hρ⟩

/-- Actual new chart with exact terminal object and compact native area
readback only off its finite collapsed points. Its signed parameters
already include the literal original shift, once. -/
structure NativeTrimmedPayloadChart
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ)
    (D' : ContinuationData form) (p : R2) (lo hi K : Set M) where
  center : ℕ → ℂ
  scale : ℕ → ℝ
  domain : Set ℂ
  exceptional : Finset ℂ
  map : ℂ → M
  domain_native : domain = univ ∨ domain = boundaryHalfPlane
  scale_nonzero : ∀ᶠ n in atTop, scale n ≠ 0
  integrable : IntegrableOn (boundaryAreaDensity form map domain) domain
  terminal : FrozenPayloadOnChart D' p lo hi K map domain
  tests : NativeTrimmedFootprintReadback u σ center scale map domain exceptional

def NativeTrimmedPayloadChart.refine
    {D' : ContinuationData form} {p : R2} {lo hi K : Set M}
    (C : NativeTrimmedPayloadChart u σ D' p lo hi K)
    (ρ : ℕ → ℕ) (hρ : StrictMono ρ) : NativeTrimmedPayloadChart u (σ ∘ ρ) D' p lo hi K :=
  ⟨C.center ∘ ρ,C.scale ∘ ρ,C.domain,C.exceptional,C.map,C.domain_native,
    hρ.tendsto_atTop.eventually C.scale_nonzero,C.integrable,C.terminal,C.tests.refine hρ⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeTrimmedFootprintReadback.trimmed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeTrimmedFootprintReadback.trimmed

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingTrimmed.refineOriginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingTrimmed.refineOriginal

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeTrimmedPayloadChart.refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeTrimmedPayloadChart.refine
