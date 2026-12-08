module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalSites
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.OrderedCentreFamily

/-! The selected original-level order and site enumeration supply the
exact forest premises for both maximizers. Neither the levels nor
the physical concentration sites are sampled again. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationCentralEquationPassage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local notation "R2" => (ℝ × ℝ)
local notation "SelectedSite" Z => (Σ i, {q : R2 // q ∈ Z i})

/-- The site type used by both chosen maximum wrappers is exactly
the ordered level with one of its actual finite selected points.
The ordered level and the literal physical point determine that site. -/
theorem ordered_physical_root_level_point_injective
    {N : ℕ} (Z : Fin (N + 1) → Finset R2) :
    Injective (fun j : SelectedSite Z ↦ (j.1,j.2.val)) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ h
  have he : i = j := congrArg Prod.fst h
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext (congrArg Prod.snd h))

/-- The order divergence is preserved on precisely the strict common
further selector used by the retained cylindrical wrapper, not on
some additional refinement. This equals the order of the further
ordered-centre family used by the compact wrapper. -/
theorem ordered_centres_on_exact_selected_refinement
    {N : ℕ} {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {F : ContinuationCentreFamily Pred N}
    (S : OrderedCentreRefinement F) (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    (∀ i j, i < j → Tendsto (fun n ↦ (S.centre j ∘ τ) n - (S.centre i ∘ τ) n) atTop atTop) ∧
    (S.further τ hτ).centre = (fun i ↦ S.centre i ∘ τ) ∧
    (S.further τ hτ).subsequence = S.subsequence ∘ τ := by
  exact ⟨fun i j hij ↦ (S.divergence i j hij).comp hτ.tendsto_atTop,rfl,rfl⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ₀ δ : ℝ} {N₀ N L : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ N₀} {P : PhysicalAffinePacking u δ N}

/-- The exhaustive seed labeling, exact retained order and uniqueness
of the ordered physical site are the three inputs needed by the actual
forest assembly. This is stated in the literal shift form of the
retained cylindrical maximum; compact uses the definitionally equal
centre of the further ordered refinement. -/
theorem selected_actual_map_forest_site_premises
    {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {F : ContinuationCentreFamily Pred L}
    (S : OrderedCentreRefinement F) (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {Z : Fin (L + 1) → Finset R2} {D' : (SelectedSite Z) → ContinuationData form}
    {lo hi K : (SelectedSite Z) → Set M}
    (seed : FrozenPayloadPackingOn D' (fun j ↦ j.2.val) lo hi K P₀)
    (e : Fin N₀ ≃ (SelectedSite Z)) (hSite : seed.root = e) :
    Surjective (FrozenPayloadPackingTrimmed.ofFull seed).root ∧
    (∀ i j, i < j → Tendsto (fun n ↦ (S.centre j ∘ τ) n - (S.centre i ∘ τ) n) atTop atTop) ∧
    Injective (fun j : SelectedSite Z ↦ (j.1,j.2.val)) :=
  ⟨seed.selected_seed_root_surjective e hSite,(ordered_centres_on_exact_selected_refinement S τ hτ).1,
    ordered_physical_root_level_point_injective Z⟩

/-- The exact original selected subsequence is also the one used by
every retained raw-map jet in the maximum. This statement changes
neither its original levels nor the selected physical anchors. -/
theorem FrozenPayloadTrimmedPackingRetains.selected_original_subsequence
    {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {F : ContinuationCentreFamily Pred L}
    (S : OrderedCentreRefinement F) (τ : ℕ → ℕ)
    {Z : Fin (L + 1) → Finset R2} {D' : (SelectedSite Z) → ContinuationData form}
    {lo hi K : (SelectedSite Z) → Set M}
    {Q₀ : FrozenPayloadPackingTrimmed D' (fun j ↦ j.2.val) lo hi K P₀}
    {Q : FrozenPayloadPackingTrimmed D' (fun j ↦ j.2.val) lo hi K P}
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    (hSeedSubseq : P₀.subsequence = S.subsequence ∘ τ) :
    P.subsequence = S.subsequence ∘ (τ ∘ R.select) :=
  R.original_subsequence.trans (congrArg (fun σ ↦ σ ∘ R.select) hSeedSubseq)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordered_physical_root_level_point_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordered_physical_root_level_point_injective

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordered_centres_on_exact_selected_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordered_centres_on_exact_selected_refinement

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selected_actual_map_forest_site_premises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selected_actual_map_forest_site_premises

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadTrimmedPackingRetains.selected_original_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadTrimmedPackingRetains.selected_original_subsequence
