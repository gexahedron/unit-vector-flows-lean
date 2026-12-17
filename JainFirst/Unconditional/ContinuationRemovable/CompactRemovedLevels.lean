module

public import JainFirst.Unconditional.ContinuationRemovable.CompactRemovedLevelsGerms
public import JainFirst.Unconditional.ContinuationRemovable.CompactLimitInput
public import JainFirst.Unconditional.ContinuationRemovable.InteriorGerm

/-! Smooth removal of all punctures of the actual compact selected
central and signed autonomous levels on the same ordered subsequence.
The old maps, punctures, native Hamiltonians, labels and energy budget
remain explicit in the output. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer Floer.V4 JainFirst.Analysis NativeInterface.V2 EquationPassage
  ContinuationCentralEquationPassage JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 350000

variable {E : Type} [Fintype E]

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "I" => sphereProductModel (Dart E)
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "ι" => sphereProductInclusion (Dart E)

section Branes

variable
  {B₀ H₀ N₀ B₁ H₁ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- No germ or new analytic input is required for a compact fixed-pair
removal packet. Both original edges use their fixed support and an
interior point uses the actual confined continuation graph. -/
theorem exists_fixed_compact_sphere_removal_outcome
    {D : ContinuationData Ω} {j₀ : N₀ → X} {j₁ : N₁ → X} {lo hi K : Set X}
    (hj₀ : (hΩ).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : (hΩ).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hr₀ : range j₀ = lo) (hr₁ : range j₁ = hi)
    (hc₀ : IsClosed lo) (hc₁ : IsClosed hi)
    {Z : Finset R2} {v : R2 → X}
    (h : NativePunctureRemovalInput D (fun _ ↦ lo) (fun _ ↦ hi) K Z v) :
    ∃ w : R2 → X, NativePunctureRemovalOutcome D (fun _ ↦ lo) (fun _ ↦ hi) K Z v w := by
  have hι : IsSmoothEmbedding I 𝓘(ℝ, Dart E → Vec3) ∞ ι :=
    ⟨sphereProductInclusion_isImmersion (Dart E),(sphereProductInclusion_isometry (Dart E)).isEmbedding⟩
  have hg := fixed_physical_graph_smoothEmbedding hι
  apply exists_native_puncture_removal_outcome (hΩ).isNondegenerate h
  intro q
  have hp : q.1 ∈ closedStrip := h.punctures_in_strip q.2
  by_cases h₀ : q.1.2 = 0
  · exact native_fixed_boundary_puncture_germ hΩ hι hj₀
      (hr₀.symm ▸ hc₀) h false h₀ hr₀
  by_cases h₁ : q.1.2 = 1
  · exact native_fixed_boundary_puncture_germ hΩ hι hj₁
      (hr₁.symm ▸ hc₁) h true h₁ hr₁
  have hp' : q.1 ∈ openStrip :=
    ⟨lt_of_le_of_ne hp.1 (fun hh ↦ h₀ hh.symm),lt_of_le_of_ne hp.2 h₁⟩
  exact native_interior_puncture_germ hΩ hg.isEmbedding hg.isImmersion.contMDiff h hp'

section Packets

/-- The corrected central and autonomous maps, with the unmodified
signed profiles and summed energy on the same chosen family. -/
def CompactRemovedPuncturePackets
    {N : ℕ} {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {F : ContinuationCentreFamily Pred N}
    {D : ContinuationData Ω} {L₀ L₁ : Set X} {input output : C(ChordInterval, X)}
    (ends : Bool → StripData Ω)
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (S : OrderedCentreRefinement F) (δ B χ : ℝ) (Zc : Finset ℂ) (vc : R2 → X) : Prop :=
  (∃ wc : R2 → X, NativePunctureRemovalOutcome D (fun _ ↦ L₀) (fun _ ↦ L₁)
    univ (physicalPunctures Zc) vc wc ∧
    ∃ (positive : {i : Fin (N + 1) // i ≠ S.zeroIndex} → Bool)
      (Z : {i : Fin (N + 1) // i ≠ S.zeroIndex} → Finset R2)
      (v : {i : Fin (N + 1) // i ≠ S.zeroIndex} → ℂ → X)
      (Q : {i : Fin (N + 1) // i ≠ S.zeroIndex} → Set R2)
      (R : {i : Fin (N + 1) // i ≠ S.zeroIndex} → ℝ)
      (w : {i : Fin (N + 1) // i ≠ S.zeroIndex} → R2 → X),
      (∀ i, NativeEscapingProfile (ends (positive i)) L₀ L₁ univ u S.subsequence (S.centre i)
        (positive i) δ B χ (Z i) (v i) (Q i) (R i) ∧
        NativePunctureRemovalOutcome (ContinuationData.ofStripData (ends (positive i)))
          (fun _ ↦ L₀) (fun _ ↦ L₁) univ (Z i) (realRead (v i)) (w i)) ∧
      (∫ q in closedStrip, localContinuationDensity D wc q) +
        (∑ i, ∫ q in closedStrip,
          localContinuationDensity (ContinuationData.ofStripData (ends (positive i))) (w i) q) ≤ B)

/-- Fill the same actual constant-trace compact central packet and each
signed end. The pre-existing summed energy bound survives exactly. -/
theorem compact_removed_puncture_packets
    {N : ℕ} {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {F : ContinuationCentreFamily Pred N}
    {D : ContinuationData Ω} {L₀ L₁ : Set X} {input output : C(ChordInterval, X)}
    (ends : Bool → StripData Ω)
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (S : OrderedCentreRefinement F) {δ B χ : ℝ} {Zc : Finset ℂ} {vc : R2 → X}
    {j₀ : N₀ → X} {j₁ : N₁ → X}
    (hj₀ : (hΩ).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : (hΩ).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hr₀ : range j₀ = L₀) (hr₁ : range j₁ = L₁)
    (hc₀ : IsClosed L₀) (hc₁ : IsClosed L₁)
    (h : OrderedPunctureRemovalPackets ends (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) univ
      u S δ B χ Zc vc) :
    CompactRemovedPuncturePackets ends u S δ B χ Zc vc := by
  classical
  obtain ⟨hCentral,positive,Z,v,Q,R,hEnds,hB⟩ := h
  obtain ⟨wc,hC⟩ := exists_fixed_compact_sphere_removal_outcome hj₀ hj₁ hr₀ hr₁ hc₀ hc₁ hCentral
  choose w hw using fun i ↦
    exists_fixed_compact_sphere_removal_outcome hj₀ hj₁ hr₀ hr₁ hc₀ hc₁ (hEnds i).2
  refine ⟨wc,hC,positive,Z,v,Q,R,w,fun i ↦ ⟨(hEnds i).1,hw i⟩,?_⟩
  rw [hC.energy_eq_punctured]
  have hSum : (∑ i, ∫ q in closedStrip,
      localContinuationDensity (ContinuationData.ofStripData (ends (positive i))) (w i) q) =
      ∑ i, ∫ q in closedStrip \ (Z i : Set R2),
        localContinuationDensity (ContinuationData.ofStripData (ends (positive i))) (realRead (v i)) q :=
    Finset.sum_congr rfl (fun i _ ↦ (hw i).energy_eq_punctured)
  rwa [hSum]

end Packets


/-- The closed members of exactly the already chosen compact ordered
family. Profiles and residual control refer to the same physical
subsequence, shifts, initial concentration sets and original maps. -/
def CompactRemovedOrderedLevels
    {Pneg Ppos : StripData Ω} {D : ContinuationData Ω}
    {L₀ L₁ : Set X} {input output : C(ChordInterval, X)}
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (δc δe B χ : ℝ) : Prop :=
  let ends := fun positive : Bool ↦ if positive then Ppos else Pneg
  let left := fun _ : Bool ↦ L₀
  let right := fun _ : Bool ↦ L₁
  let target := fun _ : Bool ↦ (univ : Set X)
  ∃ (N : ℕ)
    (F : ContinuationCentreFamily (NativeChargedEscapingProfile ends left right target u δe B χ) N)
    (S : OrderedCentreRefinement F) (Zc : Finset ℂ) (vc : R2 → X),
    (N : ℝ) * χ ≤ B ∧ OrderedCentralLevelOn u S.subsequence δc B Zc vc ∧
    (∀ W : Set R2, IsCompact W → W ⊆ closedStrip →
      ∀ s : ℕ → ℝ, (∀ i, Tendsto (fun n ↦ |s n - S.centre i n|) atTop atTop) →
        Tendsto (fun n ↦ continuationNativeWindowMass u W (S.subsequence n) (s n))
          atTop (𝓝 0)) ∧
    CompactRemovedPuncturePackets ends u S δe B χ Zc vc

/-- All chosen central and signed end punctures are removed without a
new extraction or any new geometric or energy hypothesis on the maps. -/
theorem compact_removed_ordered_levels
    {Pneg Ppos : StripData Ω} {D : ContinuationData Ω}
    {L₀ L₁ : Set X} {input output : C(ChordInterval, X)}
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    {δc δe B χ : ℝ}
    {j₀ : N₀ → X} {j₁ : N₁ → X}
    (hj₀ : (hΩ).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : (hΩ).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hr₀ : range j₀ = L₀) (hr₁ : range j₁ = L₁)
    (hc₀ : IsClosed L₀) (hc₁ : IsClosed L₁)
    (h : CompactOrderedPunctureRemovalLevels (Pneg := Pneg) (Ppos := Ppos) u δc δe B χ) :
    CompactRemovedOrderedLevels (Pneg := Pneg) (Ppos := Ppos) u δc δe B χ := by
  obtain ⟨N,F,S,Zc,vc,hCost,hCent,_,hResidual,_,hRemove⟩ := h
  exact ⟨N,F,S,Zc,vc,hCost,hCent,hResidual,
    compact_removed_puncture_packets (fun positive ↦ if positive then Ppos else Pneg)
      u S hj₀ hj₁ hr₀ hr₁ hc₀ hc₁ hRemove⟩

/-- The completed removal theorem for a literal fixed compact pair and
one given continuation member. -/
def CompactRemovedOrderedLevelsFor
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters) (L₀ L₁ : Set X) : Prop :=
  ∃ δc > 0, ∃ δe > 0, ∃ χ > 0,
    ∀ {input : HamiltonianChord Ppos L₀ L₁} {output : HamiltonianChord Pneg L₀ L₁}
      (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
      {B : ℝ}, (∀ n, (u n).energy ≤ B) →
        CompactRemovedOrderedLevels (Pneg := Pneg) (Ppos := Ppos) u δc δe B χ

/-- Lift a prior exact fixed-pair selected theorem to completely removed
central and end limits on the same ordered sequence. -/
theorem compact_selected_removed_ordered_levels
    {Pneg Ppos : StripData Ω} {F : CompactContinuationFamily (E := E) Pneg Ppos}
    {b : HilbertParameters} {L₀ L₁ : Set X}
    {j₀ : N₀ → X} {j₁ : N₁ → X}
    (hj₀ : (hΩ).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : (hΩ).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hr₀ : range j₀ = L₀) (hr₁ : range j₁ = L₁)
    (hc₀ : IsClosed L₀) (hc₁ : IsClosed L₁)
    (h : CompactOrderedPunctureRemovalLevelsFor F b L₀ L₁) :
    CompactRemovedOrderedLevelsFor F b L₀ L₁ := by
  obtain ⟨δc,hδc,δe,hδe,χ,hχ,hGiven⟩ := h
  refine ⟨δc,hδc,δe,hδe,χ,hχ,?_⟩
  intro input output u B hB
  exact compact_removed_ordered_levels u hj₀ hj₁ hr₀ hr₁ hc₀ hc₁ (hGiven u hB)

end Branes

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.exists_fixed_compact_sphere_removal_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.exists_fixed_compact_sphere_removal_outcome

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.compact_removed_puncture_packets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.compact_removed_puncture_packets

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.compact_removed_ordered_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.compact_removed_ordered_levels

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.compact_selected_removed_ordered_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.compact_selected_removed_ordered_levels
