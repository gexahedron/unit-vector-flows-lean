module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SelectedChargedEndpointData
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SelectedOrderedEnergyBudget
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.EscapingHorizontalReadback
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CompactGaugedTailWidth
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CylindricalTailWidthHook
import all JainFirst.StripCompactnessRescaling

/-! Ordered zero-shift and escaping autonomous levels for a fixed required
compact continuation problem, retaining both physical endpoint Hamiltonians. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer Floer.V4 StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy
open JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationCentralSmallEnergy JainFirst.Unconditional.EquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {E : Type} [Fintype E]
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "R2" => (ℝ × ℝ)
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "I" => sphereProductModel (Dart E)
local notation "ι" => sphereProductInclusion (Dart E)

def CompactOrderedContinuationLevels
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
    (∀ i, i ≠ S.zeroIndex → NativeChargedEscapingProfile ends left right target u δe B χ
      S.subsequence (S.centre i)) ∧
    (∀ W : Set R2, IsCompact W → W ⊆ closedStrip →
      ∀ s : ℕ → ℝ, (∀ i, Tendsto (fun n ↦ |s n - S.centre i n|) atTop atTop) →
        Tendsto (fun n ↦ continuationNativeWindowMass u W (S.subsequence n) (s n))
          atTop (𝓝 0)) ∧
    OrderedNativeLevelEnergyBudget ends left right target u S δe B χ vc

/-- All input incidences and endpoint gaps are the retained physical
fixed-brane endpoint data; the theorem retains the exact given K. -/
theorem compact_selected_ordered_continuation_levels
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters) {j₀ : N₀ → X} {j₁ : N₁ → X}
    (hj₀ : (compactAll_sphereForm_nondegenerate E).IsLagrangianEmbedding I₀ j₀)
    (hj₁ : (compactAll_sphereForm_nondegenerate E).IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    (hFinite : ∀ positive : Bool,
      Finite (HamiltonianChord (if positive then Ppos else Pneg) (range j₀) (range j₁)))
    (hGap : ∃ η > 0, ∀ positive : Bool,
      CompactNativeTailCost (if positive then Ppos else Pneg) (range j₀) (range j₁) η) :
    ∃ δc > 0, ∃ δe > 0, ∃ χ > 0,
      ∀ {input : HamiltonianChord Ppos (range j₀) (range j₁)}
        {output : HamiltonianChord Pneg (range j₀) (range j₁)}
        (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ range j₀) (fun _ ↦ range j₁)
          input.val output.val)
        {B : ℝ}, (∀ n, (u n).energy ≤ B) →
          CompactOrderedContinuationLevels (Pneg := Pneg) (Ppos := Ppos) u δc δe B χ := by
  let ends := fun positive : Bool ↦ if positive then Ppos else Pneg
  let left := fun _ : Bool ↦ range j₀
  let right := fun _ : Bool ↦ range j₁
  let target := fun _ : Bool ↦ (univ : Set X)
  let hf := compactAll_sphereForm_nondegenerate E
  obtain ⟨δg,hδg,C,hC,hGrad⟩ := compact_all_members_small_energy F b hj₀ hj₁ hc₀ hc₁
  obtain ⟨δc,hδc,hCenter⟩ := compact_selected_bounded_central_continuation_level F b hj₀ hj₁ hc₀ hc₁
  obtain ⟨δe,hδe,hExtract⟩ := compact_selected_native_signed_endpoint_extraction F b
    hj₀ hj₁ hc₀ hc₁ rfl rfl
  obtain ⟨η,hη,hGap⟩ := hGap
  let χ := min δe (η/2)
  have hχ : 0 < χ := lt_min hδe (half_pos hη)
  have hχe : χ ≤ δe := min_le_left _ _
  have hχη : χ < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  refine ⟨δc,hδc,δe,hδe,χ,hχ,?_⟩
  intro input output u B hB
  have hExtract' := hExtract hδe le_rfl u hB
  have hCenter' (σ : ℕ → ℕ) (_ : StrictMono σ) :=
    hCenter (u ∘ σ) (fun n ↦ hB (σ n))
  have hTailNonstat (positive : Bool)
      (x y : HamiltonianChord (ends positive) (left positive) (right positive))
      (w : Strip (ends positive) x y) (hn : w.Nonstationary) : χ < w.energy :=
    hχη.trans_le (hGap positive x y w hn)
  have hRealize (positive : Bool) :
      NativeUnpuncturedTailSequenceRealization (ends positive)
        (left positive) (right positive) (target positive) u := by
    intro σ a v hσ he hLim hInt hPos
    have hSaved := hLim
    obtain ⟨hv,_,_,hv₀,hv₁,hEq,_⟩ := hLim
    have hvC : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v complexStrip := by
      simpa only [complexUnpunctured,Finset.coe_empty,compl_empty,preimage_univ,inter_univ] using hv
    have hEq' (q : R2) (hq : q ∈ closedStrip) (hq' : q ∈ openStrip) :
        FloerEquationAt (ends positive) v q := hEq q hq' (by simp)
    have hEq0 : ∀ q ∈ openStrip, FloerEquationAt (ends positive) v q :=
      fun q hq ↦ hEq' q ⟨hq.1.le,hq.2.le⟩ hq
    have h0 (z : ℂ) (hz : z.im = 0) : v z ∈ range j₀ :=
      hv₀ z ⟨by change z.im ∈ Icc (0 : ℝ) 1; simp [hz],by simp⟩ hz
    have h1 (z : ℂ) (hz : z.im = 1) : v z ∈ range j₁ :=
      hv₁ z ⟨by change z.im ∈ Icc (0 : ℝ) 1; simp [hz],by simp⟩ hz
    have hI : ContMDiff I 𝓘(ℝ, Dart E → Vec3) 1 ι :=
      (sphereProductInclusion_contMDiff (Dart E)).of_le (by simp)
    obtain ⟨R,B',hB',hH⟩ := escaping_horizontal_bound_of_original_small_energy hf
      (sphereProductInclusion_isometry (Dart E)) hI hδg hC (u ∘ σ) a
      (fun n {z r} hz hr hr4 hE ↦ hGrad (u (σ n)) hz hr hr4 hE)
      hSaved he hInt (native_escaping_limit_density_ae_nonneg hEq0)
    have hw := compact_gauged_tail_width_of_native (ends positive) hvC hEq0 hInt hB'
      (by norm_num : (0 : ℝ) < 1 / 16) hH
    obtain ⟨i,o,w,hVal,_,_,hEnergy⟩ :=
      exists_compact_hamiltonian_strip_of_unpunctured_limit (ends positive)
        (sphereProductForm_isSymplectic (Dart E)) hc₀.isCompact hc₁ (hFinite positive)
        hvC hEq0 h0 h1 hInt hw
    exact ⟨i,o,w,hVal,hEnergy⟩
  have hReal : RealizeAnyNativeWindow u
      (NativeChargedEscapingProfile ends left right target u δe B χ) := by
    intro W hW hWS σ hσ a ha d hd hLimsup
    exact exists_native_charged_escaping_profile_refinement_from_sequence hf u hχe hB
      hExtract' selectedContinuationEndpointCut
      (compact_selected_signed_collar F b (range j₀) (range j₁)) hRealize hTailNonstat
      hW hWS σ hσ a ha d hd hLimsup
  exact ordered_continuation_core_with_native_energy_budget hf ends left right target u hχ hB
    hCenter' hReal

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_selected_ordered_continuation_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_selected_ordered_continuation_levels
