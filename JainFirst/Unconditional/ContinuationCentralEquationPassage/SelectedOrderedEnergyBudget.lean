module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.OrderedContinuationCore
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.NativeLevelDensityBudget
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.EscapingProfileRefinement
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.NativeLevelDensityBudget

/-! The selected ordered central and charged escaping native profiles
share an entire original energy budget on their already retained subsequence. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "L" => Complex.equivRealProdCLM

omit [I.Boundaryless] in
/-- Density readback from exactly the central fields delivered by the
ordered-core theorem. No independent universal central-limit premise is used. -/
theorem ordered_central_density_readout (hf : form.IsNondegenerate)
    (u : ℕ → ContinuationStrip D lower upper input output)
    {σ : ℕ → ℕ} {δ B : ℝ} {Z : Finset ℂ} {v : R2 → M}
    (hCentral : OrderedCentralLevelOn u σ δ B Z v)
    {q : R2} (hq : q ∈ openStrip \ (physicalPunctures Z : Set R2)) :
    Tendsto (fun n ↦ continuationDensity D (u (σ n)).map q) atTop
      (𝓝 (continuationLimitDensity D v q)) := by
  obtain ⟨_,_,_,_,hval,hs,_,_,_,hj⟩ := hCentral
  have hN : closedStrip ∈ 𝓝 q := Filter.mem_of_superset
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hq.1)
    (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hV : IsOpen ((physicalPunctures Z : Set R2)ᶜ) :=
    (physicalPunctures Z).finite_toSet.isClosed.isOpen_compl
  have hqS : q ∈ closedStrip ∩ (physicalPunctures Z : Set R2)ᶜ :=
    ⟨Ioo_subset_Icc_self hq.1,hq.2⟩
  have hfirst := real_fderivWithin_of_first_jets
    (D := closedStrip)
    (U := (closedStrip ∩ (physicalPunctures Z : Set R2)ᶜ) ∩ v ⁻¹' (extChartAt I (v q)).source)
    (fun z hz ↦ uniqueDiffOn_closedStrip z hz.1.1) (hj (v q) 1)
  have hder := hfirst.tendsto_at ⟨hqS,mem_extChartAt_source (v q)⟩
  simp only [fderivWithin_of_mem_nhds hN] at hder
  exact continuation_density_of_pointwise_first_jet hf (u ∘ σ) hq.1
    ((hs.contMDiffAt (inter_mem hN (hV.mem_nhds hq.2))).mdifferentiableAt (by simp))
    (hval.tendsto_at hqS) hder

section Budget

variable {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ}
    {F : ContinuationCentreFamily Pred N}

/-- The actual ordered signed packets, on precisely S.subsequence, carry
the total-energy estimate. The central term is the original nonautonomous
density; every other term is its retained autonomous endpoint's density. -/
def OrderedNativeLevelEnergyBudget
    (ends : Bool → StripData form) (left right target : Bool → Set M)
    (u : ℕ → ContinuationStrip D lower upper input output)
    (S : OrderedCentreRefinement F) (δ B χ : ℝ) (vc : R2 → M) : Prop :=
  ∃ (positive : {i : Fin (N + 1) // i ≠ S.zeroIndex} → Bool)
    (Z : {i : Fin (N + 1) // i ≠ S.zeroIndex} → Finset R2)
    (v : {i : Fin (N + 1) // i ≠ S.zeroIndex} → ℂ → M)
    (Q : {i : Fin (N + 1) // i ≠ S.zeroIndex} → Set R2)
    (R : {i : Fin (N + 1) // i ≠ S.zeroIndex} → ℝ),
    (∀ i, NativeEscapingProfile (ends (positive i)) (left (positive i))
      (right (positive i)) (target (positive i)) u S.subsequence (S.centre i)
        (positive i) δ B χ (Z i) (v i) (Q i) (R i)) ∧
    IntegrableOn (continuationLimitDensity D vc) closedStrip ∧
    (∀ i, IntegrableOn
      (continuationLimitDensity (ContinuationData.ofStripData (ends (positive i)))
        (v i ∘ Complex.equivRealProdCLM.symm)) closedStrip) ∧
    (∫ q in closedStrip, continuationLimitDensity D vc q) +
      (∑ i, ∫ q in closedStrip,
        continuationLimitDensity (ContinuationData.ofStripData (ends (positive i)))
          (v i ∘ Complex.equivRealProdCLM.symm) q) ≤ B

/-- Select the already-realized charged packets without extracting another
subsequence, and read their exact whole energies with the central level. -/
theorem selected_ordered_native_energy_budget (hf : form.IsNondegenerate)
    (ends : Bool → StripData form) (left right target : Bool → Set M)
    (u : ℕ → ContinuationStrip D lower upper input output)
    (S : OrderedCentreRefinement F) {δ δc B χ : ℝ} {Zc : Finset ℂ} {vc : R2 → M}
    (hCentral : OrderedCentralLevelOn u S.subsequence δc B Zc vc)
    (hProfiles : ∀ i, i ≠ S.zeroIndex →
      NativeChargedEscapingProfile ends left right target u δ B χ S.subsequence (S.centre i))
    (hB : ∀ n, (u n).energy ≤ B) :
    OrderedNativeLevelEnergyBudget ends left right target u S δ B χ vc := by
  classical
  let A := {i : Fin (N + 1) // i ≠ S.zeroIndex}
  choose positive Z v Q R hProf using fun i : A ↦ hProfiles i i.2
  let eAll : Option A → R2 → ℝ := fun i ↦
    match i with
    | none => continuationLimitDensity D vc
    | some i => continuationLimitDensity (ContinuationData.ofStripData (ends (positive i)))
        (v i ∘ Complex.equivRealProdCLM.symm)
  let ZAll : Option A → Finset R2 := fun i ↦
    match i with
    | none => physicalPunctures Zc
    | some i => Z i
  let c : A → ℕ → ℝ := fun i ↦ S.centre i
  have hsep (i j : A) (hne : i ≠ j) :
      Tendsto (fun n ↦ |c i n - c j n|) atTop atTop := by
    have hij : S.order i ≠ S.order j := fun h ↦ hne (Subtype.ext (S.order.injective h))
    exact (F.separated (S.order i) (S.order j) hij).comp S.strict.tendsto_atTop
  have hesc (i : A) : Tendsto (fun n ↦ |c i n|) atTop atTop := by
    have hn : S.order i ≠ 0 := by
      intro h
      apply i.2
      have hh := congrArg (fun x ↦ S.order.symm x) h
      simpa only [OrderedCentreRefinement.zeroIndex,Equiv.symm_apply_apply] using hh
    have hh := (F.separated (S.order i) 0 hn).comp S.strict.tendsto_atTop
    change Tendsto (fun n ↦ |F.centre (S.order i) (S.refineIndex n) -
      F.centre 0 (S.refineIndex n)|) atTop atTop at hh
    change Tendsto (fun n ↦ |F.centre (S.order i) (S.refineIndex n)|) atTop atTop
    simpa only [F.central,sub_zero] using hh
  have hsepAll (i j : Option A) (hne : i ≠ j) :
      Tendsto (fun n ↦ |centreWithZero c i n - centreWithZero c j n|) atTop atTop := by
    cases i with
    | none =>
      cases j with
      | none => exact (hne rfl).elim
      | some j => simpa [centreWithZero,abs_neg] using hesc j
    | some i =>
      cases j with
      | none => simpa [centreWithZero] using hesc i
      | some j => exact hsep i j (fun h ↦ hne (congrArg some h))
  have hDensity (i : Option A) (q : R2) (hq : q ∈ openStrip \ (ZAll i : Set R2)) :
      Tendsto (fun n ↦ continuationDensity D (u (S.subsequence n)).map
        (q + (centreWithZero c i n,0))) atTop (𝓝 (eAll i q)) := by
    cases i with
    | none =>
      simpa only [eAll,centreWithZero,Prod.mk_zero_zero,add_zero] using
        ordered_central_density_readout hf u hCentral hq
    | some i =>
      exact native_escaping_density_readout hf (u ∘ S.subsequence) (c i)
        (hProf i).limit (hProf i).exact_windows hq
  obtain ⟨hI,_,hSum⟩ := sum_entire_continuation_level_energy_le_off_finsets
    (u ∘ S.subsequence) (centreWithZero c) hsepAll ZAll hDensity
    (Eventually.of_forall fun n ↦ hB (S.subsequence n))
  refine ⟨positive,Z,v,Q,R,hProf,hI none,fun i ↦ hI (some i),?_⟩
  simpa only [Fintype.sum_option,eAll] using hSum

end Budget

/-- The ordered-core selection itself may be upgraded with the actual
central-plus-escaping whole-energy budget. It retains exactly the same
subsequence, ordering, concentration set and residual-window theorem. -/
theorem ordered_continuation_core_with_native_energy_budget (hf : form.IsNondegenerate)
    (ends : Bool → StripData form) (left right target : Bool → Set M)
    (u : ℕ → ContinuationStrip D lower upper input output)
    {χ δ δc B : ℝ} (hχ : 0 < χ) (hB : ∀ n, (u n).energy ≤ B)
    (hCentral : ∀ (σ : ℕ → ℕ), StrictMono σ →
      BoundedCentralContinuationLevel (u ∘ σ) δc B)
    (hRealize : RealizeAnyNativeWindow u
      (NativeChargedEscapingProfile ends left right target u δ B χ)) :
    ∃ (N : ℕ)
      (F : ContinuationCentreFamily
        (NativeChargedEscapingProfile ends left right target u δ B χ) N)
      (S : OrderedCentreRefinement F) (Zc : Finset ℂ) (vc : R2 → M),
      (N : ℝ) * χ ≤ B ∧ OrderedCentralLevelOn u S.subsequence δc B Zc vc ∧
      (∀ i, i ≠ S.zeroIndex →
        NativeChargedEscapingProfile ends left right target u δ B χ
          S.subsequence (S.centre i)) ∧
      (∀ W : Set R2, IsCompact W → W ⊆ closedStrip →
        ∀ s : ℕ → ℝ, (∀ i, Tendsto (fun n ↦ |s n - S.centre i n|) atTop atTop) →
        Tendsto (fun n ↦ continuationNativeWindowMass u W (S.subsequence n) (s n))
          atTop (𝓝 0)) ∧
      OrderedNativeLevelEnergyBudget ends left right target u S δ B χ vc := by
  obtain ⟨N,F,S,Zc,vc,hCost,hC,hProfiles,hResidual⟩ :=
    ordered_continuation_core u hχ hB hCentral
      (fun σ τ hσ hτ a h ↦ NativeChargedEscapingProfile.keep σ τ hσ hτ a h)
      (fun σ hσ a h ↦ NativeChargedEscapingProfile.charge σ hσ a h) hRealize
  exact ⟨N,F,S,Zc,vc,hCost,hC,hProfiles,hResidual,
    selected_ordered_native_energy_budget hf ends left right target u S hC hProfiles hB⟩

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.ordered_central_density_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.ordered_central_density_readout

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.selected_ordered_native_energy_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.selected_ordered_native_energy_budget


/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.ordered_continuation_core_with_native_energy_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.ordered_continuation_core_with_native_energy_budget
