module

public import JainFirst.Unconditional.ContinuationRemovable.RemovalEnergy
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SelectedOrderedEnergyBudget
import all JainFirst.StripCompactnessRescaling
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! The selected cylindrical levels give genuine puncture-removal inputs
in the original real source. The central continuation and signed exact
autonomous ends retain their respective equations, labels and confinement
and keep the same selected maps, punctures and energy budget. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer StripCompactness EquationPassage ContinuationEndWindowPassage
  ContinuationCentralEquationPassage Extraction.SmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 600000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "L" => Complex.equivRealProdCLM

section Input

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form} {P : StripData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- All the local analytical inputs for the exact native removal problem.
The members of `Z` are the supplied finite concentration points, not a
new exceptional set. Boundary labels are read in the original real source. -/
structure NativePunctureRemovalInput (D : ContinuationData form)
    (lo hi : ℝ → Set M) (K : Set M) (Z : Finset R2) (v : R2 → M) : Prop where
  punctures_in_strip : (Z : Set R2) ⊆ closedStrip
  target_compact : IsCompact K
  smooth_off : ContMDiffOn IR I ∞ v (closedStrip \ (Z : Set R2))
  equation_off : ∀ q ∈ openStrip \ (Z : Set R2), LocalContinuationEquation D v q
  lower_trace_off : ∀ s, (s,0) ∉ (Z : Set R2) → v (s,0) ∈ lo s
  upper_trace_off : ∀ s, (s,1) ∉ (Z : Set R2) → v (s,1) ∈ hi s
  confined_off : MapsTo v (closedStrip \ (Z : Set R2)) K
  finite_energy : IntegrableOn (localContinuationDensity D v) closedStrip

/-- The assigned finite punctures do not alter the integral of the exact
native limit density. -/
theorem localContinuation_punctured_energy_eq (D : ContinuationData form) (v : R2 → M)
    (Z : Finset R2) :
    (∫ q in closedStrip \ (Z : Set R2), localContinuationDensity D v q) =
      ∫ q in closedStrip, localContinuationDensity D v q := by
  apply setIntegral_congr_set
  have hZ : ∀ᵐ q : R2 ∂volume, q ∉ (Z : Set R2) :=
    measure_eq_zero_iff_ae_notMem.1 (Z.measure_zero volume)
  filter_upwards [hZ] with q hq
  exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,hq⟩⟩

private theorem localContinuationEquation_of_complexLinear
    {v : R2 → M} {z : R2}
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((D.complexStructure.freezeSmooth z).almostComplexStructureAt (v z))
      (form.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ D.hamiltonian (w,x)) v z).toLinearMap) :
    LocalContinuationEquation D v z := by
  rw [isComplexLinearMap_stdComplexLine_iff] at h
  simp only [ContinuousLinearMap.coe_coe,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineReal,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineImag] at h
  simpa only [LocalContinuationEquation,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply,
    ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
    SmoothTwoForm.hamiltonianVectorField_const,Pi.zero_apply,sub_zero,
    stdComplexLineReal_eq,stdComplexLineImag_eq] using h

private theorem localContinuationEquation_of_autonomous
    {v : ℂ → M} {q : R2} (h : FloerEquationAt P v q) :
    LocalContinuationEquation (ContinuationData.ofStripData P) (realRead v) q := by
  have he : mfderiv IR I (realRead v) q (1,0) +
      (ContinuationData.ofStripData P).complexStructure.tangentEndomorphism (q,realRead v q)
        (mfderiv IR I (realRead v) q (0,1) -
          form.hamiltonianVectorField (fun x ↦ (ContinuationData.ofStripData P).hamiltonian (q,x))
            (realRead v q)) = 0 := by
    unfold FloerEquationAt at h
    simpa only [ContinuationData.ofStripData,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp_toEndomorphism_apply,ContMDiffMap.coeFn_mk] using h
  unfold LocalContinuationEquation
  rw [eq_neg_of_add_eq_zero_left he,map_neg,
    ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply,neg_neg]

private theorem physicalPunctures_in_closedStrip {Z : Finset ℂ}
    (hZ : (Z : Set ℂ) ⊆ complexStrip) :
    (physicalPunctures Z : Set R2) ⊆ closedStrip := by
  intro q hq
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.1 hq
  exact hZ hz

/-- An unchanged zero-shift level, with the original moving traces and
finite energy, supplies the literal native local removal inputs. The
confinement of all approximants passes to their exact unchanged limit. -/
theorem ordered_central_puncture_removal_input
    (u : ℕ → ContinuationStrip D lower upper input output) {σ : ℕ → ℕ}
    {δ B : ℝ} {Z : Finset ℂ} {v : R2 → M} {K : Set M} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (stripMap (u n).map) closedStrip K)
    (h : OrderedCentralLevelOn u σ δ B Z v)
    (hE : IntegrableOn (continuationLimitDensity D v) closedStrip) :
    NativePunctureRemovalInput D (lower ∘ stripParameter) (upper ∘ stripParameter)
      K (physicalPunctures Z) v := by
  obtain ⟨hZ,_,_,_,hVal,hs,hEq,hLo,hUp,_⟩ := h
  refine ⟨physicalPunctures_in_closedStrip hZ,hK,hs,?_,?_,?_,?_,?_⟩
  · intro q hq
    exact localContinuationEquation_of_complexLinear (hEq q hq)
  · intro s hs
    exact hLo _ ⟨⟨le_rfl,zero_le_one⟩,hs⟩ rfl
  · intro s hs
    exact hUp _ ⟨⟨zero_le_one,le_rfl⟩,hs⟩ rfl
  · intro q hq
    exact hK.isClosed.mem_of_tendsto (hVal.tendsto_at hq)
      (Eventually.of_forall fun n ↦ hConf (σ n) hq.1)
  · rwa [localContinuationDensity_eq_native_limit]

private theorem map_real_complex_unpunctured (Z : Finset R2) :
    MapsTo Complex.equivRealProdCLM.symm (realUnpunctured Z) (complexUnpunctured Z) := by
  intro q hq
  refine ⟨hq.1,?_⟩
  change L (Complex.equivRealProdCLM.symm q) ∉ (Z : Set R2)
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact hq.2

/-- At each selected signed end, all unchanged real removal inputs read
off the very same native autonomous limit, keeping its actual branes and
original compact window. The approximants are not made autonomous globally. -/
theorem ordered_escaping_puncture_removal_input
    (u : ℕ → ContinuationStrip D lower upper input output) {σ : ℕ → ℕ} {a : ℕ → ℝ}
    {positive : Bool} {δ B χ : ℝ} {Z : Finset R2} {v : ℂ → M} {Q : Set R2} {T : ℝ}
    {L₀ L₁ K : Set M} (hK : IsCompact K)
    (h : NativeEscapingProfile P L₀ L₁ K u σ a positive δ B χ Z v Q T)
    (hE : IntegrableOn (continuationLimitDensity (ContinuationData.ofStripData P) (realRead v))
      closedStrip) :
    NativePunctureRemovalInput (ContinuationData.ofStripData P) (fun _ ↦ L₀) (fun _ ↦ L₁)
      K Z (realRead v) := by
  obtain ⟨hs,_,_⟩ := native_escaping_real_readout (u ∘ σ) a h.limit
  obtain ⟨_,hvK,_,hv₀,hv₁,hEq,_⟩ := h.limit
  have hMap := map_real_complex_unpunctured Z
  refine ⟨h.concentration_in_strip,hK,hs,?_,?_,?_,?_,?_⟩
  · intro q hq
    exact localContinuationEquation_of_autonomous (hEq q hq.1 hq.2)
  · intro s h
    have hq : (s,0) ∈ realUnpunctured Z := ⟨⟨le_rfl,zero_le_one⟩,h⟩
    exact hv₀ _ (hMap hq) (Complex.equivRealProdCLM_symm_apply_im (s,0))
  · intro s h
    have hq : (s,1) ∈ realUnpunctured Z := ⟨⟨zero_le_one,le_rfl⟩,h⟩
    exact hv₁ _ (hMap hq) (Complex.equivRealProdCLM_symm_apply_im (s,1))
  · intro q hq
    exact hvK (hMap hq)
  · rwa [localContinuationDensity_eq_native_limit]

variable {N : ℕ} {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {F : ContinuationCentreFamily Pred N}

/-- The exact same ordered central map and each chosen signed profile are
ready for native puncture removal. The energy comparison is on the physical
punctured strip, not a rescaled energy. All individual end witnesses are
still indexed by the very same ordered family. -/
def OrderedPunctureRemovalPackets
    (ends : Bool → StripData form) (lo hi target : Bool → Set M) (Kc : Set M)
    (u : ℕ → ContinuationStrip D lower upper input output)
    (S : OrderedCentreRefinement F) (δ B χ : ℝ) (Zc : Finset ℂ) (vc : R2 → M) : Prop :=
  NativePunctureRemovalInput D (lower ∘ stripParameter) (upper ∘ stripParameter)
    Kc (physicalPunctures Zc) vc ∧
  ∃ (sign : {i : Fin (N + 1) // i ≠ S.zeroIndex} → Bool)
    (Z : {i : Fin (N + 1) // i ≠ S.zeroIndex} → Finset R2)
    (v : {i : Fin (N + 1) // i ≠ S.zeroIndex} → ℂ → M)
    (Q : {i : Fin (N + 1) // i ≠ S.zeroIndex} → Set R2)
    (R : {i : Fin (N + 1) // i ≠ S.zeroIndex} → ℝ),
    (∀ i, NativeEscapingProfile (ends (sign i)) (lo (sign i)) (hi (sign i)) (target (sign i))
      u S.subsequence (S.centre i) (sign i) δ B χ (Z i) (v i) (Q i) (R i) ∧
      NativePunctureRemovalInput (ContinuationData.ofStripData (ends (sign i)))
        (fun _ ↦ lo (sign i)) (fun _ ↦ hi (sign i)) (target (sign i)) (Z i) (realRead (v i))) ∧
    (∫ q in closedStrip \ (physicalPunctures Zc : Set R2), localContinuationDensity D vc q) +
      (∑ i, ∫ q in closedStrip \ (Z i : Set R2),
        localContinuationDensity (ContinuationData.ofStripData (ends (sign i))) (realRead (v i)) q) ≤ B

/-- All the same selected witnesses and the same summed original energy
pass to the objects needed for finite-puncture removal. -/
theorem ordered_native_puncture_removal_packets
    (ends : Bool → StripData form) (lo hi target : Bool → Set M)
    (u : ℕ → ContinuationStrip D lower upper input output)
    (S : OrderedCentreRefinement F) {δ δc B χ : ℝ} {Zc : Finset ℂ} {vc : R2 → M}
    {Kc : Set M} (hKc : IsCompact Kc) (hK : ∀ positive, IsCompact (target positive))
    (hConf : ∀ n, MapsTo (stripMap (u n).map) closedStrip Kc)
    (hCentral : OrderedCentralLevelOn u S.subsequence δc B Zc vc)
    (hBudget : OrderedNativeLevelEnergyBudget ends lo hi target u S δ B χ vc) :
    OrderedPunctureRemovalPackets ends lo hi target Kc u S δ B χ Zc vc := by
  obtain ⟨sign,Z,v,Q,R,hProf,hInt,hEndInt,hSum⟩ := hBudget
  refine ⟨ordered_central_puncture_removal_input u hKc hConf hCentral hInt,
    sign,Z,v,Q,R,fun i ↦ ⟨hProf i,?_⟩,?_⟩
  · exact ordered_escaping_puncture_removal_input u (hK (sign i)) (hProf i) (hEndInt i)
  · simp only [localContinuation_punctured_energy_eq]
    simpa only [localContinuationDensity_eq_native_limit,realRead] using hSum

end Input

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.localContinuation_punctured_energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.localContinuation_punctured_energy_eq

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.ordered_central_puncture_removal_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.ordered_central_puncture_removal_input

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.ordered_escaping_puncture_removal_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.ordered_escaping_puncture_removal_input

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.ordered_native_puncture_removal_packets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.ordered_native_puncture_removal_packets

