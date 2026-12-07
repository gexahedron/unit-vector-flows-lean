module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryBudget
public import JainFirst.Pairwise.NativeCylindricalBrokenNoConcentration
public import JainFirst.Pairwise.NativeCylindricalRigidConvergence
public import JainFirst.Pairwise.NativeCylindricalRigidProfiles

/-!
# Exhaustive selected profiles for an actual index-two cylindrical sequence

All profiles are selected from the SAME original confined sequence and
carry complete matched Hamiltonian chords, original-density convergence,
empty concentration, ordered escaping centres and uniformly small residual
windows. Regularity and the original chain energy-index identity permit at
most two levels. This is the forward extraction half of compactification;
it does not construct a gluing collar or assert its converse coverage.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open Floer Floer.V4 NativeInterface.V2 JainFirst.Pairwise.GraphTrace StripCompactness
  JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

local instance indexTwoBoundaryProfilesExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)

local notation "m[" u "]" => levelIndex D j₀ j₁ hRange₀ hRange₁ selection u
local notation "Σm[" c "]" => chainIndex D j₀ j₁ hRange₀ hRange₁ selection c

/-- Actual exhaustive profile data of the one original sequence. The
record keeps the existing native selected profiles, not an abstract list
of maps or energies. Its number of levels is `length + 1`. -/
structure ExhaustiveProfiles
    {input output : HamiltonianChord A L₀ L₁} (u : ℕ → Strip A input output) where
  cost : ℝ
  cost_pos : 0 < cost
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  length : ℕ
  center : Fin (length + 1) → ℕ → ℝ
  profile : ∀ i, ConfinedSelectedStripProfile
    (cobordismFixedBoundary_fullAmbientInclusion D) (u ∘ subsequence) (center i) cost
  ordered : ∀ i j, i < j → Tendsto (fun n ↦ center j n - center i n) atTop atTop
  concentration_empty : ∀ i, (profile i).concentration = ∅
  nonstationary : ∀ i, (profile i).strip.Nonstationary
  matched : ∀ i : Fin length, (profile i.castSucc).input = (profile i.succ).output
  output_eq : (profile 0).output = output
  input_eq : (profile (Fin.last length)).input = input
  energy_le : (∑ i, (profile i).strip.energy) ≤ (u 0).energy
  residual_small : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
    (∀ i, R ≤ |s - center i n|) → (u (subsequence n)).longitudinalWindowMass s 2 < ε

/-- The existing retained-chain object of these exact profiles. -/
def ExhaustiveProfiles.toRetainedProfileChain
    {input output : HamiltonianChord A L₀ L₁} {u : ℕ → Strip A input output}
    (C : ExhaustiveProfiles D u) : RetainedProfileChain (u ∘ C.subsequence) where
  length := C.length
  center := C.center
  profile i := (C.profile i).toRetainedProfile
  separated := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact tendsto_atTop_mono (fun n ↦ by rw [abs_sub_comm]; exact le_abs_self _)
        (C.ordered i j h)
    · exact tendsto_atTop_mono (fun n ↦ le_abs_self _) (C.ordered j i h)
  matched := C.matched
  output_eq := C.output_eq
  input_eq := C.input_eq

/-- The same levels as the existing full-chord matched chain. -/
def ExhaustiveProfiles.toMatchedChain
    {input output : HamiltonianChord A L₀ L₁} {u : ℕ → Strip A input output}
    (C : ExhaustiveProfiles D u) : MatchedChain A L₀ L₁ input output :=
  C.toRetainedProfileChain.toMatchedChain

/-- No abstract compactness premise is supplied: use the proved confined
analytic gap and profile selector on the original datum. No concentration
is supplied either: it follows from the same selected physical index-two
exclusion on every translated selected subsequence. -/
theorem exists_exhaustive_profiles_index_two
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (hMass : ProfileBubbleMass D j₀ j₁ hRange₀ hRange₁ selection)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    {K : Set (Xₘ D)} (hCompact : IsCompact K)
    (hWindow : ∀ {input output : HamiltonianChord A L₀ L₁} (v : Strip A input output),
      range v.map ⊆ K)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hFinite : Finite (HamiltonianChord A L₀ L₁))
    (hTrans : ∀ (g : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    {input output : HamiltonianChord A L₀ L₁} (hEnds : input ≠ output)
    (u : ℕ → Strip A input output) (hTwo : ∀ n, m[u n] = 2) :
    ∃ C : ExhaustiveProfiles D u, C.length ≤ 1 := by
  classical
  have hB (n : ℕ) : (u n).energy ≤ (u 0).energy :=
    (NativeCylindricalRigid.energy_eq_first_of_constant_index
      D j₀ j₁ hRange₀ hRange₁ selection hEI u hTwo n).le
  have huK (n : ℕ) : range (u n).map ⊆ K := hWindow (u n)
  have he := cobordismFixedBoundary_fullAmbientInclusion_isometry D
  have he' := (cobordismFixedBoundary_fullAmbientInclusion D).isImmersion
  have hT := pointwise_transverse_of_chord_transverse
    D j₀ j₁ hRange₀ hRange₁ A hZero hTrans
  have hDisc : IsDiscrete (L₀ ∩ L₁) :=
    (finite_inter_of_finite_chords hZero hFinite).isDiscrete
  obtain ⟨d, hd, hGap⟩ := exists_confined_analytic_energyGap A (hω D) he he' hL₀ hL₁
    hRange₀.symm hRange₁.symm hC₀ hC₁ hZero hT hCompact
  obtain ⟨χ, hχ, hSel⟩ := exists_confined_selected_profiles A (hω D) he he' hL₀ hL₁
    hRange₀.symm hRange₁.symm hC₀ hC₁ hZero hDisc hCompact hd
    (fun {_ _} w hw hn ↦ hGap _ _ w hw hn)
  obtain ⟨N, σ, c, hσ, -, hOrder, -, hProf, hSmall⟩ := hSel u hB huK
  let p : ∀ i, ConfinedSelectedStripProfile (cobordismFixedBoundary_fullAmbientInclusion D)
    (u ∘ σ) (c i) χ := fun i ↦ (hProf i).some
  have hZ (i : Fin N) : (p i).concentration = ∅ :=
    NativeCylindricalBroken.selected_profile_concentration_empty D j₀ j₁ hRange₀ hRange₁ selection
      hEI hMass hReg hEnds (u ∘ σ) (fun n ↦ hTwo (σ n)) hχ (p i)
  have hNonstat (i : Fin N) : (p i).strip.Nonstationary :=
    NativeCylindricalRigid.selected_nonstationary_of_concentration_empty D (p i) (hZ i)
  cases N with
  | zero =>
    have hMassSmall : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
        (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
          ((u ∘ σ) n).complexDensity z) < ε := by
      intro ε hε
      obtain ⟨R, -, hR⟩ := hSmall ε hε
      filter_upwards [hR] with n hn s
      exact hn s fun i ↦ i.elim0
    obtain ⟨n, hn⟩ := (eventually_stationary_of_all_windows_small_confined A he he' (hω D)
      hL₀ hL₁ hRange₀.symm hRange₁.symm hC₀ hC₁ hZero hT hCompact (u ∘ σ)
      (fun n ↦ hB (σ n)) (fun n ↦ huK (σ n)) hMassSmall).exists
    exact False.elim (hn (NativeInterface.V2.nonstationary_of_distinct_chords (u (σ n)) hEnds))
  | succ N =>
    obtain ⟨hOut, hMatch, hIn⟩ := selected_finite_endpoints_confined A he he' (hω D) hL₀ hL₁
      hRange₀.symm hRange₁.symm hC₀ hC₁ hZero hDisc hCompact (u := u ∘ σ)
      (fun n ↦ hB (σ n)) (fun n ↦ huK (σ n)) p hOrder hSmall
    have hSep (i j : Fin (N + 1)) (hij : i ≠ j) :
        Tendsto (fun n ↦ |c i n - c j n|) atTop atTop := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact tendsto_atTop_mono (fun n ↦ by rw [abs_sub_comm]; exact le_abs_self _)
          (hOrder i j h)
      · exact tendsto_atTop_mono (fun n ↦ le_abs_self _) (hOrder j i h)
    let chain : RetainedProfileChain (u ∘ σ) := {
      length := N
      center := c
      profile := fun i ↦ (p i).toRetainedProfile
      separated := hSep
      matched := hMatch
      output_eq := hOut.symm
      input_eq := hIn }
    have hEnergy : chain.toMatchedChain.energy ≤ (u 0).energy :=
      NativeCylindricalRigid.retainedChain_energy_le_of_uniform_bound D chain (fun n ↦ hB (σ n))
    have hN : N ≤ 1 := chain_length_le_one_of_index_two D j₀ j₁ hRange₀ hRange₁ selection
      hEI hReg (u 0) (hTwo 0) chain.toMatchedChain hEnergy hNonstat
    exact ⟨{
      cost := χ
      cost_pos := hχ
      subsequence := σ
      strictMono := hσ
      length := N
      center := c
      profile := p
      ordered := hOrder
      concentration_empty := hZ
      nonstationary := hNonstat
      matched := hMatch
      output_eq := hOut.symm
      input_eq := hIn
      energy_le := hEnergy
      residual_small := hSmall }, hN⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_exhaustive_profiles_index_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_exhaustive_profiles_index_two
