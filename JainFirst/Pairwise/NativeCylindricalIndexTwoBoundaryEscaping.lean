module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryProfiles

/-!
# Every genuinely escaping index-two sequence has exactly two rigid levels

The escape condition is stated in the original native translation quotient:
no subsequence converges to an unbroken native strip. The existing entire
compactified-map convergence theorem for one exhaustive profile rules out
one level. This gives the forward boundary type and exact energy for the
same original sequence, not a converse gluing theorem or a collar.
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

local instance indexTwoBoundaryEscapingExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

/-- A boundary-escaping sequence has no unbroken limit in the original
native quotient, along any strict subsequence. It does not impose an
unrelated compactification topology or declare an arbitrary matched pair
to be a boundary point. -/
def NoUnbrokenSubsequence {input output : HamiltonianChord A L₀ L₁}
    (u : ℕ → Strip A input output) (hu : ∀ n, (u n).Nonstationary) : Prop :=
  ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ (v : Strip A input output) (hv : v.Nonstationary),
    ¬ Tendsto (fun n ↦ stripPoint A input output ⟨u (σ n), hu (σ n)⟩) atTop
      (𝓝 (stripPoint A input output ⟨v,hv⟩))

/-- The selected chain is not called broken merely because a centre was
chosen: a single exhaustive actual profile converges in the original
unbroken quotient, so a sequence escaping there cannot have one level. -/
theorem ExhaustiveProfiles.length_pos_of_no_unbroken_subsequence
    {input output : HamiltonianChord A L₀ L₁} {u : ℕ → Strip A input output}
    (C : ExhaustiveProfiles D u)
    (hu : ∀ n, (u n).Nonstationary)
    (hEscape : NoUnbrokenSubsequence D u hu)
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (hTwo : ∀ n, m[u n] = 2)
    {K : Set (Xₘ D)} (hCompact : IsCompact K)
    (hWindow : ∀ {i o : HamiltonianChord A L₀ L₁} (v : Strip A i o), range v.map ⊆ K)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hFinite : Finite (HamiltonianChord A L₀ L₁)) :
    0 < C.length := by
  by_contra hn
  have hLength : C.length = 0 := by omega
  have hLast : (Fin.last C.length : Fin (C.length + 1)) = 0 := by
    apply Fin.ext
    simpa using hLength
  have hInput : (C.profile 0).input = input := by
    have hTyped : (C.profile (Fin.last C.length)).input = input := C.input_eq
    have hTransport : (C.profile (Fin.last C.length)).input = (C.profile 0).input :=
      congrArg (fun i : Fin (C.length + 1) => (C.profile i).input) hLast
    exact hTransport.symm.trans hTyped
  have hSmall : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      R ≤ |s - C.center 0 n| → (u (C.subsequence n)).longitudinalWindowMass s 2 < ε := by
    intro ε hε
    obtain ⟨R,hR,hSmall⟩ := C.residual_small ε hε
    refine ⟨R,hR,?_⟩
    filter_upwards [hSmall] with n hn s hs
    apply hn s
    intro i
    have hi : i = (0 : Fin (C.length + 1)) := by
      apply Fin.ext
      have hib := i.isLt
      simp only [hLength] at hib
      omega
    simpa only [hi] using hs
  have hB (n : ℕ) : (u n).energy ≤ (u 0).energy :=
    (NativeCylindricalRigid.energy_eq_first_of_constant_index
      D j₀ j₁ hRange₀ hRange₁ selection hEI u hTwo n).le
  have hDisc : IsDiscrete (L₀ ∩ L₁) :=
    (finite_inter_of_finite_chords hZero hFinite).isDiscrete
  obtain ⟨v,hv,-,-,hq⟩ := NativeCylindricalRigid.singleProfile_tendsto_quotient
    (cobordismFixedBoundary_fullAmbientInclusion_isometry D)
    (cobordismFixedBoundary_fullAmbientInclusion D).isImmersion
    (hω D) hL₀ hL₁ hRange₀.symm hRange₁.symm hC₀ hC₁ hZero hDisc hCompact
    (C.profile 0) (fun n ↦ hB (C.subsequence n))
    (fun n ↦ hWindow (u (C.subsequence n)))
    (C.concentration_empty 0) C.output_eq.symm hInput hSmall (fun n ↦ hu (C.subsequence n))
  exact hEscape C.subsequence C.strictMono v hv hq

/-- Every sequence escaping in the original unbroken quotient has an
actual ordered two-level native profile chain. Both full indices are one,
the complete intermediate chord matches, and the sum of energies equals
the energy of the original index-two strips. All profile and residual
window data remain attached to the same chosen subsequence. -/
theorem exists_two_rigid_profiles_of_no_unbroken_subsequence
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
    (u : ℕ → Strip A input output) (hTwo : ∀ n, m[u n] = 2)
    (hu : ∀ n, (u n).Nonstationary) (hEscape : NoUnbrokenSubsequence D u hu) :
    ∃ C : ExhaustiveProfiles D u, C.length = 1 ∧
      (∀ i, m[(C.profile i).strip] = 1) ∧
      C.toMatchedChain.energy = (u 0).energy := by
  obtain ⟨C,-⟩ := exists_exhaustive_profiles_index_two D j₀ j₁ hRange₀ hRange₁ selection
    hEI hMass hReg hCompact hWindow hZero hL₀ hL₁ hC₀ hC₁ hFinite hTrans hEnds u hTwo
  have hPos := ExhaustiveProfiles.length_pos_of_no_unbroken_subsequence
    D j₀ j₁ hRange₀ hRange₁ selection C hu hEscape hEI hTwo hCompact hWindow hZero hL₀ hL₁ hC₀ hC₁ hFinite
  have hResult := broken_chain_index_one_and_energy D j₀ j₁ hRange₀ hRange₁ selection
    hEI hReg (u 0) (hTwo 0) C.toMatchedChain C.energy_le C.nonstationary hPos
  exact ⟨C,hResult⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_two_rigid_profiles_of_no_unbroken_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_two_rigid_profiles_of_no_unbroken_subsequence
