module

public import JainFirst.Pairwise.NativeCylindricalRigidConcentration

/-!
# The single actual profile of an index-one cylindrical sequence

The confined extraction theorem supplies ordered profiles and residual
small local windows.  The physical no-concentration theorem removes each
selected concentration set.  Regularity then makes every selected level
contribute a positive full index, while the disjoint-footprint energy
budget and original relative energy-index identity bound their total by
one.  The result is one nonstationary full-endpoint native profile with
exactly the original energy and selected index.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalRigid

open Floer Floer.V4 JainFirst.Pairwise.GraphTrace StripCompactness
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

local instance rigidProfilesExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

/-- The selected concentration set is empty when every translated original
sequence has no physical concentration.  This uses the selected profile's
actual concentration-mass field and the unit-Jacobian shift identity. -/
theorem selected_concentration_eq_empty
    {input output : HamiltonianChord A L₀ L₁} {u : ℕ → Strip A input output}
    {c : ℕ → ℝ} {χ : ℝ}
    (p : ConfinedSelectedStripProfile (cobordismFixedBoundary_fullAmbientInclusion D) u c χ)
    (hχ : 0 < χ)
    (hNone : ¬ Concentrates D (fun n ↦ (u n).longitudinalShift (c n))) :
    p.concentration = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.2
  intro z hz
  apply hNone
  refine ⟨z, χ, hχ, ?_⟩
  intro ρ hρ
  filter_upwards [p.concentration_mass z hz ρ hρ] with n hn
  rw [(u n).longitudinalShift_mass (c n)
    (measurableSet_ball.inter isClosed_complexStrip.measurableSet)]
  exact hn

/-- An essential selected level with empty concentration set is an actual
nonstationary strip. -/
theorem selected_nonstationary_of_concentration_empty
    {input output : HamiltonianChord A L₀ L₁} {u : ℕ → Strip A input output}
    {c : ℕ → ℝ} {χ : ℝ}
    (p : ConfinedSelectedStripProfile (cobordismFixedBoundary_fullAmbientInclusion D) u c χ)
    (hZ : p.concentration = ∅) : p.strip.Nonstationary := by
  rcases p.essential with h | h
  · simp [hZ] at h
  · exact h

/-- The separated compact footprints of a retained chain cannot carry more
energy than the original sequence.  This is the zero-cost case of the
physical footprint budget, without an energy-conservation hypothesis. -/
theorem retainedChain_energy_le_of_uniform_bound
    {input output : HamiltonianChord A L₀ L₁} {u : ℕ → Strip A input output}
    (c : RetainedProfileChain u) {B : ℝ} (hB : ∀ n, (u n).energy ≤ B) :
    c.toMatchedChain.energy ≤ B := by
  have h := c.energy_add_cost_le (z₀ := 0) (κ := 0)
    (fun _ _ C hC ↦ Eventually.of_forall fun n ↦
      hC.trans_le (integral_nonneg (fun z ↦ (u n).complexDensity_nonneg z))) hB
  simpa only [add_zero] using h

/-- The relative energy-index identity compares the full index of the
actual retained chain with its original source. -/
theorem chainIndex_le_source_of_energy_le
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    (c : MatchedChain A L₀ L₁ input output) (hEnergy : c.energy ≤ u.energy) :
    Σm[c] ≤ m[u] := by
  have hReal : (0 : ℝ) ≤ ((m[u] - Σm[c] : ℤ) : ℝ) := by
    have hId := hEI u c
    have hNonneg : 0 ≤ Real.pi * ((m[u] - Σm[c] : ℤ) : ℝ) := by linarith
    exact nonneg_of_mul_nonneg_right hNonneg Real.pi_pos
  have hInt : (0 : ℤ) ≤ m[u] - Σm[c] := by exact_mod_cast hReal
  omega

/-- Every nonstationary retained level contributes at least one full
index.  Thus an index-one source with the physical one-sided mass bound
has exactly one retained level. -/
theorem chain_length_eq_zero_of_index_one
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    (hIndex : m[u] = 1) (c : MatchedChain A L₀ L₁ input output)
    (hEnergy : c.energy ≤ u.energy) (hNonstat : ∀ i, (c.level i).Nonstationary) :
    c.length = 0 := by
  have hOne (i : Fin (c.length + 1)) : (1 : ℤ) ≤ m[c.level i] := by
    have hPos := levelIndex_pos_of_regular_nonstationary D j₀ j₁ hRange₀ hRange₁ selection
      (c.level i) (hReg.2.2 (c.level i)) (hNonstat i)
    omega
  have hSum : ((c.length + 1 : ℕ) : ℤ) ≤ Σm[c] := by
    calc
      ((c.length + 1 : ℕ) : ℤ) = ∑ _i : Fin (c.length + 1), (1 : ℤ) := by simp
      _ ≤ Σm[c] := Finset.sum_le_sum fun i _ ↦ hOne i
  have hle := chainIndex_le_source_of_energy_le D j₀ j₁ hRange₀ hRange₁ selection hEI u c hEnergy
  rw [hIndex] at hle
  omega

/-- **One complete selected profile for every index-one sequence.**
The selected profile is a native strip of the original datum, with the
complete original exterior chords, no concentration, the same full
selected index and physical energy, and uniformly vanishing residual
local windows.  No compactness of the entire noncompact target or
index-one energy identity is supplied as an input.

The local bubble and matched-chain extraction facts are constructed from
the datum.  The remaining Floer inputs are the selected relative
energy-index identity, regularity, the common compact window, and the
factor-derived bubble cost. -/
theorem exists_single_selected_profile_index_one_of_window
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    {K : Set (Xₘ D)} (hCompact : IsCompact K)
    (hWindow : ∀ {input output : HamiltonianChord A L₀ L₁} (v : Strip A input output), range v.map ⊆ K)
    (hCost : FrozenBubbleCost D A L₀ L₁)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hFinite : Finite (HamiltonianChord A L₀ L₁))
    (hTrans : ∀ (g : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    {input output : HamiltonianChord A L₀ L₁} (hEnds : input ≠ output)
    (u : ℕ → Strip A input output) (hIndex : ∀ n, m[u n] = 1) :
    ∃ (χ : ℝ), 0 < χ ∧ ∃ (σ : ℕ → ℕ) (c : ℕ → ℝ), StrictMono σ ∧
      ∃ p : ConfinedSelectedStripProfile (cobordismFixedBoundary_fullAmbientInclusion D)
        (u ∘ σ) c χ,
        p.concentration = ∅ ∧ p.strip.Nonstationary ∧
        p.input = input ∧ p.output = output ∧
        p.strip.energy = (u 0).energy ∧ m[p.strip] = 1 ∧
        ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
          R ≤ |s - c n| → (u (σ n)).longitudinalWindowMass s 2 < ε := by
  classical
  have hB (n : ℕ) : (u n).energy ≤ (u 0).energy :=
    (energy_eq_first_of_constant_index D j₀ j₁ hRange₀ hRange₁ selection hEI u hIndex n).le
  have huK (n : ℕ) : range (u n).map ⊆ K := hWindow (u n)
  have he := cobordismFixedBoundary_fullAmbientInclusion_isometry D
  have he' := (cobordismFixedBoundary_fullAmbientInclusion D).isImmersion
  have hT := pointwise_transverse_of_chord_transverse D j₀ j₁ hRange₀ hRange₁ A hZero hTrans
  have hDisc : IsDiscrete (L₀ ∩ L₁) := (finite_inter_of_finite_chords hZero hFinite).isDiscrete
  have hBubble := cylindricalLocalBubble_of_datum D j₀ j₁ hRange₀ hRange₁ A hZero hL₀ hL₁ hC₀ hC₁ K
  have hChain := cylindricalChainExtraction_of_datum D j₀ j₁ hRange₀ hRange₁ A hZero hL₀ hL₁ hC₀ hC₁
    hFinite hTrans K
  obtain ⟨d, hd, hGap⟩ := exists_confined_analytic_energyGap A (hω D) he he' hL₀ hL₁
    hRange₀.symm hRange₁.symm hC₀ hC₁ hZero hT hCompact
  obtain ⟨χ, hχ, hSel⟩ := exists_confined_selected_profiles A (hω D) he he' hL₀ hL₁
    hRange₀.symm hRange₁.symm hC₀ hC₁ hZero hDisc hCompact hd
    (fun {_ _} w hw hn ↦ hGap _ _ w hw hn)
  obtain ⟨N, σ, c, hσ, -, hOrder, -, hProf, hSmall⟩ := hSel u hB huK
  let p : ∀ i, ConfinedSelectedStripProfile (cobordismFixedBoundary_fullAmbientInclusion D)
    (u ∘ σ) (c i) χ := fun i ↦ (hProf i).some
  have hZ (i : Fin N) : (p i).concentration = ∅ :=
    selected_concentration_eq_empty D (p i) hχ
      (not_concentrates_shifted_index_one D j₀ j₁ hRange₀ hRange₁ selection
        hEI hReg hCompact hWindow hCost hBubble hChain u hIndex σ (c i))
  have hNonstat (i : Fin N) : (p i).strip.Nonstationary :=
    selected_nonstationary_of_concentration_empty D (p i) (hZ i)
  cases N with
  | zero =>
    have hMass : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
        (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
          ((u ∘ σ) n).complexDensity z) < ε := by
      intro ε hε
      obtain ⟨R, -, hR⟩ := hSmall ε hε
      filter_upwards [hR] with n hn s
      exact hn s fun i ↦ i.elim0
    obtain ⟨n, hn⟩ := (eventually_stationary_of_all_windows_small_confined A he he' (hω D)
      hL₀ hL₁ hRange₀.symm hRange₁.symm hC₀ hC₁ hZero hT hCompact (u ∘ σ)
      (fun n ↦ hB (σ n)) (fun n ↦ huK (σ n)) hMass).exists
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
      retainedChain_energy_le_of_uniform_bound D chain (fun n ↦ hB (σ n))
    have hN : N = 0 := chain_length_eq_zero_of_index_one D j₀ j₁ hRange₀ hRange₁ selection
      hEI hReg (u 0) (hIndex 0) chain.toMatchedChain hEnergy hNonstat
    subst N
    have hChainIndex : Σm[chain.toMatchedChain] = m[(p 0).strip] := by
      change (∑ i : Fin (0 + 1), m[(p i).strip]) = m[(p 0).strip]
      simp
    have hChainEnergy : chain.toMatchedChain.energy = (p 0).strip.energy := by
      change (∑ i : Fin (0 + 1), (p i).strip.energy) = (p 0).strip.energy
      simp
    have hLimitIndex : m[(p 0).strip] = 1 := by
      have hlo := levelIndex_pos_of_regular_nonstationary D j₀ j₁ hRange₀ hRange₁ selection
        (p 0).strip (hReg.2.2 (p 0).strip) (hNonstat 0)
      have hhi := chainIndex_le_source_of_energy_le D j₀ j₁ hRange₀ hRange₁ selection
        hEI (u 0) chain.toMatchedChain hEnergy
      rw [hIndex 0, hChainIndex] at hhi
      omega
    have hLimitEnergy : (p 0).strip.energy = (u 0).energy := by
      have hId := hEI (u 0) chain.toMatchedChain
      rw [hChainEnergy, hIndex 0, hChainIndex, hLimitIndex, sub_self, Int.cast_zero, mul_zero] at hId
      exact (sub_eq_zero.mp hId).symm
    refine ⟨χ, hχ, σ, c 0, hσ, p 0, hZ 0, hNonstat 0, ?_, hOut.symm,
      hLimitEnergy, hLimitIndex, ?_⟩
    · simpa using hIn
    · intro ε hε
      obtain ⟨R, hR, hSmallR⟩ := hSmall ε hε
      refine ⟨R, hR, ?_⟩
      filter_upwards [hSmallR] with n hn s hs
      apply hn s
      intro i
      have hi : i = (0 : Fin (0 + 1)) := by
        apply Fin.ext
        have hiBound := i.isLt
        omega
      simpa only [hi] using hs

end JainFirst.Pairwise.NativeCylindricalRigid
