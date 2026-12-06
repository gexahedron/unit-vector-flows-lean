module

public import JainFirst.Pairwise.NativeCylindricalRigidProfiles
public import JainFirst.Pairwise.NativeCylindricalRigidConvergence
public import JainFirst.Pairwise.NativeCylindricalRigidIsolation
import all JainFirst.Floer.StripCore

/-!
# Finiteness of the complete original cylindrical rigid quotient

For distinct complete original chords, every sequence of full-index-one
strips has a single, unbubbled profile with the original endpoints. The
physical body and both exterior necks give convergence in the original
translation quotient. Regularity of that same selected section at the
original positive weight isolates the index-one limit. Hence the quotient
subsequence is eventually constant and the entire index-one carrier is
finite.

There is no energy cutoff, finite subcarrier, prescribed finite cover,
moduli/quotient compactness premise, isolation premise, or alternate section family. The
remaining hypotheses are the upstream energy--index identity, regularity,
compact confinement and the geometric data for the same selected cylinder.
The literal product specialization derives the bubble cost from the factor
even-period statements in `NativeCylindricalRigidFinitenessLiteral`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalRigid

open Floer Floer.V4 NativeInterface.V2 Unconditional.CrossBlock
open Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (GraphTrace.nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod GraphTrace.cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

local instance cylindricalRigidFinitenessExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

/-- All original translation classes admitting an actual full-index-one
representative for this one selected datum and its full chord endpoints. -/
def indexOneQuotient (input output : HamiltonianChord A L₀ L₁) :
    Set (Floer.StripModuli input output) :=
  {q | ∃ (u : Strip A input output) (hu : u.Nonstationary),
    m[u] = 1 ∧ stripPoint A input output ⟨u, hu⟩ = q}

variable
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    {K : Set (Xₘ D)} (hCompact : IsCompact K)
    (hWindow : ∀ {input output : HamiltonianChord A L₀ L₁} (v : Strip A input output), range v.map ⊆ K)
    (hCost : FrozenBubbleCost D A L₀ L₁)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0) (hηr : η ≤ r)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hFinite : Finite (HamiltonianChord A L₀ L₁))
    (hTrans : ∀ (g : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)

include hEI hReg hCompact hWindow hCost hZero hηr hL₀ hL₁ hC₀ hC₁ hFinite hTrans

/-- Every actual index-one sequence has an index-one limit with the same
full endpoints and energy, at its own selected translation centres. Its
original quotient subsequence is eventually equal to that original limit. -/
theorem indexOne_subsequence_eventually_eq_of_window
    {input output : HamiltonianChord A L₀ L₁} (hEnds : input ≠ output)
    (u : ℕ → Strip A input output) (hIndex : ∀ n, m[u n] = 1) :
    ∃ (σ : ℕ → ℕ) (c : ℕ → ℝ) (v : Strip A input output) (hv : v.Nonstationary),
      StrictMono σ ∧ v.energy = (u 0).energy ∧ m[v] = 1 ∧
      Tendsto (fun n ↦ (u (σ n)).longitudinalShift (c n)) atTop (𝓝 v) ∧
      Tendsto (fun n ↦ stripPoint A input output
        ⟨u (σ n), nonstationary_of_distinct_chords (u (σ n)) hEnds⟩)
        atTop (𝓝 (stripPoint A input output ⟨v, hv⟩)) ∧
      ∀ᶠ n in atTop, stripPoint A input output
        ⟨u (σ n), nonstationary_of_distinct_chords (u (σ n)) hEnds⟩ =
        stripPoint A input output ⟨v, hv⟩ := by
  obtain ⟨χ, _, σ, c, hσ, p, hZ, _, hIn, hOut, hEnergy, _, hSmall⟩ :=
    exists_single_selected_profile_index_one_of_window D j₀ j₁ hRange₀ hRange₁ selection
      hEI hReg hCompact hWindow hCost hZero hL₀ hL₁ hC₀ hC₁ hFinite hTrans hEnds u hIndex
  have hBound (n : ℕ) : (u (σ n)).energy ≤ (u 0).energy :=
    (energy_eq_first_of_constant_index D j₀ j₁ hRange₀ hRange₁ selection hEI u hIndex (σ n)).le
  have hDisc : IsDiscrete (L₀ ∩ L₁) := (finite_inter_of_finite_chords hZero hFinite).isDiscrete
  obtain ⟨v, hv, hMap, hStrip, hQuot⟩ := singleProfile_tendsto_quotient
    (cobordismFixedBoundary_fullAmbientInclusion_isometry D)
    (cobordismFixedBoundary_fullAmbientInclusion D).isImmersion
    (hω D) hL₀ hL₁ hRange₀.symm hRange₁.symm hC₀ hC₁ hZero hDisc hCompact p
    hBound (fun n ↦ hWindow (u (σ n))) hZ hOut.symm hIn hSmall
    (fun n ↦ nonstationary_of_distinct_chords (u (σ n)) hEnds)
  have hvEnergy : v.energy = (u 0).energy := by
    calc
      v.energy = p.strip.energy := by simp only [Strip.energy, hMap]
      _ = (u 0).energy := hEnergy
  have hvIndex : m[v] = 1 :=
    (levelIndex_eq_of_energy_eq D j₀ j₁ hRange₀ hRange₁ selection hEI v (u 0) hvEnergy).trans
      (hIndex 0)
  have hOpen := allStripsRegular_indexOne_isolated D j₀ j₁ hRange₀ hRange₁ selection
    hZero hηr hReg v hv hvIndex
  refine ⟨σ, c, v, hv, hσ, hvEnergy, hvIndex, hStrip, hQuot, ?_⟩
  exact hQuot.eventually (hOpen.mem_nhds (by simp))

/-- The complete original full-index-one translation quotient is finite
for each ordered pair of distinct original chords. -/
theorem indexOneQuotient_finite_of_window
    {input output : HamiltonianChord A L₀ L₁} (hEnds : input ≠ output) :
    (indexOneQuotient D j₀ j₁ hRange₀ hRange₁ selection input output).Finite := by
  classical
  by_contra hFiniteCarrier
  let : Infinite (indexOneQuotient D j₀ j₁ hRange₀ hRange₁ selection input output) :=
    not_finite_iff_infinite.mp hFiniteCarrier
  let f : ℕ ↪ indexOneQuotient D j₀ j₁ hRange₀ hRange₁ selection input output :=
    Infinite.natEmbedding _
  have hRep (n : ℕ) : ∃ (u : Strip A input output) (hu : u.Nonstationary),
      m[u] = 1 ∧ stripPoint A input output ⟨u, hu⟩ = (f n).val := (f n).property
  choose u hu hOne hPoint using hRep
  obtain ⟨σ, _, v, hv, hσ, _, _, _, _, hEventually⟩ :=
    indexOne_subsequence_eventually_eq_of_window D j₀ j₁ hRange₀ hRange₁ selection
      hEI hReg hCompact hWindow hCost hZero hηr hL₀ hL₁ hC₀ hC₁ hFinite hTrans hEnds u hOne
  have hEventually' : ∀ᶠ n in atTop,
      (f (σ n)).val = stripPoint A input output ⟨v, hv⟩ := by
    filter_upwards [hEventually] with n hn
    exact (hPoint (σ n)).symm.trans hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 hEventually'
  have he : f (σ N) = f (σ (N + 1)) :=
    Subtype.ext ((hN N le_rfl).trans (hN (N + 1) (Nat.le_succ N)).symm)
  exact (Nat.ne_of_lt (hσ (Nat.lt_succ_self N))) (f.injective he)

end JainFirst.Pairwise.NativeCylindricalRigid
