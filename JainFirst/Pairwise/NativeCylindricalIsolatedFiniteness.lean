module

public import JainFirst.Pairwise.NativeCylindricalIsolatedIndex
public import JainFirst.Pairwise.NativeCylindricalRigidFiniteness
import all JainFirst.Floer.StripOrbitEnergy

/-!
# Finiteness of the entire original isolated cylindrical carrier

The local-zero recovery and physical phase identify the original isolated
carrier with the complete full-index-one quotient.  Consequently the
existing geometric compactness theorem gives finiteness of the carrier
used by the native weighted counts, across every realized class, with no
energy cutoff or separately supplied isolated-fibre finiteness assumption.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCylindricalIsolated

open Floer Floer.V4 Floer.SplitProduct GraphTrace NativeInterface.V2
  Unconditional.CrossBlock Unconditional.CrossBlock.Confined NativeCylindricalRigid

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (GraphTrace.nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod
  GraphTrace.cylindricalTraceAmbientForm_isSymplectic (sphereProductForm_isSymplectic D))

local instance isolatedFinitenessExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D))
  (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)

/-- The complete original isolated carrier and the complete selected
index-one carrier have identical underlying native quotient points. -/
theorem isolated_set_eq_indexOneQuotient_of_localRecovery
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0) (hηr : η ≤ r)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    (hRecovery : SelectedLocalRecovery D j₀ j₁ hRange₀ hRange₁ selection δ)
    (input output : HamiltonianChord A L₀ L₁) :
    {q : Floer.StripModuli input output | IsOpen ({q} : Set (Floer.StripModuli input output))} =
      indexOneQuotient D j₀ j₁ hRange₀ hRange₁ selection input output := by
  ext q
  constructor
  · intro hq
    obtain ⟨u, hu⟩ := Quotient.exists_rep q
    have hIso : IsOpen ({stripPoint A input output u} : Set (Floer.StripModuli input output)) := by
      change IsOpen ({(Quotient.mk _ u : Floer.StripModuli input output)} : Set _)
      rw [hu]
      exact hq
    exact ⟨u.val, u.property,
      selected_index_one_of_isolated_of_localRecovery D j₀ j₁ hRange₀ hRange₁ selection
        hReg.1 hRecovery u.val u.property (hReg.2.2 u.val) hIso, hu⟩
  · rintro ⟨u, hn, hOne, rfl⟩
    exact allStripsRegular_indexOne_isolated D j₀ j₁ hRange₀ hRange₁ selection
      hZero hηr hReg u hn hOne


/-- Transfer finiteness without changing a single original quotient point.
The finite index-one carrier is the whole carrier of the upstream theorem. -/
theorem isolatedStrip_finite_of_indexOneQuotient_finite
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0) (hηr : η ≤ r)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    (hRecovery : SelectedLocalRecovery D j₀ j₁ hRange₀ hRange₁ selection δ)
    {input output : HamiltonianChord A L₀ L₁}
    (hFinite : (indexOneQuotient D j₀ j₁ hRange₀ hRange₁ selection input output).Finite) :
    Finite (IsolatedStrip input output) := by
  have hEq := isolated_set_eq_indexOneQuotient_of_localRecovery
    D j₀ j₁ hRange₀ hRange₁ selection hZero hηr hReg hRecovery input output
  have hIsolatedFinite :
      {q : Floer.StripModuli input output | IsOpen ({q} : Set (Floer.StripModuli input output))}.Finite := by
    rw [hEq]
    exact hFinite
  exact hIsolatedFinite.to_subtype

/-- The whole native isolated fibre is finite under the same geometric
inputs already used for full-index-one compactness.  Recovery adds no
energy, class, finite-cover or compact-quotient hypothesis. -/
theorem isolatedStrip_finite_of_window_of_localRecovery
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    (hRecovery : SelectedLocalRecovery D j₀ j₁ hRange₀ hRange₁ selection δ)
    {K : Set (Xₘ D)} (hCompact : IsCompact K)
    (hWindow : ∀ {input output : HamiltonianChord A L₀ L₁}
      (v : Strip A input output), range v.map ⊆ K)
    (hCost : FrozenBubbleCost D A L₀ L₁)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0) (hηr : η ≤ r)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hFinite : Finite (HamiltonianChord A L₀ L₁))
    (hTrans : ∀ (g : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    {input output : HamiltonianChord A L₀ L₁} (hEnds : input ≠ output) :
    Finite (IsolatedStrip input output) := by
  apply isolatedStrip_finite_of_indexOneQuotient_finite D j₀ j₁ hRange₀ hRange₁ selection
    hZero hηr hReg hRecovery
  exact indexOneQuotient_finite_of_window D j₀ j₁ hRange₀ hRange₁ selection
    hEI hReg hCompact hWindow hCost hZero hηr hL₀ hL₁ hC₀ hC₁ hFinite hTrans hEnds

end JainFirst.Pairwise.NativeCylindricalIsolated
