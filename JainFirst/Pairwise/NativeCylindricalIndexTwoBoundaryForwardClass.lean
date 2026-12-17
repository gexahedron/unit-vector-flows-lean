module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryBudget
public import JainFirst.Unconditional.CrossBlock.Energy.PairArea
public import JainFirst.Unconditional.Gluing.StripBrokenConvergence

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Class, energy and full index of the actual smooth cylindrical
correction: the same retained one-parameter family supplies the strips
and exact original matched profiles. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2
open JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.Gluing JainFirst.Pairwise.GraphTrace

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000


variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => (CobordismFixedBoundaryAmbient (D → UnitSphere))
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

local instance indexTwoBoundaryForwardClassExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

local notation "m[" u "]" => (levelIndex D j₀ j₁ hRange₀ hRange₁ selection u)
local notation "Σm[" c "]" => (chainIndex D j₀ j₁ hRange₀ hRange₁ selection c)

/-- The actual two levels of the forward gluing fit the native
same-member chain type, with their full matching chord and signs. -/
@[expose] def forwardMatchedPair {input middle output : HamiltonianChord A L₀ L₁}
    (u : Strip A middle output) (v : Strip A input middle) : MatchedChain A L₀ L₁ input output where
  length := 1
  inputs := ![middle,input]
  outputs := ![output,middle]
  level := Fin.cases (by exact u) (Fin.cases (by exact v) (fun i ↦ i.elim0))
  matched := fun i ↦ by fin_cases i; rfl
  output_eq := rfl
  input_eq := rfl

/-- Under the exact geometric class sum, the actual cylindrical area
readback gives energy equality, and the same original selected relative
energy-index identity makes the native full index precisely two. -/
theorem forwardCylindrical_energy_and_index_of_actual_class
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (hZero : ∀ t y, A.hamiltonian (t,y) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hTrans : ∀ (c : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = c.val chordStart → j₁ p₁ = c.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    {input middle output : HamiltonianChord A L₀ L₁}
    (u : Strip A middle output) (v : Strip A input middle) (g : Strip A input output)
    (hu : m[u] = 1) (hv : m[v] = 1)
    (hClass : g.polygonClass = u.polygonClass + v.polygonClass) :
    g.energy = u.energy + v.energy ∧ m[g] = 2 := by
  have he (w : Strip A input output) := strip_energy_eq_pairArea D j₀ j₁ hRange₀ hRange₁
    hZero hL₀ hL₁ hTrans w
  have hEu := strip_energy_eq_pairArea D j₀ j₁ hRange₀ hRange₁ hZero hL₀ hL₁ hTrans u
  have hEv := strip_energy_eq_pairArea D j₀ j₁ hRange₀ hRange₁ hZero hL₀ hL₁ hTrans v
  have hEnergy : g.energy = u.energy + v.energy := by rw [he g,hEu,hEv,hClass,map_add]
  let c := forwardMatchedPair (D := D) u v
  have hc : c.energy = u.energy + v.energy := by
    change (∑ i : Fin 2, (c.level i).energy) = _
    rw [Fin.sum_univ_two]
    rfl
  have hi : Σm[c] = 2 := by
    change (∑ i : Fin 2, m[c.level i]) = _
    rw [Fin.sum_univ_two]
    change m[u] + m[v] = 2
    rw [hu,hv]
    norm_num
  have h := hEI g c
  rw [hEnergy,hc,hi,sub_self] at h
  have hI : ((m[g] - 2 : ℤ) : ℝ) = 0 := (mul_eq_zero.mp h.symm).resolve_left Real.pi_pos.ne'
  have hInt : m[g] - 2 = 0 := by exact_mod_cast hI
  exact ⟨hEnergy,sub_eq_zero.mp hInt⟩

/-- For the literal unbroken forward sequence, class attachment and the
two original centred translations give the repository's actual broken
convergence predicate, with exact eventual energy and full index. -/
theorem forwardCylindrical_brokenConverges_of_class
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (hZero : ∀ t y, A.hamiltonian (t,y) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hTrans : ∀ (c : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = c.val chordStart → j₁ p₁ = c.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    {input middle output : HamiltonianChord A L₀ L₁}
    (u : Strip A middle output) (v : Strip A input middle) (g : ℕ → Strip A input output)
    (hu : m[u] = 1) (hv : m[v] = 1)
    (ℓ : ℕ → ℝ) (hℓ : Tendsto ℓ atTop atTop)
    (hBody : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ JainFirst.Floer.closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (g n).map (z + (-ℓ n,0))) (stripMap u.map) atTop K ∧
      TendstoUniformlyOn (fun n z ↦ stripMap (g n).map (z + (ℓ n,0))) (stripMap v.map) atTop K)
    (hClass : ∀ᶠ n in atTop, (g n).polygonClass = u.polygonClass + v.polygonClass) :
    StripBrokenConverges A g u v ∧ (∀ᶠ n in atTop, m[g n] = 2) := by
  have hEach := hClass.mono fun n hn ↦ forwardCylindrical_energy_and_index_of_actual_class
    D j₀ j₁ hRange₀ hRange₁ selection hEI hZero hL₀ hL₁ hTrans u v (g n) hu hv hn
  have hEq : (fun n ↦ (g n).energy) =ᶠ[atTop] fun _ ↦ u.energy + v.energy :=
    hEach.mono fun _ h ↦ h.1
  refine ⟨⟨fun _ ↦ 0,ℓ,hℓ,?_,tendsto_const_nhds.congr' hEq.symm⟩,hEach.mono fun _ h ↦ h.2⟩
  intro K hK hS
  simpa only [zero_sub,zero_add] using hBody K hK hS

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.forwardCylindrical_energy_and_index_of_actual_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.forwardCylindrical_energy_and_index_of_actual_class

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.forwardCylindrical_brokenConverges_of_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.forwardCylindrical_brokenConverges_of_class
