module

public import JainFirst.NativeInterface.V2.Boundary
public import Mathlib.Tactic.Linarith
import all JainFirst.NativeInterface.V2.Boundary

/-! Energy is read from the physical convergence of the *given* limit.
The low-index scalar budget leaves one minimal nonconstant bubble,
not necessarily the originally named bubble vertex. -/

@[expose] public noncomputable section

open Filter Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

/-- A finite sum of nonnegative physical masses under one fundamental
cost leaves exactly one positive mass when a positive piece exists and
every positive piece reaches that cost. The sum is saturated. -/
theorem first_cost_saturates_native_mass
    {V : Type} [Fintype V] (E : V → ℝ) (s : Finset V)
    {cost : ℝ} (hE : ∀ v ∈ s, 0 ≤ E v)
    (hGap : ∀ v ∈ s, 0 < E v → cost ≤ E v) (hBound : (∑ v ∈ s,E v) ≤ cost)
    (hPositive : ∃ v ∈ s, 0 < E v) :
    ∃ disc ∈ s, E disc = cost ∧ (∑ v ∈ s,E v) = cost ∧
      ∀ v ∈ s, v ≠ disc → E v = 0 := by
  classical
  obtain ⟨d,hd,hp⟩ := hPositive
  have hSingle : E d ≤ ∑ v ∈ s,E v := Finset.single_le_sum hE hd
  have hdEq : E d = cost := le_antisymm (hSingle.trans hBound) (hGap d hd hp)
  refine ⟨d,hd,hdEq,le_antisymm hBound (hdEq ▸ hSingle),?_⟩
  intro v hv hne
  have hPair : ({v,d} : Finset V) ⊆ s := by
    intro q hq
    rcases Finset.mem_insert.1 hq with rfl | h
    · exact hv
    · simpa only [Finset.mem_singleton.1 h] using hd
  have hSum := Finset.sum_le_sum_of_subset_of_nonneg (f := E) hPair
    (fun k hk _ ↦ hE k hk)
  rw [Finset.sum_pair hne,hdEq] at hSum
  linarith [hE v hv]

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

/-- Actual physical mass conservation and eventual original integral
class conservation, with the energy constant obtained at the source's
retained fixed index rather than imposed on a replacement sequence. -/
theorem native_limit_energy_and_eventual_integral_class
    {n : ℕ} {X : Fin (n+1) → O}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    {u : ℕ → D.Configurations X x z} {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J X x z u B)
    (hFixed : ∀ k,(u k).val.2.solution.energy = (u 0).val.2.solution.energy) :
    (∑ v,(B.val.component v).energy D J) = (u 0).val.2.solution.energy ∧
      ∀ᶠ k : ℕ in atTop, D.configurationClass X x z (u k) = B.class D J := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hEnergy,hClass⟩ := h
  have hFixedLimit : Tendsto (fun k ↦ (u k).val.2.solution.energy) atTop
      (𝓝 (u 0).val.2.solution.energy) := tendsto_const_nhds.congr fun k ↦ (hFixed k).symm
  exact ⟨tendsto_nhds_unique hEnergy hFixedLimit,hClass⟩

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.first_cost_saturates_native_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.first_cost_saturates_native_mass

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.native_limit_energy_and_eventual_integral_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.native_limit_energy_and_eventual_integral_class
