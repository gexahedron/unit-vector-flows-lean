module

public import JainFirst.Unconditional.ContinuationRemovable.CylindricalLimitInputCore
public import JainFirst.Unconditional.ContinuationRemovable.NativeRemovalAssembly
public import JainFirst.Unconditional.ContinuationRemovable.RemovalBoundaryJet

/-! Common exact native puncture-removal outcome. Every germ is supplied
at one of the original finite concentration points, with the original
datum, physical tracks and compact carrier. Its energy assertion is about
the limiting map and not the possible bubble energy of its approximants. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

/-- A certified germ at one retained point. Both implications use the
literal physical traces. For interior points the corrected native equation
is required at the filled point in the same original datum. -/
def NativePunctureRemovalGerm (D : ContinuationData form)
    (lo hi : ℝ → Set M) (K : Set M) (v : R2 → M) (p : R2) : Prop :=
  ∃ (U : Set R2) (w : R2 → M), IsOpen U ∧ p ∈ U ∧
    ContMDiffOn IR I ∞ w (closedStrip ∩ U) ∧
    EqOn w v ((closedStrip ∩ U) \ {p}) ∧
    (p ∈ openStrip → LocalContinuationEquation D w p) ∧
    (p.2 = 0 → w p ∈ lo p.1) ∧
    (p.2 = 1 → w p ∈ hi p.1) ∧ w p ∈ K

/-- Removal keeps the very same map and all chart jets off the original
finite set, the exact native equation up to both physical edge lines, the
true two tracks and compact carrier, and the original physical energy. -/
structure NativePunctureRemovalOutcome (D : ContinuationData form)
    (lo hi : ℝ → Set M) (K : Set M) (Z : Finset R2) (v w : R2 → M) : Prop where
  punctures_in_strip : (Z : Set R2) ⊆ closedStrip
  target_compact : IsCompact K
  eq_off : EqOn w v (closedStrip \ (Z : Set R2))
  smooth : ContMDiffOn IR I ∞ w closedStrip
  equation : ∀ q ∈ openStrip, LocalContinuationEquation D w q
  equation_closed : ∀ q ∈ closedStrip, LocalContinuationEquationWithin D w closedStrip q
  lower_trace : ∀ s, w (s,0) ∈ lo s
  upper_trace : ∀ s, w (s,1) ∈ hi s
  confined : MapsTo w closedStrip K
  jets_off : ∀ (a : M) (k : ℕ), EqOn
    (iteratedFDerivWithin ℝ k (extChartAt I a ∘ w) closedStrip)
    (iteratedFDerivWithin ℝ k (extChartAt I a ∘ v) closedStrip)
    (closedStrip \ (Z : Set R2))
  jets_punctured_off : ∀ (a : M) (k : ℕ), EqOn
    (iteratedFDerivWithin ℝ k (extChartAt I a ∘ w) closedStrip)
    (iteratedFDerivWithin ℝ k (extChartAt I a ∘ v) (closedStrip \ (Z : Set R2)))
    (closedStrip \ (Z : Set R2))
  finite_energy : IntegrableOn (localContinuationDensity D w) closedStrip
  density_ae_eq : localContinuationDensity D w =ᵐ[volume.restrict closedStrip]
    localContinuationDensity D v
  energy_eq : (∫ q in closedStrip, localContinuationDensity D w q) =
    ∫ q in closedStrip, localContinuationDensity D v q
  energy_eq_punctured : (∫ q in closedStrip, localContinuationDensity D w q) =
    ∫ q in closedStrip \ (Z : Set R2), localContinuationDensity D v q

variable [FiniteDimensional ℝ E]

/-- Assemble the certified germs for the actual native packet. Nothing
changes the original Hamiltonian, the closed transverse width, the
concentration set, the traces or the compact carrier. -/
theorem exists_native_puncture_removal_outcome
    (hω : form.IsNondegenerate) {D : ContinuationData form}
    {lo hi : ℝ → Set M} {K : Set M} {Z : Finset R2} {v : R2 → M}
    (hInput : NativePunctureRemovalInput D lo hi K Z v)
    (hGerms : ∀ p : (Z : Set R2), NativePunctureRemovalGerm D lo hi K v p.1) :
    ∃ w : R2 → M, NativePunctureRemovalOutcome D lo hi K Z v w := by
  obtain ⟨w,hoff,hw,hEq,hLo,hHi,hK⟩ :=
    exists_remove_finite_native_punctures Z.finite_toSet hInput.smooth_off hInput.equation_off
      hInput.lower_trace_off hInput.upper_trace_off hInput.confined_off hGerms
  have hE : IntegrableOn (continuationLimitDensity D v) (closedStrip \ (Z : Set R2)) := by
    rw [← localContinuationDensity_eq_native_limit]
    exact hInput.finite_energy.mono_set sdiff_subset
  obtain ⟨hwInt,hEnergy⟩ := filled_native_finite_energy Z.finite_toSet hoff hE
  have hwInt' : IntegrableOn (localContinuationDensity D w) closedStrip := by
    rwa [localContinuationDensity_eq_native_limit]
  have hAE : localContinuationDensity D w =ᵐ[volume.restrict closedStrip]
      localContinuationDensity D v := by
    simp only [localContinuationDensity_eq_native_limit]
    exact filled_native_density_ae_eq Z.finite_toSet hoff
  have hE' : (∫ q in closedStrip, localContinuationDensity D w q) =
      ∫ q in closedStrip \ (Z : Set R2), localContinuationDensity D v q := by
    simpa only [localContinuationDensity_eq_native_limit] using hEnergy
  refine ⟨w,⟨hInput.punctures_in_strip,hInput.target_compact,hoff,hw,hEq,
    filled_closed_continuation_equation hω D hw hEq,hLo,hHi,hK,?_,?_,
    hwInt',hAE,hE'.trans (localContinuation_punctured_energy_eq D v Z),hE'⟩⟩
  · intro a k q hq
    have hg := (filled_germ_off_finite Z.finite_toSet hoff hq.2).fun_comp (extChartAt I a)
    exact hg.iteratedFDerivWithin_eq (congrArg (extChartAt I a) (hoff hq)) k
  · intro a k q hq
    exact filled_chart_jets_off_finite Z.finite_toSet hoff hq a k

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.exists_native_puncture_removal_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.exists_native_puncture_removal_outcome
