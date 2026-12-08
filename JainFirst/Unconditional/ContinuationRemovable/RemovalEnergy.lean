module

public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingGraphCore
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.DensityReadback
public import JainFirst.Unconditional.Extraction.SmallEnergy.StripSmallEnergy
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-! Filling finitely many removable points preserves the exact native
energy of the limiting map. It says nothing about concentration of the
approximating sequence, whose bubble accounting is separate. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer ContinuationCentralEquationPassage Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

/-- The local density used for removal is literally the same perturbed
energy density used in the original central-limit bounds. -/
theorem localContinuationDensity_eq_native_limit
    (D : ContinuationData form) (v : R2 → M) :
    localContinuationDensity D v = continuationLimitDensity D v := by
  funext z
  exact (continuationLimitDensity_eq_native D v z).symm

omit [MetricSpace M] in
/-- At every remaining point, including on an edge, the filling and the
original map have the same closed-source germ. -/
theorem filled_germ_off_finite
    {Z : Set R2} (hZ : Z.Finite) {v w : R2 → M}
    (hfill : EqOn w v (closedStrip \ Z)) {z : R2} (hz : z ∉ Z) :
    w =ᶠ[𝓝[closedStrip] z] v := by
  apply eventuallyEq_of_mem
    (inter_mem_nhdsWithin closedStrip (hZ.isClosed.isOpen_compl.mem_nhds hz))
  exact hfill

omit [IsManifold I ∞ M] in
/-- All canonical chart jets, computed on the real closed strip, agree
off the finite set; using the punctured source for the original jet gives
the same value there. No equality of outward extensions is needed. -/
theorem filled_chart_jets_off_finite
    {Z : Set R2} (hZ : Z.Finite) {v w : R2 → M}
    (hfill : EqOn w v (closedStrip \ Z)) {z : R2} (hz : z ∈ closedStrip \ Z)
    (a : M) (k : ℕ) :
    iteratedFDerivWithin ℝ k (extChartAt I a ∘ w) closedStrip z =
      iteratedFDerivWithin ℝ k (extChartAt I a ∘ v) (closedStrip \ Z) z := by
  have he := (filled_germ_off_finite hZ hfill hz.2).fun_comp (extChartAt I a)
  have he₀ := congrArg (extChartAt I a) (hfill hz)
  have hSets : closedStrip =ᶠ[𝓝 z] closedStrip \ Z := by
    filter_upwards [hZ.isClosed.isOpen_compl.mem_nhds hz.2] with q hq
    change q ∈ closedStrip ↔ q ∈ closedStrip ∧ q ∉ Z
    simp [show q ∉ Z from hq]
  exact (he.iteratedFDerivWithin_eq he₀ k).trans (iteratedFDerivWithin_congr_set hSets k)

omit [MetricSpace M] in
/-- On every unpunctured interior point the ordinary derivatives used by
both the native equation and density agree with the filled map's derivatives. -/
theorem filled_interior_germ_off_finite
    {Z : Set R2} (hZ : Z.Finite) {v w : R2 → M}
    (hfill : EqOn w v (closedStrip \ Z)) {z : R2} (hz : z ∈ openStrip \ Z) :
    w =ᶠ[𝓝 z] v := by
  have hOpen : IsOpen (openStrip \ Z) := (isOpen_Ioo.preimage continuous_snd).sdiff hZ.isClosed
  exact eventuallyEq_of_mem (hOpen.mem_nhds hz) (fun _ hq ↦ hfill ⟨Ioo_subset_Icc_self hq.1,hq.2⟩)

/-- The original Hamiltonian, source variables, and area normalization
are unchanged. In particular this is a pointwise equality of the
physical density off the punctures and away from the boundary null set. -/
theorem filled_native_density_off_finite
    {Z : Set R2} (hZ : Z.Finite) {v w : R2 → M}
    (hfill : EqOn w v (closedStrip \ Z)) :
    EqOn (continuationLimitDensity D w) (continuationLimitDensity D v) (openStrip \ Z) := by
  intro z hz
  have hG := filled_interior_germ_off_finite hZ hfill hz
  have he : mfderiv IR I w z = mfderiv IR I v z := hG.mfderiv_eq
  rw [continuationLimitDensity_eq_native,continuationLimitDensity_eq_native,he,hG.eq_of_nhds]

private theorem avoiding_finite_ae {Z : Set R2} (hZ : Z.Finite) :
    ∀ᵐ z : R2 ∂volume, z ∉ Z := by
  let _ : NullSingletonClass (volume : Measure R2) := ⟨fun z ↦
    measure_mono_null (singleton_subset_iff.2 (by simp)) (volume_setOf_snd_eq z.2)⟩
  apply ae_iff.2
  rw [show {z : R2 | ¬ z ∉ Z} = Z from Set.ext fun z ↦ by simp]
  exact hZ.measure_zero (volume : Measure R2)

/-- Filling leaves the original density unchanged almost everywhere on
the complete closed source. Ordinary derivatives outside the closed strip
have no role. -/
theorem filled_native_density_ae_eq
    {Z : Set R2} (hZ : Z.Finite) {v w : R2 → M}
    (hfill : EqOn w v (closedStrip \ Z)) :
    continuationLimitDensity D w =ᵐ[volume.restrict closedStrip] continuationLimitDensity D v := by
  have hW : MeasurableSet (closedStrip : Set R2) :=
    (isClosed_Icc.preimage continuous_snd).measurableSet
  apply (ae_restrict_iff' hW).2
  filter_upwards [avoiding_finite_ae hZ,closedStrip_ae_le_openStrip (S := closedStrip) Subset.rfl]
    with q hq hqo hqs
  exact filled_native_density_off_finite hZ hfill ⟨hqo hqs,hq⟩

/-- Removal preserves integrability and the exact native energy on every
window of the original closed source, with the old window punctured and
the new one unpunctured. There is no assertion about energy lost from an
approximating sequence. -/
theorem filled_native_energy_on_window
    {Z : Set R2} (hZ : Z.Finite) {v w : R2 → M}
    (hfill : EqOn w v (closedStrip \ Z)) {W : Set R2} (hW : W ⊆ closedStrip) :
    (IntegrableOn (continuationLimitDensity D w) W ↔
      IntegrableOn (continuationLimitDensity D v) (W \ Z)) ∧
    (∫ q in W, continuationLimitDensity D w q) =
      ∫ q in W \ Z, continuationLimitDensity D v q := by
  have he : continuationLimitDensity D w =ᵐ[volume.restrict W] continuationLimitDensity D v :=
    ae_restrict_of_ae_restrict_of_subset hW (filled_native_density_ae_eq hZ hfill)
  have hs : W =ᵐ[(volume : Measure R2)] W \ Z := by
    filter_upwards [avoiding_finite_ae hZ] with q hq
    simp [hq]
  have hμ := Measure.restrict_congr_set hs
  constructor
  · rw [IntegrableOn,IntegrableOn,← hμ]
    exact integrable_congr he
  · rw [← setIntegral_congr_set hs]
    exact integral_congr_ae he

/-- Exact whole-strip finite physical energy is preserved by finite
removable filling; this is the form used by the central-limit theorem. -/
theorem filled_native_finite_energy
    {Z : Set R2} (hZ : Z.Finite) {v w : R2 → M}
    (hfill : EqOn w v (closedStrip \ Z))
    (hE : IntegrableOn (continuationLimitDensity D v) (closedStrip \ Z)) :
    IntegrableOn (continuationLimitDensity D w) closedStrip ∧
      (∫ q in closedStrip, continuationLimitDensity D w q) =
        ∫ q in closedStrip \ Z, continuationLimitDensity D v q := by
  have h := filled_native_energy_on_window (D := D) hZ hfill
    (W := closedStrip) Subset.rfl
  exact ⟨h.1.mpr hE,h.2⟩

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.localContinuationDensity_eq_native_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.localContinuationDensity_eq_native_limit

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.filled_germ_off_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.filled_germ_off_finite

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.filled_chart_jets_off_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.filled_chart_jets_off_finite

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.filled_interior_germ_off_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.filled_interior_germ_off_finite

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.filled_native_density_off_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.filled_native_density_off_finite

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.filled_native_density_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.filled_native_density_ae_eq

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.filled_native_energy_on_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.filled_native_energy_on_window

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.filled_native_finite_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.filled_native_finite_energy
