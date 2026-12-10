module

public import JainFirst.Unconditional.ContinuationInjectivity.PhysicalMaps
public import TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-!
# A smooth realization of the same physical reference phase

A cutoff near the compact graph of the original component extends its
actual partial-chart scalar observation. The extension agrees on a physical
map neighbourhood with the original phase. Its compact strip support is
the support of the same original test; no new phase is selected.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationInjectivity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]

/-- Compact graph extension for a supplied original inverse chart and
test. The agreement set is open and contains its entire original test graph. -/
theorem exists_same_reference_phase_kernel
    (test : InteriorPhaseTest E)
    (chart : PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, E)) (ModelWithCorners.prod IP I)
      (Point × E) (Point × M) ∞)
    (a₀ : ℝ) (u : C(Point, M))
    (hu : u ∈ physicalPhaseDomain test chart a₀) :
    ∃ K : Point × M → ℝ, ContMDiff (ModelWithCorners.prod IP I) 𝓘(ℝ) ∞ K ∧
      (∀ z m, z ∉ tsupport test.cutoff → K (z, m) = 0) ∧
      ∃ U : Set (Point × M), IsOpen U ∧
        (∀ z ∈ tsupport test.cutoff, (z, u z) ∈ U) ∧
        ∀ p ∈ U, K p = test.cutoff p.1 * test.covector
          (chart.symm (p.1 - (a₀, 0), p.2)).2 := by
  let offset (p : Point × M) : Point × M := (p.1 - (a₀, 0), p.2)
  have hOffset : ContMDiff (ModelWithCorners.prod IP I) (ModelWithCorners.prod IP I) ∞ offset :=
    (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
  let U₀ := offset ⁻¹' chart.target
  have hU₀ : IsOpen U₀ := chart.open_target.preimage hOffset.continuous
  let A := (fun z : Point ↦ (z, u z)) '' tsupport test.cutoff
  have hA : IsCompact A := test.compact.isCompact.image
    (continuous_id.prodMk u.continuous)
  have hAU : A ⊆ U₀ := by
    rintro p ⟨z, hz, rfl⟩
    exact hu z hz
  obtain ⟨U, hU, hAU', hUU₀⟩ := normal_exists_closure_subset hA.isClosed hU₀ hAU
  obtain ⟨ρ, hρ, _hρRange, hρSupport, hρOne⟩ :=
    (isClosed_closure : IsClosed (closure U)).exists_contMDiff_tsupport_subset_eq_one_iff
      (I := ModelWithCorners.prod IP I) hU₀ hUU₀
  let q (p : Point × M) : ℝ :=
    test.covector (chart.symm (offset p)).2
  have hq : ContMDiffOn (ModelWithCorners.prod IP I) 𝓘(ℝ) ∞ q U₀ :=
    test.covector.contDiff.contMDiff.comp_contMDiffOn
      (contMDiff_snd.comp_contMDiffOn
        (chart.symm.contMDiffOn.comp hOffset.contMDiffOn (fun _ hp ↦ hp)))
  let K (p : Point × M) : ℝ := ρ p • (test.cutoff p.1 * q p)
  have hK : ContMDiff (ModelWithCorners.prod IP I) 𝓘(ℝ) ∞ K := by
    apply contMDiff_of_tsupport
    intro p hp
    have hpU : p ∈ U₀ := hρSupport (tsupport_smul_subset_left _ _ hp)
    exact hρ.contMDiffAt.smul
      (((test.smooth.contMDiff.comp contMDiff_fst).contMDiffAt).mul
        (hq.contMDiffAt (hU₀.mem_nhds hpU)))
  refine ⟨K, hK, ?_, U, hU, ?_, ?_⟩
  · intro z m hz
    simp only [K, image_eq_zero_of_notMem_tsupport hz, zero_mul, smul_zero]
  · intro z hz
    exact hAU' ⟨z, hz, rfl⟩
  · intro p hp
    have hOne : ρ p = 1 := (hρOne p).1 (subset_closure hp)
    simp only [K, hOne, one_smul]
    rfl

omit [SigmaCompactSpace M] in
/-- A fixed compact graph neighbourhood induces an open neighbourhood
of the same original physical map. -/
theorem isOpen_compact_graph_neighbourhood
    {C : Set Point} (hC : IsCompact C) {U : Set (Point × M)} (hU : IsOpen U) :
    IsOpen {m : C(Point, M) | ∀ z ∈ C, (z, m z) ∈ U} := by
  let graph : C(Point, M) → C(Point, Point × M) := fun m ↦
    ⟨fun z ↦ (z, m z), continuous_id.prodMk m.continuous⟩
  have hg : Continuous graph := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.prodMk continuous_eval
  exact (ContinuousMap.isOpen_setOfPred_mapsTo hC hU).preimage hg

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [SigmaCompactSpace M] in
/-- If the scalar kernel agrees with the original test on its support,
the full Lebesgue integral is exactly the original restricted physical phase. -/
theorem same_reference_kernel_integral_eq_phase
    (test : InteriorPhaseTest E)
    (chart : PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, E)) (ModelWithCorners.prod IP I)
      (Point × E) (Point × M) ∞)
    (a₀ : ℝ) (K : Point × M → ℝ) (m : C(Point, M))
    (hOff : ∀ z, z ∉ tsupport test.cutoff → K (z, m z) = 0)
    (hEq : ∀ z ∈ tsupport test.cutoff,
      K (z, m z) = test.cutoff z * test.covector (chart.symm (z - (a₀, 0), m z)).2) :
    stripShiftIntegral K (1, 0) m 0 =
      physicalPhase test chart a₀ (ContinuousLinearEquiv.refl ℝ E) m := by
  rw [stripShiftIntegral]
  simp only [zero_smul, add_zero]
  let B := tsupport test.cutoff
  have hB : MeasurableSet B := (isClosed_tsupport test.cutoff).measurableSet
  have hRestrict : (volume.restrict openStrip : Measure Point).restrict B =
      volume.restrict B :=
    Measure.restrict_restrict_of_subset test.interior
  change (∫ z, K (z, m z)) =
    ∫ z, test.cutoff z * test.covector
      ((ContinuousLinearEquiv.refl ℝ E) (chart.symm (z - (a₀, 0), m z)).2)
      ∂((volume.restrict openStrip).restrict B)
  rw [hRestrict]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hOff]
  apply setIntegral_congr_fun hB
  intro z hz
  simpa only [ContinuousLinearEquiv.refl_apply] using hEq z hz

end JainFirst.Unconditional.ContinuationInjectivity
