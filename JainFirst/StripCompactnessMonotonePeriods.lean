module

public import JainFirst.StripCompactnessStripClasses
public import JainFirst.StripCompactnessDiscreteGap

/-!
# Relative monotonicity and same-endpoint strip periods

Closed labelled classes decompose into single-label relative classes. A common
monotonicity constant therefore gives discrete area differences for actual
same-endpoint strips. A Hamiltonian energy/class normalization then supplies the
uniform strip gap. The normalization and the restriction of the chosen labelled
area functional to the relative Maslov homomorphisms are explicit hypotheses.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory MeasureTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of X)) Zₘ

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- The Hamiltonian integral on a chord, with the native chord parametrization. -/
def HamiltonianChord.hamiltonianIntegral (x : HamiltonianChord D L₀ L₁) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, D.hamiltonian (t, x.val (chordParameter t))

/-- The Hamiltonian integral on every native chord is an integral of a continuous
function on the compact time interval. -/
theorem HamiltonianChord.integrableOn_hamiltonian (x : HamiltonianChord D L₀ L₁) :
    IntegrableOn (fun t ↦ D.hamiltonian (t, x.val (chordParameter t))) (Icc (0 : ℝ) 1) := by
  have hc : Continuous (fun t : ℝ ↦ x.val (chordParameter t)) :=
    x.val.continuous.comp continuous_projIcc
  exact (D.hamiltonian.contMDiff.continuous.comp
    (continuous_id.prodMk hc)).continuousOn.integrableOn_Icc

set_option maxHeartbeats 600000 in
/-- Periods of the individual relative classes imply periods of the area
difference of actual strips with the same chords. Ambient first homology is the
only topological premise. No strip energy-index proportionality is assumed. -/
theorem Strip.exists_int_area_difference_of_relative_periods
    (hM : (Cₛ M).ExactAt 1)
    (area : PolygonClass (TopCat.of M) (stripLabels L₀ L₁) →+ ℝ) (q : ℝ)
    (hperiod : ∀ j : Bool,
      ∀ z : ↥((TopPair.ofSubset (X := TopCat.of M) (stripLabels L₀ L₁ j)).singularHomology Zₘ 2),
        ∃ k : ℤ, area (PolygonClass.disc (X := TopCat.of M) (stripLabels L₀ L₁) j z) = q * k)
    (u v : Strip D input output) :
    ∃ k : ℤ, area u.polygonClass - area v.polygonClass = q * k := by
  exact StripCompactness.exists_int_period_of_boundary_eq (X := TopCat.of M)
    (stripLabels L₀ L₁) false hM area q hperiod
    (a := u.polygonClass) (b := v.polygonClass) (u.boundary_polygonClass_eq v)

variable [T2Space M] [SimplyConnectedSpace M]

set_option maxHeartbeats 600000 in
/-- Common relative monotonicity with constant `π` gives a uniform energy gap
for finitely many chords, once the displayed labelled area restrictions and the
Hamiltonian end normalization have been established. These two hypotheses are
geometric area comparisons, not compactness or regularity premises. -/
theorem exists_uniform_strip_energy_gap_of_labelled_monotonicity
    {C : Type*} [Finite C] (chord : C → HamiltonianChord D L₀ L₁) (x : M)
    (area : PolygonClass (TopCat.of M) (stripLabels L₀ L₁) →+ ℝ)
    (μ : ∀ j : Bool,
      ↥((TopPair.ofSubset (X := TopCat.of M) (stripLabels L₀ L₁ j)).singularHomology Zₘ 2) →+ ℤ)
    (hmono : ∀ (j : Bool)
      (z : ↥((TopPair.ofSubset (X := TopCat.of M) (stripLabels L₀ L₁ j)).singularHomology Zₘ 2)),
        area (PolygonClass.disc (X := TopCat.of M) (stripLabels L₀ L₁) j z) = Real.pi * (μ j z : ℝ))
    (henergy : ∀ i j, ∀ u : Strip D (chord i) (chord j),
      u.energy = area u.polygonClass + (chord i).hamiltonianIntegral -
        (chord j).hamiltonianIntegral) :
    ∃ δ > 0, ∀ i j, ∀ u : Strip D (chord i) (chord j),
      u.Nonstationary → δ ≤ u.energy := by
  apply exists_uniform_strip_energy_gap_of_discrete_periods chord Real.pi_pos
  intro i j u v
  have hM := StripCompactness.exactAt_one_of_simplyConnected (X := TopCat.of M) x
  obtain ⟨k, hk⟩ := u.exists_int_area_difference_of_relative_periods hM area Real.pi
    (fun j z ↦ ⟨μ j z, hmono j z⟩) v
  refine ⟨k, ?_⟩
  rw [henergy i j u, henergy i j v]
  linarith

end JainFirst.Floer
