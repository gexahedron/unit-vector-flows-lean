module

public import JainFirst.Unconditional.ContinuationInjectivity.PhysicalMaps

/-!
# Neck injectivity from the original fixed physical phase

This is the intermediate analytic assembly.  It combines the proved
full-exterior alignment and compact-open convergence with local
uniqueness of the original scalar phase.  The paper consumer derives
that local uniqueness from the fixed phase's normalized covector;
it is not an extra premise of the original blueprint action.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationInjectivity

open JainFirst.Floer JainFirst.NativeInterface.V2
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

/-- A fixed negative-end phase, already proved locally to have a unique
small zero, determines the original neck from the literal physical map.
Only a threshold is raised; the supplied map family stays fixed. -/
theorem negative_maps_neck_injective_of_phase
    (u : Strip A input output) (hu : u.Nonstationary)
    (N : ℝ) (g : ∀ R : ℝ, N ≤ R → C(Square, M))
    (hOuter : ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ hR : N ≤ R, ∀ (s : ℝ) (t : ChordInterval), s ≤ -(R / 2) - 1 →
        dist (g R hR (stripParameter s, t))
          (u.map (stripParameter (s + R), t)) < ε)
    (phase : C(Point, M) → ℝ)
    (hZero : ∀ᶠ R : ℝ in atTop, ∀ hR : N ≤ R,
      phase (shiftedPhysicalMap R (g R hR)) = 0)
    {ε : ℝ} (hε : 0 < ε) {U : Set C(Point, M)}
    (hU : IsOpen U) (huU : shiftedPhysicalMap 0 u.map ∈ U)
    (hUnique : ∀ m ∈ U, ∀ a b : ℝ, |a| ≤ ε → |b| ≤ ε →
      phase (physicalShift a m) = 0 → phase (physicalShift b m) = 0 → a = b) :
    ∃ B : ℝ, ∃ hB : N ≤ B,
      ∀ (R R' : ℝ) (hR : B ≤ R) (hR' : B ≤ R'),
        g R (hB.trans hR) = g R' (hB.trans hR') → R = R' := by
  obtain ⟨B₀, hB₀, hAlign⟩ := negative_necks_close_of_outer_approximation u hu N g hOuter hε
  obtain ⟨B₁, hNear⟩ := eventually_atTop.1
    (eventually_negative_physical_neighbourhood u.map N g hOuter hU huU)
  obtain ⟨B₂, hPhase⟩ := eventually_atTop.1 hZero
  let B := max B₀ (max B₁ B₂)
  have hB : N ≤ B := hB₀.trans (le_max_left _ _)
  have hLate₀ (R : ℝ) (hR : B ≤ R) : B₀ ≤ R := (le_max_left _ _).trans hR
  have hLate₁ (R : ℝ) (hR : B ≤ R) : B₁ ≤ R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hLate₂ (R : ℝ) (hR : B ≤ R) : B₂ ≤ R :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  refine ⟨B, hB, fun R R' hR hR' hEq ↦ ?_⟩
  have hSmall := hAlign R R' (hLate₀ R hR) (hLate₀ R' hR') hEq
  let m := shiftedPhysicalMap R' (g R' (hB.trans hR'))
  have hm : m ∈ U := hNear R' (hLate₁ R' hR') (hB.trans hR')
  have hShift : physicalShift (R - R') m = shiftedPhysicalMap R (g R (hB.trans hR)) := by
    dsimp only [m]
    rw [physicalShift_shiftedPhysicalMap, sub_add_cancel, hEq]
  have hZeroShift : phase (physicalShift (R - R') m) = 0 := by
    rw [hShift]
    exact hPhase R (hLate₂ R hR) (hB.trans hR)
  have hZeroOrigin : phase (physicalShift 0 m) = 0 := by
    rw [physicalShift_zero]
    exact hPhase R' (hLate₂ R' hR') (hB.trans hR')
  have hDifference : R - R' = 0 := hUnique m hm (R - R') 0 hSmall.le
    (by simpa only [abs_zero] using hε.le) hZeroShift hZeroOrigin
  exact sub_eq_zero.mp hDifference

/-- The same assembly for the original positive-end phase.  The native
continuation maps are compared literally, with no translation quotient. -/
theorem positive_maps_neck_injective_of_phase
    (u : Strip A input output) (hu : u.Nonstationary)
    (N : ℝ) (g : ∀ R : ℝ, N ≤ R → C(Square, M))
    (hOuter : ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ hR : N ≤ R, ∀ (s : ℝ) (t : ChordInterval), R / 2 + 1 ≤ s →
        dist (g R hR (stripParameter s, t))
          (u.map (stripParameter (s - R), t)) < ε)
    (phase : C(Point, M) → ℝ)
    (hZero : ∀ᶠ R : ℝ in atTop, ∀ hR : N ≤ R,
      phase (shiftedPhysicalMap (-R) (g R hR)) = 0)
    {ε : ℝ} (hε : 0 < ε) {U : Set C(Point, M)}
    (hU : IsOpen U) (huU : shiftedPhysicalMap 0 u.map ∈ U)
    (hUnique : ∀ m ∈ U, ∀ a b : ℝ, |a| ≤ ε → |b| ≤ ε →
      phase (physicalShift a m) = 0 → phase (physicalShift b m) = 0 → a = b) :
    ∃ B : ℝ, ∃ hB : N ≤ B,
      ∀ (R R' : ℝ) (hR : B ≤ R) (hR' : B ≤ R'),
        g R (hB.trans hR) = g R' (hB.trans hR') → R = R' := by
  obtain ⟨B₀, hB₀, hAlign⟩ := positive_necks_close_of_outer_approximation u hu N g hOuter hε
  obtain ⟨B₁, hNear⟩ := eventually_atTop.1
    (eventually_positive_physical_neighbourhood u.map N g hOuter hU huU)
  obtain ⟨B₂, hPhase⟩ := eventually_atTop.1 hZero
  let B := max B₀ (max B₁ B₂)
  have hB : N ≤ B := hB₀.trans (le_max_left _ _)
  have hLate₀ (R : ℝ) (hR : B ≤ R) : B₀ ≤ R := (le_max_left _ _).trans hR
  have hLate₁ (R : ℝ) (hR : B ≤ R) : B₁ ≤ R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hLate₂ (R : ℝ) (hR : B ≤ R) : B₂ ≤ R :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  refine ⟨B, hB, fun R R' hR hR' hEq ↦ ?_⟩
  have hSmall := hAlign R R' (hLate₀ R hR) (hLate₀ R' hR') hEq
  let m := shiftedPhysicalMap (-R') (g R' (hB.trans hR'))
  have hm : m ∈ U := hNear R' (hLate₁ R' hR') (hB.trans hR')
  have hShift : physicalShift (R' - R) m = shiftedPhysicalMap (-R) (g R (hB.trans hR)) := by
    dsimp only [m]
    rw [physicalShift_shiftedPhysicalMap, show R' - R + -R' = -R from by ring, hEq]
  have hZeroShift : phase (physicalShift (R' - R) m) = 0 := by
    rw [hShift]
    exact hPhase R (hLate₂ R hR) (hB.trans hR)
  have hZeroOrigin : phase (physicalShift 0 m) = 0 := by
    rw [physicalShift_zero]
    exact hPhase R' (hLate₂ R' hR') (hB.trans hR')
  have hDifference : R' - R = 0 := hUnique m hm (R' - R) 0
    (by simpa only [abs_sub_comm R' R] using hSmall.le)
    (by simpa only [abs_zero] using hε.le) hZeroShift hZeroOrigin
  exact (sub_eq_zero.mp hDifference).symm

end JainFirst.Unconditional.ContinuationInjectivity
