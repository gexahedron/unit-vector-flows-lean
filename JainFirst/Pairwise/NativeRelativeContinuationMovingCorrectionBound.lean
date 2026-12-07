module

public import JainFirst.Pairwise.NativeRelativeContinuationMovingCurvature
public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelativeGeometry
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonRetained
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Analytic correction for the original selected moving continuation family

The compact target window is derived from the native confinement theorem for
the literal selected relative homotopy. The endpoint Hamiltonians are those
of the same retained cylindrical member; their integrals vanish by its
proved zero-Hamiltonian readback. Consequently the ordered end-integral
difference minus the integrated curvature has one bound for all necks and
all relative parameters in a prescribed ball.

This bounds only the analytic correction. The geometric area of the same
collared and capped strip remains its separate obligation.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR) {s : Finset E} {p b : HilbertParameters}

local notation "RD" => NativeCylindricalReindex.RemainingDart edge
local notation "Medge" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Λ" => HilbertParameters
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "A" => retainedData hQ W p s b

/-- Every original full endpoint path has zero endpoint Hamiltonian
integral at the literal retained cylindrical member. -/
theorem retained_continuationEndIntegral_eq_zero (x : C(ChordInterval, Medge)) :
    continuationEndIntegral (fun t y ↦ A.hamiltonian (t, y)) x = 0 := by
  simp only [continuationEndIntegral, retainedData_hamiltonian_zero hQ W s p b]
  simp

variable {forward : Bool}
  (Kfirst : Family G φ edge hRef upper hUpper hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (Ksecond : Family G φ edge hRef upper hUpper hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (bfirst bsecond : Λ)

/-- The original selected full-product moving solutions satisfy the
all-neck affine curvature bound, with their confinement derived. -/
theorem exists_selected_translatedData_curvature_cost_bound :
    ∃ B₀ B₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ ∀ T ≥ 0, ∀ c : Λ × Λ,
      ∀ {input output : HamiltonianChord A
          (movingLowerTrack G edge hRef upper hUpper WB a forward chordStart)
          (upperBrane edge hR s).support}
        (u : ContinuationStrip
          (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
          (lowerTrack G edge hRef upper hUpper WB a forward T)
          (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
        (∫ z in openStrip,
          |(translatedData Kfirst.family Ksecond.family bfirst bsecond T c).curvature z
            (stripMap u.map z)|) ≤ B₀ + B₁ * ‖c‖ := by
  obtain ⟨B₀, B₁, hB₀, hB₁, hcost⟩ :=
    exists_translatedData_curvature_cost_bound Kfirst.family Ksecond.family bfirst bsecond
      (NativeCylindricalSelectedComparison.isCompact_cylindricalCompactPerturbationRegion edge WB)
  refine ⟨B₀, B₁, hB₀, hB₁, fun T hT c input output u ↦ ?_⟩
  apply hcost T hT c (stripMap u.map) u.continuous_stripMap
  intro z _
  exact translatedData_uniform_confinement hQ W Kfirst Ksecond bfirst bsecond hT c u
    (stripParameter z.1, chordParameter z.2)

/-- One constant bounds the actual ordered end-integral correction for
every neck, every full original endpoint pair and every native solution.
It is selected after the fixed original members and the prescribed radius,
before the neck, relative parameter or strip. -/
theorem exists_selected_translatedData_analytic_correction_bound_on_ball
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T ≥ 0, ∀ c ∈ closedBall (0 : Λ × Λ) r,
      ∀ {input output : HamiltonianChord A
          (movingLowerTrack G edge hRef upper hUpper WB a forward chordStart)
          (upperBrane edge hR s).support}
        (u : ContinuationStrip
          (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
          (lowerTrack G edge hRef upper hUpper WB a forward T)
          (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
        continuationEndIntegral (fun t y ↦ A.hamiltonian (t, y)) input.val -
          continuationEndIntegral (fun t y ↦ A.hamiltonian (t, y)) output.val -
          (∫ z in openStrip,
            (translatedData Kfirst.family Ksecond.family bfirst bsecond T c).curvature z
              (stripMap u.map z)) ≤ B := by
  obtain ⟨B₀, B₁, hB₀, hB₁, hcost⟩ :=
    exists_selected_translatedData_curvature_cost_bound hQ W Kfirst Ksecond bfirst bsecond
  refine ⟨B₀ + B₁ * r, by positivity, fun T hT c hc input output u ↦ ?_⟩
  have hnorm : ‖c‖ ≤ r := by simpa only [mem_closedBall_zero_iff] using hc
  have hbound := (hcost T hT c u).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm hB₁))
  rw [retained_continuationEndIntegral_eq_zero, retained_continuationEndIntegral_eq_zero,
    sub_self, zero_sub]
  exact (neg_le_abs _).trans ((abs_integral_le_integral_abs).trans hbound)

/-- The same ordered analytic correction is bounded for each original
one-way selected family, with its own complete original endpoint carriers. -/
theorem exists_selected_family_analytic_correction_bound_on_ball
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c ∈ closedBall (0 : Λ) r,
      ∀ {input : HamiltonianChord A
          (movingLowerTrack G edge hRef upper hUpper WB a forward chordFinish)
          (upperBrane edge hR s).support}
        {output : HamiltonianChord A
          (movingLowerTrack G edge hRef upper hUpper WB a forward chordStart)
          (upperBrane edge hR s).support}
        (u : ContinuationStrip (Kfirst.family.data c)
          (movingLowerTrack G edge hRef upper hUpper WB a forward)
          (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
        continuationEndIntegral (fun t y ↦ A.hamiltonian (t, y)) input.val -
          continuationEndIntegral (fun t y ↦ A.hamiltonian (t, y)) output.val -
          (∫ z in openStrip, (Kfirst.family.data c).curvature z (stripMap u.map z)) ≤ B := by
  obtain ⟨B, hB, hcost⟩ := retained_family_curvature_bound_on_ball hQ W Kfirst r hr
  refine ⟨B, hB, fun c hc input output u ↦ ?_⟩
  have hnorm : ‖c‖ ≤ r := by simpa only [mem_closedBall_zero_iff] using hc
  have hbound := hcost c hnorm u
  rw [retained_continuationEndIntegral_eq_zero, retained_continuationEndIntegral_eq_zero,
    sub_self, zero_sub]
  exact (neg_le_abs _).trans ((abs_integral_le_integral_abs).trans hbound)

end JainFirst.Pairwise.NativeRelativeContinuationMoving
