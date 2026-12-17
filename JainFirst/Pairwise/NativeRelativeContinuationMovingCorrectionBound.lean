module

public import JainFirst.Pairwise.NativeRelativeContinuationMovingCurvature
public import JainFirst.Pairwise.NativeRelativeContinuationMovingTracks
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonBoundary
public import JainFirst.Pairwise.NativeContinuationConfinement
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonRetained
import all JainFirst.Floer.ContinuationCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Analytic correction for the original selected moving continuation family

The compact target window is derived directly from the native confinement
theorem and the literal selected relative homotopy's original boundary,
structure and Hamiltonian support readbacks. The endpoint Hamiltonians are those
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
  JainFirst.Pairwise.NativeContinuationConfinement
  JainFirst.Pairwise.NativePlanarBarrier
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
    continuationEndIntegral (fun t y ↦ (retainedData hQ W p s b).hamiltonian (t, y)) x = 0 := by
  simp only [continuationEndIntegral, retainedData_hamiltonian_zero hQ W s p b]
  simp

variable {forward : Bool}
  (Kfirst : Family G φ edge hRef upper hUpper hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (Ksecond : Family G φ edge hRef upper hUpper hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (bfirst bsecond : Λ)

omit [Fintype V] [Fact (R < 1 / 8)] in
private theorem analytic_lowerTrack_window_bounds {T : ℝ} (hT : 0 ≤ T)
    {R_w B_w : ℝ} (hRw : (NativeCylindricalAdmissible.bufferedWindow W).C + 2 ≤ R_w)
    (hBw : (NativeCylindricalAdmissible.bufferedWindow W).H ≤ B_w) :
    ∀ (d : ChordInterval) (x : Medge),
      x ∈ lowerTrack G edge hRef upper hUpper WB a forward T d →
      |(NativeCylindricalEdgeFirst.planarProjection RD x).im| ≤ B_w ∧
        (R_w < |(NativeCylindricalEdgeFirst.planarProjection RD x).re| →
          (NativeCylindricalEdgeFirst.planarProjection RD x).im ∈
            ({(NativeCylindricalAdmissible.bufferedWindow W).H,
              -(NativeCylindricalAdmissible.bufferedWindow W).H,
              0, 8 * R * GraphTrace.horizontalTraceRotation.im,
              -4 * R * GraphTrace.horizontalTraceRotation.im} : Finset ℝ)) := by
  intro d x hx
  rcases hx with ⟨⟨y, hy⟩, _⟩
  have hre : (NativeCylindricalEdgeFirst.planarProjection RD x).re = y := by
    change x.1.1.re = y
    rw [← hy]
    rfl
  have him : (NativeCylindricalEdgeFirst.planarProjection RD x).im =
      profile WB forward T d y := by
    change x.1.1.im = _
    rw [← hy]
    rfl
  rw [hre, him]
  refine ⟨(profile_bound WB forward hT d y).trans hBw, fun hgt ↦ ?_⟩
  have hgt' : (NativeCylindricalAdmissible.bufferedWindow W).C + 2 < |y| := hRw.trans_lt hgt
  rcases lt_abs.1 hgt' with hpos | hneg
  · rw [(profile_horizontal_tails WB forward T d).2 y hpos.le]
    simp
  · rw [(profile_horizontal_tails WB forward T d).1 y (by linarith)]
    simp

/-- Attach the existing native barrier theorem directly to the same full
moving solution. This local proof needs no free-region visit or compactification. -/
private theorem analytic_translatedData_uniform_confinement
    {T : ℝ} (hT : 0 ≤ T) (c : Λ × Λ)
    {input output : HamiltonianChord A
      (movingLowerTrack G edge hRef upper hUpper WB a forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip
      (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
      (lowerTrack G edge hRef upper hUpper WB a forward T)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val) :
    ∀ q : ChordInterval × ChordInterval,
      NativeCylindricalEdgeFirst.planarProjection RD (u.map q) ∈
        cylindricalConfinementWindow WB := by
  have : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  have : IsManifold (𝓡 2) ω UnitSphere :=
    EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
  have hSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
    IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
  have : ∀ _ : RD, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ hSphere
  have hStructure :
      (translatedData Kfirst.family Ksecond.family bfirst bsecond T c).complexStructure =
        (Kfirst.family.data bfirst).complexStructure :=
    (translatedData_sameComplexStructure Kfirst.family Ksecond.family
      bfirst bsecond T c).trans (Kfirst.family.sameComplexStructure bfirst).symm
  have hZero : ∀ (z : ℝ × ℝ) (x : Medge),
      x ∈ closure ((cylindricalCompactPerturbationRegion edge WB)ᶜ) →
      (NativeCylindricalEdgeFirst.edgeForm RD).hamiltonianVectorField
        (fun y ↦ (translatedData Kfirst.family Ksecond.family bfirst bsecond T c).hamiltonian
          (z, y)) x = 0 := by
    rintro ⟨r, t⟩ x hx
    apply data_zero_X_of_perturbations Kfirst.family Ksecond.family
      (shiftedParameter bfirst T c.1) (shiftedParameter bsecond T c.2)
      (retainedData_hamiltonian_zero hQ W s p b)
    · exact Kfirst.family.hamiltonianVectorField_perturbation_zero _ _ _ (Or.inr hx)
    · exact Ksecond.family.hamiltonianVectorField_perturbation_zero _ _ _ (Or.inr hx)
  obtain ⟨hCh, _, hUp⟩ := boundary_window_bounds G edge hRef upper hUpper hR
    WB s a forward A (retainedData_hamiltonian_zero hQ W s p b)
    (R_w := (NativeCylindricalAdmissible.bufferedWindow W).C + 3)
    (B_w := (NativeCylindricalAdmissible.bufferedWindow W).H + 1) (by linarith) (by linarith)
  apply native_continuation_mem_window (NativeCylindricalEdgeFirst.planarProjection RD) u
    ((NativeCylindricalAdmissible.bufferedWindow W).C + 3)
    ((NativeCylindricalAdmissible.bufferedWindow W).H + 1)
    {(NativeCylindricalAdmissible.bufferedWindow W).H,
      -(NativeCylindricalAdmissible.bufferedWindow W).H,
      0, 8 * R * GraphTrace.horizontalTraceRotation.im,
      -4 * R * GraphTrace.horizontalTraceRotation.im}
    (hCh chordStart (Or.inl rfl) input)
    (hCh chordStart (Or.inl rfl) output)
    (analytic_lowerTrack_window_bounds W hT (by linarith) (by linarith))
    (fun _ x hx ↦ hUp x hx)
  · intro z x hx v
    rw [hStructure]
    apply Kfirst.planar_split_J bfirst z x v
    intro hsmall
    exact hx (interior_subset (tight_window_subset_interior_confinement WB hsmall))
  · intro z x hx
    rw [hZero z x (subset_closure hx), map_zero]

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
  exact analytic_translatedData_uniform_confinement hQ W Kfirst Ksecond bfirst bsecond hT c u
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
        continuationEndIntegral (fun t y ↦ (retainedData hQ W p s b).hamiltonian (t, y)) input.val -
          continuationEndIntegral (fun t y ↦ (retainedData hQ W p s b).hamiltonian (t, y)) output.val -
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
        continuationEndIntegral (fun t y ↦ (retainedData hQ W p s b).hamiltonian (t, y)) input.val -
          continuationEndIntegral (fun t y ↦ (retainedData hQ W p s b).hamiltonian (t, y)) output.val -
          (∫ z in openStrip, (Kfirst.family.data c).curvature z (stripMap u.map z)) ≤ B := by
  obtain ⟨B, hB, hcost⟩ := retained_family_curvature_bound_on_ball hQ W Kfirst r hr
  refine ⟨B, hB, fun c hc input output u ↦ ?_⟩
  have hnorm : ‖c‖ ≤ r := by simpa only [mem_closedBall_zero_iff] using hc
  have hbound := hcost c hnorm u
  rw [retained_continuationEndIntegral_eq_zero, retained_continuationEndIntegral_eq_zero,
    sub_self, zero_sub]
  exact (neg_le_abs _).trans ((abs_integral_le_integral_abs).trans hbound)

end JainFirst.Pairwise.NativeRelativeContinuationMoving
