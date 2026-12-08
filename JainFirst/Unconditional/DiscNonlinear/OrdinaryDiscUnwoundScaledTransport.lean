module

public import JainFirst.Unconditional.DiscNonlinear.OrdinaryDiscUnwoundGeometry
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceControlledInsertionMatrix

/-! Reuse the exact closed-strip derivative estimate of the original
insertion for the literal fixed ordinary marked lift. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise
open OrdinaryStage DiscResidual TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}
  {s : Finset E} {x : mixedStageChord G (P.data s) s} {upper : Bool}

local notation "Point" => (ℝ × ℝ)
local notation "K" => (Icc (0 : ℝ) 1 ×ˢ (closedDisc : Set ℂ))

variable (b : OrdinaryFaceFibre G φ P s x upper)
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The fixed marked disc lies in the original disc throughout the
operation. The factor a rescales the literal derivative at both edges. -/
theorem exists_ordinaryFixedLift_scaled_actual_insertion_bound
    (R : ℝ × ℂ → Y) (hR : ContDiffOn ℝ ∞ R K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (node ε : ℝ), 0 < ε → ε ≤ 1 →
      ∀ z ∈ Floer.closedStrip,
        scaleFactor ε (sideCoordinate upper node z) *
          ‖fderivWithin ℝ (fun p : Point ↦ R (p.2, ordinaryMarkedInsertion b node ε p))
            Floer.closedStrip z‖ ≤ C := by
  let m : ℂ := (fibreDisc b).mark
  have hm : ‖m‖ = 1 := by
    simpa only [discBoundary, mem_sphere_zero_iff_norm] using (fibreDisc b).mark.property
  let J (q : ℝ × ℂ) := (q.1, m * q.2)
  have hJK : MapsTo J K K := by
    intro q hq
    refine ⟨hq.1, ?_⟩
    change m * q.2 ∈ closedDisc
    rw [closedDisc, mem_closedBall_zero_iff, norm_mul, hm, one_mul]
    exact mem_closedBall_zero_iff.1 hq.2
  have hJ : ContDiff ℝ ∞ J :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  obtain ⟨B, hB, hBound⟩ := exists_scaleFactor_mul_fderiv_le
  obtain ⟨C, hC, hDeriv⟩ := exists_uniform_actual_insert_matrix_derivative
    (R ∘ J) (hR.comp hJ.contDiffOn hJK)
    (fun side node ε z ↦ scaleFactor ε (sideCoordinate side node z))
    (fun side node ε z ↦ by
      unfold scaleFactor
      have hn : 0 ≤ radialRadius ε (sideCoordinate side node z) := Real.sqrt_nonneg _
      have hden : 0 < 1 + radialRadius ε (sideCoordinate side node z) := by linarith
      exact sub_nonneg.mpr ((div_le_one hden).2
        ((insertionCutoff_le_one _).trans (le_add_of_nonneg_right hn))))
    (fun side node ε z ↦ scaleFactor_le_one ε (sideCoordinate side node z))
    hB hBound
  exact ⟨C, hC, fun node ε hε hε₁ z hz ↦ hDeriv upper node ε hε hε₁ z hz⟩

/-- A fixed smooth ordinary disc lift is a special case of the same
actual time-dependent feature estimate, with time omitted. -/
theorem exists_ordinaryFixedLift_scaled_derivative_bound
    (R : ℂ → Y) (hR : ContDiffOn ℝ ∞ R closedDisc) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (node ε : ℝ), 0 < ε → ε ≤ 1 →
      ∀ z ∈ Floer.closedStrip,
        scaleFactor ε (sideCoordinate upper node z) *
          ‖fderivWithin ℝ (R ∘ ordinaryMarkedInsertion b node ε) Floer.closedStrip z‖ ≤ C := by
  have hSnd : MapsTo (Prod.snd : ℝ × ℂ → ℂ) K closedDisc := fun _ h ↦ h.2
  have hR' : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ ↦ R q.2) K :=
    hR.comp contDiff_snd.contDiffOn hSnd
  exact exists_ordinaryFixedLift_scaled_actual_insertion_bound b (fun q ↦ R q.2) hR'

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_ordinaryFixedLift_scaled_actual_insertion_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_ordinaryFixedLift_scaled_actual_insertion_bound

end JainFirst.Unconditional.DiscNonlinear
