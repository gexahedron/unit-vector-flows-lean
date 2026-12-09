module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTrine
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveFlags
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBreaks
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveCells
import all JainFirst.PaperFaithful.Pearl2.TopUnaryPhase
import all JainFirst.PaperFaithful.Pearl2.TrineShearMorse

/-! Distinct physical roots for the two ordered top curvature cuts. -/

public noncomputable section

open Filter Function Projectivization Set TauCeti
open JainFirst.Floer.V5.Morse3
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "e" => trineShearCoordinates
local notation "Φ" => trineAdaptiveField_adapted.flow

@[expose] def sharedBinaryTranslateCoefficients (a : ℝ) (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![v 0 + a * v 1 + a ^ 2 * v 2 + a ^ 3 * v 3,
    v 1 + 2 * a * v 2 + 3 * a ^ 2 * v 3, v 2 + 3 * a * v 3, v 3]

@[expose] def sharedBinaryShearLinear (a : ℝ) : (Fin 4 → ℝ) ≃ₗ[ℝ] Fin 4 → ℝ where
  toFun := sharedBinaryTranslateCoefficients a
  invFun := sharedBinaryTranslateCoefficients (-a)
  left_inv v := by
    ext j
    fin_cases j
    all_goals simp [sharedBinaryTranslateCoefficients]
    all_goals ring
  right_inv v := by
    ext j
    fin_cases j
    all_goals simp [sharedBinaryTranslateCoefficients]
    all_goals ring
  map_add' v w := by
    ext j
    fin_cases j
    all_goals simp [sharedBinaryTranslateCoefficients]
    all_goals ring
  map_smul' r v := by
    ext j
    fin_cases j
    all_goals simp [sharedBinaryTranslateCoefficients]
    all_goals ring

/-- A physical diffeomorphism of the trine in the selected projective Morse coordinates. -/
def sharedBinaryMove (a : ℝ) : TrineLevel ≃ₘ⟮𝕀, 𝕀⟯ TrineLevel :=
  ((e).trans (mapDiffeomorph (sharedBinaryShearLinear a) ∞)).trans (e).symm

private theorem move_projective (a : ℝ) (q : TrineLevel) :
    e (sharedBinaryMove a q) = mapDiffeomorph (sharedBinaryShearLinear a) ∞ (e q) :=
  (e).apply_symm_apply _

private theorem shearLinear_mk_add (a b : ℝ) (v : Fin 4 → ℝ) :
    sharedBinaryShearLinear a (sharedBinaryShearLinear b v) = sharedBinaryShearLinear (a + b) v := by
  ext j
  fin_cases j
  all_goals simp [sharedBinaryShearLinear, sharedBinaryTranslateCoefficients]
  all_goals ring

theorem sharedBinaryMove_add (a b : ℝ) (q : TrineLevel) :
    sharedBinaryMove a (sharedBinaryMove b q) = sharedBinaryMove (a + b) q := by
  apply (e).injective
  change e (sharedBinaryMove a (sharedBinaryMove b q)) = e (sharedBinaryMove (a + b) q)
  rw [move_projective, move_projective, move_projective]
  generalize e q = p
  induction p using Projectivization.ind with
  | h v hv =>
    simp only [coe_mapDiffeomorph, map_mk]
    rw [mk_eq_mk_iff']
    exact ⟨1, (one_smul ℝ _).trans ((shearLinear_mk_add a b v).symm)⟩

theorem sharedBinaryMove_zero (q : TrineLevel) : sharedBinaryMove 0 q = q := by
  apply (e).injective
  change e (sharedBinaryMove 0 q) = e q
  rw [move_projective]
  generalize e q = p
  induction p using Projectivization.ind with
  | h v hv =>
    simp only [coe_mapDiffeomorph, map_mk]
    rw [mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    rw [one_smul]
    ext j
    fin_cases j <;> simp [sharedBinaryShearLinear, sharedBinaryTranslateCoefficients]

theorem sharedBinaryMove_inverse (a : ℝ) (q : TrineLevel) :
    (sharedBinaryMove a).symm q = sharedBinaryMove (-a) q := by
  apply (sharedBinaryMove a).injective
  change sharedBinaryMove a ((sharedBinaryMove a).symm q) = sharedBinaryMove a (sharedBinaryMove (-a) q)
  rw [Diffeomorph.apply_symm_apply, sharedBinaryMove_add, add_neg_cancel, sharedBinaryMove_zero]

theorem sharedBinaryMove_minimum (a : ℝ) : sharedBinaryMove a p₀ = p₀ := by
  apply (e).injective
  change e (sharedBinaryMove a p₀) = e p₀
  rw [move_projective, trineShearCoordinates_point]
  simp only [coe_mapDiffeomorph, coordinateLine, map_mk]
  rw [mk_eq_mk_iff']
  refine ⟨1, ?_⟩
  rw [one_smul]
  ext j
  fin_cases j <;> norm_num [sharedBinaryShearLinear, sharedBinaryTranslateCoefficients, Pi.single_apply]

/-- Distinct nonzero parameters produce the two top Y roots. -/
def sharedBinaryRoot (a : ℝ) : TrineLevel := sharedBinaryMove a p₃

private def rootVector (a : ℝ) : Fin 4 → ℝ := ![a ^ 3, 3 * a ^ 2, 3 * a, 1]

private theorem rootVector_ne_zero (a : ℝ) : rootVector a ≠ 0 := by
  intro h
  have hz := congrFun h (3 : Fin 4)
  norm_num [rootVector] at hz

private theorem root_projective (a : ℝ) :
    e (sharedBinaryRoot a) = Projectivization.mk ℝ (rootVector a) (rootVector_ne_zero a) := by
  unfold sharedBinaryRoot
  rw [move_projective, trineShearCoordinates_point]
  simp only [coe_mapDiffeomorph, coordinateLine, map_mk]
  rw [mk_eq_mk_iff']
  refine ⟨1, ?_⟩
  rw [one_smul]
  ext j
  fin_cases j <;> norm_num [sharedBinaryShearLinear, sharedBinaryTranslateCoefficients, rootVector, Pi.single_apply]

theorem sharedBinaryRoot_injective : Injective sharedBinaryRoot := by
  intro a b h
  have he := congrArg (fun q : TrineLevel ↦ affineChart (3 : Fin 4) (e q) (2 : Fin 3)) h
  rw [root_projective, root_projective, affineChart_mk, affineChart_mk] at he
  change (3 * a) / 1 = (3 * b) / 1 at he
  simp only [div_one] at he
  linarith only [he]

theorem sharedBinaryRoot_top_unstable (a : ℝ) : sharedBinaryRoot a ∈ (Φ).unstableSet p₃ := by
  rw [trineAdaptive_same_unstable, TopUnary.trine_unstable_iff, rp3SymmetricField_mem_unstableSet_iff,
    root_projective]
  have h : ∀ j : Fin 4, ¬ (3 : Fin 4) < j := by decide
  simp only [h, false_implies, implies_true, and_true, mk_mem_affineOpen_iff]
  norm_num [rootVector]

theorem sharedBinaryRoot_minimum_stable {a : ℝ} (ha : a ≠ 0) : sharedBinaryRoot a ∈ (Φ).stableSet p₀ := by
  rw [trineAdaptive_same_stable, FirstUnaryBreaks.stable_iff_projective, rp3SymmetricField_mem_stableSet_iff]
  change e (sharedBinaryRoot a) ∈ affineOpen 0 ∧ ∀ j < (0 : Fin 4), e (sharedBinaryRoot a) ∉ affineOpen j
  rw [root_projective]
  have h : ∀ j : Fin 4, ¬ j < (0 : Fin 4) := by decide
  simp only [h, false_implies, implies_true, and_true, mk_mem_affineOpen_iff]
  exact pow_ne_zero 3 ha

/-- From either top root the other ordered input, read in its own
fixed input coordinates, belongs to the minimum stable set. -/
theorem sharedBinaryRoot_opposite_input (a : ℝ) (ha : a ≠ 0) :
    (sharedBinaryMove (-a)).symm (sharedBinaryRoot a) ∈ (Φ).stableSet p₀ := by
  rw [sharedBinaryMove_inverse, neg_neg]
  change sharedBinaryMove a (sharedBinaryMove a p₃) ∈ (Φ).stableSet p₀
  rw [sharedBinaryMove_add]
  exact sharedBinaryRoot_minimum_stable (fun h ↦ ha (by linarith only [h]))

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
