module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryY
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryCupPolynomial
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryRoots
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryY
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryPolynomials
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveFlags
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBreaks
import all JainFirst.PaperFaithful.Pearl2.TopUnaryPhase
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers

/-! Every rigid zero-disc cup slot is realized by the same fixed ordered perturbations. -/

public noncomputable section

open Filter Function Polynomial Projectivization Set TauCeti
open JainFirst.Floer.V5.Morse3
open scoped LinearAlgebra.Projectivization Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "e" => trineShearCoordinates
local notation "p" k => trineShearMorsePoint k

private def pointOfCoefficients (v : Fin 4 → ℝ) (hv : v ≠ 0) : TrineLevel :=
  (e).symm (Projectivization.mk ℝ v hv)

private theorem coordinate_pointOfCoefficients (v : Fin 4 → ℝ) (hv : v ≠ 0) :
    e (pointOfCoefficients v hv) = Projectivization.mk ℝ v hv :=
  (e).apply_symm_apply _

private theorem move_pointOfCoefficients (a : ℝ) (v : Fin 4 → ℝ) (hv : v ≠ 0) :
    sharedBinaryMove a (pointOfCoefficients v hv) =
      pointOfCoefficients (sharedBinaryShearLinear a v) ((map_ne_zero_iff _ (LinearEquiv.injective _)).2 hv) := by
  apply (e).injective
  change e (sharedBinaryMove a (pointOfCoefficients v hv)) = e (pointOfCoefficients _ _)
  rw [move_projective, coordinate_pointOfCoefficients, coordinate_pointOfCoefficients, coe_mapDiffeomorph, map_mk]
  rfl

private theorem stable_flag (v : Fin 4 → ℝ) (hv : v ≠ 0) (k : Fin 4) :
    pointOfCoefficients v hv ∈ (Φ).stableSet (p k) ↔ v k ≠ 0 ∧ ∀ j < k, v j = 0 := by
  rw [trineAdaptive_same_stable, FirstUnaryBreaks.stable_iff_projective, rp3SymmetricField_mem_stableSet_iff]
  change (e (pointOfCoefficients v hv) ∈ affineOpen k ∧
    ∀ j < k, e (pointOfCoefficients v hv) ∉ affineOpen j) ↔ _
  simp only [coordinate_pointOfCoefficients, mk_mem_affineOpen_iff, not_ne_iff]

private theorem unstable_flag (v : Fin 4 → ℝ) (hv : v ≠ 0) (k : Fin 4) :
    pointOfCoefficients v hv ∈ (Φ).unstableSet (p k) ↔ v k ≠ 0 ∧ ∀ j > k, v j = 0 := by
  rw [trineAdaptive_same_unstable, TopUnary.trine_unstable_iff, rp3SymmetricField_mem_unstableSet_iff]
  simp only [coordinate_pointOfCoefficients, mk_mem_affineOpen_iff, not_ne_iff]

private theorem degree_of_high_flag (v : Fin 4 → ℝ) (z : Fin 4)
    (h : v z ≠ 0 ∧ ∀ j > z, v j = 0) : (sharedBinaryPolynomial v).natDegree = z.val := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.2
    intro d hd
    by_cases hl : d < 4
    · let j : Fin 4 := ⟨d, hl⟩
      change (sharedBinaryPolynomial v).coeff j.val = 0
      rw [sharedBinaryPolynomial_coeff]
      exact h.2 j hd
    · exact sharedBinaryPolynomial_coeff_of_ge _ (by omega)
  · rw [sharedBinaryPolynomial_coeff]
    exact h.1

private theorem coefficients_nonzero {P : ℝ[X]} (hP : P ≠ 0) (hdeg : P.natDegree ≤ 3) :
    (fun j : Fin 4 ↦ P.coeff j.val) ≠ 0 := by
  intro he
  apply hP
  have h := sharedBinaryPolynomial_of_coeffs P hdeg
  rw [he] at h
  simpa [sharedBinaryPolynomial] using h.symm

private theorem cup_degree_le {i j z : Fin 4} (h : i.val + j.val = z.val) :
    (sharedBinaryCupPolynomial i.val j.val).natDegree ≤ 3 := by
  rw [sharedBinaryCupPolynomial_degree, h]
  omega

/-- The unique common binary root is the projective line of
((X+1)^i(X-1)^j). -/
def sharedBinaryCupRoot (i j z : Fin 4) (h : i.val + j.val = z.val) : TrineLevel :=
  pointOfCoefficients (fun k ↦ (sharedBinaryCupPolynomial i.val j.val).coeff k.val)
    (coefficients_nonzero (sharedBinaryCupPolynomial_monic i.val j.val).ne_zero (cup_degree_le h))

private theorem cup_unstable (i j z : Fin 4) (h : i.val + j.val = z.val) :
    sharedBinaryCupRoot i j z h ∈ (Φ).unstableSet (p z) := by
  have hd : (sharedBinaryCupPolynomial i.val j.val).natDegree = z.val :=
    (sharedBinaryCupPolynomial_degree i.val j.val).trans h
  unfold sharedBinaryCupRoot
  apply (unstable_flag _ _ _).2
  constructor
  · rw [← hd, coeff_natDegree]
    rw [show (sharedBinaryCupPolynomial i.val j.val).leadingCoeff = 1 from
      sharedBinaryCupPolynomial_monic i.val j.val]
    exact one_ne_zero
  · intro k hk
    exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt hk)

private theorem stable_of_poly_order (v : Fin 4 → ℝ) (hv : v ≠ 0) (a : ℝ) (k : Fin 4)
    (h : let P := (sharedBinaryPolynomial v).comp (X + C (-a))
      P.coeff k.val ≠ 0 ∧ ∀ d < k.val, P.coeff d = 0) :
    (sharedBinaryMove a).symm (pointOfCoefficients v hv) ∈ (Φ).stableSet (p k) := by
  rw [sharedBinaryMove_inverse, move_pointOfCoefficients]
  apply (stable_flag _ _ _).2
  have hP := sharedBinaryPolynomial_translate (-a) v
  rw [← hP] at h
  dsimp only at h
  rw [sharedBinaryPolynomial_coeff] at h
  exact ⟨h.1, fun j hj ↦ (sharedBinaryPolynomial_coeff _ j).symm.trans (h.2 j.val hj)⟩

private theorem cup_stable_left (i j z : Fin 4) (h : i.val + j.val = z.val) :
    (sharedBinaryMove 1).symm (sharedBinaryCupRoot i j z h) ∈ (Φ).stableSet (p i) := by
  apply stable_of_poly_order
  dsimp only
  rw [sharedBinaryPolynomial_of_coeffs _ (cup_degree_le h)]
  simpa [sub_eq_add_neg] using sharedBinaryCupPolynomial_left_order i.val j.val

private theorem cup_stable_right (i j z : Fin 4) (h : i.val + j.val = z.val) :
    (sharedBinaryMove (-1)).symm (sharedBinaryCupRoot i j z h) ∈ (Φ).stableSet (p j) := by
  apply stable_of_poly_order
  dsimp only
  rw [sharedBinaryPolynomial_of_coeffs _ (cup_degree_le h), neg_neg]
  exact sharedBinaryCupPolynomial_right_order i.val j.val

def sharedBinaryCupY (i j z : Fin 4) (h : i.val + j.val = z.val) : SharedBinaryY ![i, j] z where
  node := sharedBinaryCupRoot i j z h
  output := HalfTrajectory.ofFlow trineAdaptiveField_adapted (Iic_mem_atBot 0)
    (Flow.mem_unstableSet.1 (cup_unstable i j z h))
  input flag := by
    refine Fin.cases ?_ (fun flag' ↦ ?_) flag
    · exact SharedBinaryInputRay.atNode _ (cup_stable_left i j z h)
    · obtain rfl : flag' = 0 := Subsingleton.elim _ _
      exact SharedBinaryInputRay.atNode _ (cup_stable_right i j z h)

private theorem lower_orders_of_Y {i j z : Fin 4} (u : SharedBinaryY ![i, j] z)
    (v : Fin 4 → ℝ) (hv : v ≠ 0) (hnode : u.node = pointOfCoefficients v hv) :
    (∀ d < i.val, ((sharedBinaryPolynomial v).comp (X - C 1)).coeff d = 0) ∧
    (∀ d < j.val, ((sharedBinaryPolynomial v).comp (X + C 1)).coeff d = 0) := by
  have hL := (u.input 0).original_stable
  have hR := (u.input 1).original_stable
  change (sharedBinaryMove 1).symm u.node ∈ (Φ).stableSet (p i) at hL
  change (sharedBinaryMove (-1)).symm u.node ∈ (Φ).stableSet (p j) at hR
  rw [hnode, sharedBinaryMove_inverse, move_pointOfCoefficients, stable_flag] at hL hR
  rw [neg_neg] at hR
  refine ⟨fun d hd ↦ ?_, fun d hd ↦ ?_⟩
  · let k : Fin 4 := ⟨d, hd.trans i.isLt⟩
    have hh := sharedBinaryPolynomial_translate (-1) v
    have hEq : X - C (1 : ℝ) = X + C (-1 : ℝ) := by simp [sub_eq_add_neg]
    change ((sharedBinaryPolynomial v).comp (X - C 1)).coeff k.val = 0
    rw [hEq, ← hh, sharedBinaryPolynomial_coeff]
    exact hL.2 k hd
  · let k : Fin 4 := ⟨d, hd.trans j.isLt⟩
    change ((sharedBinaryPolynomial v).comp (X + C 1)).coeff k.val = 0
    rw [← sharedBinaryPolynomial_translate, sharedBinaryPolynomial_coeff]
    exact hR.2 k hd

theorem sharedBinaryCupY_unique (i j z : Fin 4) (h : i.val + j.val = z.val)
    (u : SharedBinaryY ![i, j] z) : u = sharedBinaryCupY i j z h := by
  apply root_ext
  let q := e u.node
  let v := q.rep
  let hv : v ≠ 0 := rep_ne_zero q
  have hnode : u.node = pointOfCoefficients v hv := by
    apply (e).injective
    change q = e (pointOfCoefficients v hv)
    rw [coordinate_pointOfCoefficients, mk_rep]
  have ho := Flow.mem_unstableSet.2
    (HalfTrajectory.flow_tendsto trineAdaptiveField_adapted isPreconnected_Iic u.output (Iic_mem_atBot 0))
  rw [hnode, unstable_flag] at ho
  obtain ⟨hL, hR⟩ := lower_orders_of_Y u v hv hnode
  obtain ⟨c, hc⟩ := sharedBinaryCupPolynomial_exhaustive (sharedBinaryPolynomial v)
    (sharedBinaryPolynomial_ne_zero hv) i.val j.val ((degree_of_high_flag v z ho).trans h.symm) hL hR
  apply (e).injective
  change e u.node = e (sharedBinaryCupRoot i j z h)
  rw [hnode]
  unfold sharedBinaryCupRoot
  rw [coordinate_pointOfCoefficients, coordinate_pointOfCoefficients, mk_eq_mk_iff']
  refine ⟨c, sharedBinaryPolynomial_injective ?_⟩
  rw [sharedBinaryPolynomial_smul, sharedBinaryPolynomial_of_coeffs _ (cup_degree_le h), ← hc]

/-- One common actual generator-independent datum gives the nonzero
classical cup coefficient in every rigid zero-disc slot. -/
theorem sharedBinaryCupY_card (i j z : Fin 4) (h : i.val + j.val = z.val) :
    Nat.card (SharedBinaryY ![i, j] z) = 1 := by
  let : Unique (SharedBinaryY ![i, j] z) := ⟨⟨sharedBinaryCupY i j z h⟩, sharedBinaryCupY_unique i j z h⟩
  exact Nat.card_unique

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
