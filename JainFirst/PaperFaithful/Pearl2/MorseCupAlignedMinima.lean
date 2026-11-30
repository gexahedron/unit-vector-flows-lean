module

public import JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all JainFirst.PaperFaithful.Pearl2.MorseCup
import all JainFirst.Floer.V5.Cards.Morse3Projective

/-!
# Aligning the two actual binary input minima

Postcompose the two projective value models by subtracting the first
coordinate from the other coordinates. Every descending stable flag is
unchanged, and both input minima are the actual output minimum.
-/

public noncomputable section

open Function Filter Projectivization Set TauCeti
open JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped ContDiff Manifold LinearAlgebra.Projectivization Topology

namespace JainFirst.PaperFaithful.Pearl2.Cup

open MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The invertible lower triangular map subtracts the first value from each later value. -/
@[expose] def alignValueCoordinates : (Fin 4 → ℝ) ≃ₗ[ℝ] Fin 4 → ℝ where
  toFun v := ![v 0, v 1 - v 0, v 2 - v 0, v 3 - v 0]
  invFun v := ![v 0, v 1 + v 0, v 2 + v 0, v 3 + v 0]
  left_inv v := by ext k; fin_cases k <;> simp
  right_inv v := by ext k; fin_cases k <;> simp
  map_add' v w := by ext k; fin_cases k <;> simp <;> ring
  map_smul' c v := by ext k; fin_cases k <;> simp <;> ring

private theorem alignValueCoordinates_eq_of_zero {v : Fin 4 → ℝ} (h : v 0 = 0) :
    alignValueCoordinates v = v := by
  ext j
  fin_cases j <;> simp [alignValueCoordinates, h]

private theorem alignValueCoordinates_first_index (k : Fin 4) (v : Fin 4 → ℝ) :
    (alignValueCoordinates v k ≠ 0 ∧ ∀ b < k, alignValueCoordinates v b = 0) ↔
      (v k ≠ 0 ∧ ∀ b < k, v b = 0) := by
  by_cases hk : k = 0
  · subst k
    simp [alignValueCoordinates]
  · have hlt : 0 < k := Fin.pos_iff_ne_zero.mpr hk
    constructor
    · intro h
      have h₀ : v 0 = 0 := h.2 0 hlt
      simpa only [alignValueCoordinates_eq_of_zero h₀] using h
    · intro h
      rw [alignValueCoordinates_eq_of_zero (h.2 0 hlt)]
      exact h

/-- The actual smooth diffeomorphism induced by the triangular coefficient map. -/
@[expose] def alignValueProjective : ProjectiveDiffeomorph :=
  mapDiffeomorph alignValueCoordinates ∞

theorem alignValueProjective_stableFlag (k : Fin 4) (p : ℙ ℝ (Fin 4 → ℝ)) :
    (alignValueProjective p ∈ affineOpen k ∧ ∀ b < k, alignValueProjective p ∉ affineOpen b) ↔
      (p ∈ affineOpen k ∧ ∀ b < k, p ∉ affineOpen b) := by
  induction p using Projectivization.ind with
  | h v hv =>
    simp only [alignValueProjective, coe_mapDiffeomorph, map_mk, mk_mem_affineOpen_iff, not_not,
      LinearEquiv.coe_coe]
    exact alignValueCoordinates_first_index k v

@[expose] def alignInput (d : ProjectiveDiffeomorph) : ProjectiveDiffeomorph :=
  d.trans alignValueProjective

abbrev alignedFirst : ProjectiveDiffeomorph := alignInput valueDiffeomorph
abbrev alignedSecond : ProjectiveDiffeomorph := alignInput reverseValueDiffeomorph

private theorem primaryValueAtMinimum :
    vandermonde (Pi.single (0 : Fin 4) 1) = fun _ ↦ 1 := by
  ext j
  fin_cases j <;> norm_num [vandermonde, Pi.single_apply]

private theorem oppositeValueAtMinimum :
    (vandermonde.trans reverseValues) (Pi.single (0 : Fin 4) 1) = fun _ ↦ 1 := by
  rw [LinearEquiv.trans_apply, primaryValueAtMinimum]
  rfl

private theorem alignValueCoordinates_allOnes :
    alignValueCoordinates (fun _ ↦ 1) = Pi.single (0 : Fin 4) 1 := by
  ext j
  fin_cases j <;> norm_num [alignValueCoordinates, Pi.single_apply]

private theorem inputLinear_fixes_minimum (e : (Fin 4 → ℝ) ≃ₗ[ℝ] Fin 4 → ℝ)
    (he : e (Pi.single (0 : Fin 4) 1) = fun _ ↦ 1) :
    alignInput (mapDiffeomorph e ∞) (coordinateLine 0) = coordinateLine 0 := by
  change alignValueProjective (mapDiffeomorph e ∞ (coordinateLine 0)) = coordinateLine 0
  unfold coordinateLine
  simp only [alignValueProjective, coe_mapDiffeomorph, map_mk, LinearEquiv.coe_coe]
  have hv : alignValueCoordinates (e (Pi.single (0 : Fin 4) 1)) = Pi.single 0 1 := by
    rw [he, alignValueCoordinates_allOnes]
  have hn : (Pi.single 0 1 : Fin 4 → ℝ) ≠ 0 := by simp
  let b : {v : Fin 4 → ℝ // v ≠ 0} := ⟨Pi.single 0 1, hn⟩
  let a : {v : Fin 4 → ℝ // v ≠ 0} := ⟨alignValueCoordinates (e (Pi.single 0 1)), hv.symm ▸ hn⟩
  have heq : a = b := Subtype.ext hv
  exact congrArg (fun v : {v : Fin 4 → ℝ // v ≠ 0} ↦ mk ℝ v.val v.property) heq

theorem alignedFirst_fixes_minimum : alignedFirst (coordinateLine 0) = coordinateLine 0 :=
  inputLinear_fixes_minimum vandermonde primaryValueAtMinimum

theorem alignedSecond_fixes_minimum : alignedSecond (coordinateLine 0) = coordinateLine 0 :=
  inputLinear_fixes_minimum (vandermonde.trans reverseValues) oppositeValueAtMinimum

/-- Every stable set for the actual rearranged field retains the original
actual input stable cell. This holds at all degrees. -/
theorem cupInput_aligned_stable_iff (d : ProjectiveDiffeomorph) (k : Fin 4) (p : TrineLevel) :
    p ∈ (cupInputField_adapted (alignInput d)).flow.stableSet (cupInputPoint (alignInput d) k) ↔
      p ∈ (cupInputField_adapted d).flow.stableSet (cupInputPoint d k) := by
  rw [cupInput_stable_iff, cupInput_stable_iff, inputField_stable_iff, inputField_stable_iff,
    rp3SymmetricField_mem_stableSet_iff, rp3SymmetricField_mem_stableSet_iff]
  change (alignValueProjective (d (trineShearCoordinates p)) ∈ affineOpen k ∧
      ∀ b < k, alignValueProjective (d (trineShearCoordinates p)) ∉ affineOpen b) ↔ _
  exact alignValueProjective_stableFlag k (d (trineShearCoordinates p))

theorem cupInputPoint_zero_of_fixes (d : ProjectiveDiffeomorph)
    (h : d (coordinateLine 0) = coordinateLine 0) :
    cupInputPoint d 0 = trineShearMorsePoint 0 := by
  have he : d.symm (coordinateLine 0) = coordinateLine 0 :=
    (congrArg d.symm h.symm).trans (d.symm_apply_apply _)
  have hq : trineShearCoordinates (cupInputPoint d 0) = coordinateLine 0 :=
    (trineShearCoordinates.apply_symm_apply _).trans he
  exact trineShearCoordinates.injective (hq.trans (trineShearCoordinates_point 0).symm)

/-- The two new actual input critical minima coincide with the output minimum. -/
theorem alignedInput_minima :
    cupInputPoint alignedFirst 0 = trineShearMorsePoint 0 ∧
      cupInputPoint alignedSecond 0 = trineShearMorsePoint 0 :=
  ⟨cupInputPoint_zero_of_fixes _ alignedFirst_fixes_minimum,
    cupInputPoint_zero_of_fixes _ alignedSecond_fixes_minimum⟩

/-- The stationary complete ray at the actual common minimum in any input
model fixing the minimum projective line. -/
theorem alignedInput_flow_minimum (d : ProjectiveDiffeomorph)
    (h : d (coordinateLine 0) = coordinateLine 0) (t : ℝ) :
    (cupInputField_adapted d).flow t (trineShearMorsePoint 0) = trineShearMorsePoint 0 := by
  let p := trineShearMorsePoint (0 : Fin 4)
  let e := trineShearCoordinates.trans d
  have ht := Floer.V5.Morse3.flow_apply (cupInputField_adapted d) (inputField_adapted d)
    trineShearCoordinates (trineShearCoordinates.mfderiv_apply_mpullback (by simp) (inputField d)) t p
  have hd := Floer.V5.Morse3.flow_apply (inputField_adapted d) rp3SymmetricField_adapted d
    (d.mfderiv_apply_mpullback (by simp) rp3SymmetricField) t (trineShearCoordinates p)
  have he : e p = coordinateLine 0 := by
    change d (trineShearCoordinates (trineShearMorsePoint 0)) = _
    rw [trineShearCoordinates_point, h]
  have hFlow : d (trineShearCoordinates ((cupInputField_adapted d).flow t p)) = coordinateLine 0 := by
    rw [← ht, ← hd]
    change rp3SymmetricField_adapted.flow t (e p) = _
    rw [he]
    exact rp3SymmetricField_adapted.flow_apply_of_mfderiv_eq_zero (rp3_coordinateLine_critical 0) t
  exact e.injective (hFlow.trans he.symm)

end JainFirst.PaperFaithful.Pearl2.Cup
