module

public import JainFirst.Floer.AffineHarmonicEndRadii
public import JainFirst.Floer.AffineTreeHomogeneousRadii
import all JainFirst.Floer.AffineHarmonicEndRadii
import all JainFirst.Floer.AffineTreeHomogeneousRadii
import all JainFirst.NativeInterface.V2.AffineTreePath

/-! Harmonic caps shrink under affine insertion of finite marks, while the
exterior cutoff grows with the full marked width. -/

open Function

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

namespace MarkedAffineSplice

variable {n m : ℕ} (d : Domain n) (D : Domain m) (hn : 2 ≤ n) (hm : 2 ≤ m)
  (f : Fin n ↪ Fin m) {a b : ℝ}

/-- Insertion of additional finite marks cannot enlarge a harmonic input
cap in the common affine frame. -/
theorem harmonicAffineEndRadii_input_le_of_affine (ha : 0 < a)
    (h : ∀ i, finiteCoordinate D (f i) = a * finiteCoordinate d i + b) (i : Fin n) :
    (harmonicAffineEndRadii D hm).input (f i) ≤ a * (harmonicAffineEndRadii d hn).input i := by
  have hScale (i j : Fin n) : (finiteCoordinate D (f i) - finiteCoordinate D (f j))⁻¹ =
      a⁻¹ * (finiteCoordinate d i - finiteCoordinate d j)⁻¹ := by
    rw [h i,h j,show a * finiteCoordinate d i + b - (a * finiteCoordinate d j + b) =
      a * (finiteCoordinate d i - finiteCoordinate d j) by ring, mul_inv_rev, mul_comm]
  have hP : a⁻¹ * precedingReciprocal d i ≤ precedingReciprocal D (f i) := by
    unfold precedingReciprocal
    rw [← finiteUpper_mul _ _ (inv_pos.mpr ha)]
    apply (finiteUpper_le_iff i).mpr
    intro j
    rw [← hScale i j]
    exact le_finiteUpper (f i) (fun j ↦ (finiteCoordinate D (f i) - finiteCoordinate D j)⁻¹) (f j)
  have hN : a⁻¹ * followingReciprocal d i ≤ followingReciprocal D (f i) := by
    unfold followingReciprocal
    rw [← finiteUpper_mul _ _ (inv_pos.mpr ha)]
    apply (finiteUpper_le_iff i).mpr
    intro j
    rw [← hScale j i]
    exact le_finiteUpper (f i) (fun j ↦ (finiteCoordinate D j - finiteCoordinate D (f i))⁻¹) (f j)
  have hC : a⁻¹ * harmonicClearance d i ≤ harmonicClearance D (f i) := by
    simpa only [harmonicClearance,mul_add] using add_le_add hP hN
  have h₈ : 0 < 8 * (a⁻¹ * harmonicClearance d i) :=
    mul_pos (by norm_num) (mul_pos (inv_pos.mpr ha) (harmonicClearance_pos d hn i))
  have hR := inv_anti₀ h₈ (mul_le_mul_of_nonneg_left hC (by norm_num : (0 : ℝ) ≤ 8))
  change (8 * harmonicClearance D (f i))⁻¹ ≤ a * (8 * harmonicClearance d i)⁻¹
  rw [show a * (8 * harmonicClearance d i)⁻¹ = (8 * (a⁻¹ * harmonicClearance d i))⁻¹ by
    rw [show 8 * (a⁻¹ * harmonicClearance d i) = (8 * harmonicClearance d i) * a⁻¹ by ring,
      mul_inv_rev (8 * harmonicClearance d i) a⁻¹, inv_inv]]
  exact hR

/-- The exterior cutoff grows by at least the common positive dilation. -/
theorem harmonicAffineEndRadii_output_ge_of_affine
    (h : ∀ i, finiteCoordinate D (f i) = a * finiteCoordinate d i + b) :
    a * (harmonicAffineEndRadii d hn).output ≤ (harmonicAffineEndRadii D hm).output := by
  rw [harmonicAffineEndRadii_output, harmonicAffineEndRadii_output]
  linarith only [inputWidth_mul_le_of_affine d D f h (hn' := (by decide : (1 : ℕ) ≤ 2).trans hn)
    (hm' := (by decide : (1 : ℕ) ≤ 2).trans hm)]

private theorem inverse_finiteCoordinate_of_equiv (f : Fin n ≃ Fin m) (ha : 0 < a)
    (h : ∀ i, finiteCoordinate D (f i) = a * finiteCoordinate d i + b) (i : Fin m) :
    finiteCoordinate d (f.symm i) = a⁻¹ * finiteCoordinate D i + (-a⁻¹ * b) := by
  rw [← f.apply_symm_apply i, h, f.symm_apply_apply]
  field_simp [ha.ne']
  ring

/-- With the same complete set of finite marks, a change of affine frame
scales the harmonic input radius exactly. -/
theorem harmonicAffineEndRadii_input_of_affine_equiv (f : Fin n ≃ Fin m) (ha : 0 < a)
    (h : ∀ i, finiteCoordinate D (f i) = a * finiteCoordinate d i + b) (i : Fin n) :
    (harmonicAffineEndRadii D hm).input (f i) = a * (harmonicAffineEndRadii d hn).input i := by
  refine le_antisymm ?_ ?_
  · simpa only [Equiv.toEmbedding_apply] using
      harmonicAffineEndRadii_input_le_of_affine d D hn hm f.toEmbedding ha h i
  have hh := harmonicAffineEndRadii_input_le_of_affine D d hm hn f.symm.toEmbedding
    (inv_pos.mpr ha) (inverse_finiteCoordinate_of_equiv d D f ha h) (f i)
  change (harmonicAffineEndRadii d hn).input (f.symm (f i)) ≤ _ at hh
  rw [f.symm_apply_apply] at hh
  simpa only [← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul] using mul_le_mul_of_nonneg_left hh ha.le

/-- The complete marked width and exterior cutoff scale exactly under a
change of affine frame. -/
theorem harmonicAffineEndRadii_output_of_affine_equiv (f : Fin n ≃ Fin m) (ha : 0 < a)
    (h : ∀ i, finiteCoordinate D (f i) = a * finiteCoordinate d i + b) :
    (harmonicAffineEndRadii D hm).output = a * (harmonicAffineEndRadii d hn).output := by
  apply le_antisymm _ (harmonicAffineEndRadii_output_ge_of_affine d D hn hm f.toEmbedding h)
  have hh := harmonicAffineEndRadii_output_ge_of_affine D d hm hn f.symm.toEmbedding
    (inverse_finiteCoordinate_of_equiv d D f ha h)
  simpa only [← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul] using mul_le_mul_of_nonneg_left hh ha.le

end MarkedAffineSplice

namespace DomainTree

open MarkedAffineSplice

variable {O : Type} (T : DomainTree O) (hT : T.Valid) {b : ℕ}
  (p : SewingParameters T.edges b) (hp : SewingPositive p)

local notation "hn" => (fun e ↦ le_of_lt (hp e))
local notation "A" => T.affineContract hT p hn
local notation "Fibre" => EdgeSetContraction.tree (AffineContraction.contraction (A))
local notation "DP" => DomainTree.domain (Fibre) 0

/-- Harmonic plateau radii compare in the source and actual fully sewn
parent for every component and every preserved finite marked value. -/
theorem affineContract_harmonicRadius_bounds (v : Fin (T.edges + 1)) :
    ∃ f : Fin (T.arity v) ↪ Fin ((Fibre).arity 0),
      (∀ i, ((A).gauge v).toFun ((T.domain v).puncture i.succ) = (DP).puncture (f i).succ) ∧
      (∀ i, finiteCoordinate DP (f i) =
        (T.affinePathCoefficients hT p.1 v).1 * finiteCoordinate (T.domain v) i + (T.affinePathCoefficients hT p.1 v).2) ∧
      (∀ i, (harmonicAffineEndRadii DP ((A).contraction.valid.1 0)).input (f i) ≤
        (T.affinePathCoefficients hT p.1 v).1 * (harmonicAffineEndRadii (T.domain v) (hT.1 v)).input i) ∧
      (T.affinePathCoefficients hT p.1 v).1 * (harmonicAffineEndRadii (T.domain v) (hT.1 v)).output ≤
        (harmonicAffineEndRadii DP ((A).contraction.valid.1 0)).output := by
  obtain ⟨f,hmark,hcoords⟩ := T.affineContract_embeds_finiteMarks hT p hp v
  refine ⟨f,hmark,hcoords,?_,?_⟩
  · intro i
    exact harmonicAffineEndRadii_input_le_of_affine _ _ _ _ f (T.affinePathScale_pos hT p hp v) hcoords i
  · exact harmonicAffineEndRadii_output_ge_of_affine _ _ _ _ f hcoords

end DomainTree
end JainFirst.NativeInterface.V2

