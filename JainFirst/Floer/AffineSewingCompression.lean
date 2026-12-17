module

public import JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.Coherence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Smooth compression of actual affine sewing scales with exact recovery. -/

public noncomputable section

open Function Set
open scoped ContDiff

namespace JainFirst.NativeInterface.V2

/-- Multiply the physical scale by `a` and express it in the actual sewing coordinate. -/
def compressAffineSewingCoordinate (a t : ℝ) : ℝ := -Real.log (1 - a + a * Real.exp (-t))

/-- Recover the original coordinate on the image of the compression. -/
def recoverAffineSewingCoordinate (a t : ℝ) : ℝ := -Real.log ((Real.exp (-t) - (1 - a)) / a)

private theorem compressBase_pos {a : ℝ} (ha : a ∈ Ioo 0 1) (t : ℝ) :
    0 < 1 - a + a * Real.exp (-t) :=
  add_pos (sub_pos.mpr ha.2) (mul_pos ha.1 (Real.exp_pos _))

theorem exp_neg_compressAffineSewingCoordinate {a : ℝ} (ha : a ∈ Ioo 0 1) (t : ℝ) :
    Real.exp (-compressAffineSewingCoordinate a t) = 1 - a + a * Real.exp (-t) := by
  rw [compressAffineSewingCoordinate, neg_neg, Real.exp_log (compressBase_pos ha t)]

theorem oneNodeScale_compressAffineSewingCoordinate {a : ℝ} (ha : a ∈ Ioo 0 1) (t : ℝ) :
    oneNodeScale (compressAffineSewingCoordinate a t) = a * oneNodeScale t := by
  unfold oneNodeScale
  rw [exp_neg_compressAffineSewingCoordinate ha t]
  ring

@[simp] theorem compressAffineSewingCoordinate_zero (a : ℝ) : compressAffineSewingCoordinate a 0 = 0 := by
  rw [compressAffineSewingCoordinate, neg_zero, Real.exp_zero, mul_one, sub_add_cancel, Real.log_one, neg_zero]

theorem compressAffineSewingCoordinate_pos {a t : ℝ} (ha : a ∈ Ioo 0 1) (ht : 0 < t) :
    0 < compressAffineSewingCoordinate a t := by
  have hE := mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)) ha.1
  exact neg_pos.mpr (Real.log_neg (compressBase_pos ha t) (by linarith))

theorem recover_compressAffineSewingCoordinate {a : ℝ} (ha : a ∈ Ioo 0 1) (t : ℝ) :
    recoverAffineSewingCoordinate a (compressAffineSewingCoordinate a t) = t := by
  rw [recoverAffineSewingCoordinate, exp_neg_compressAffineSewingCoordinate ha t, add_sub_cancel_left,
    mul_div_cancel_left₀ _ ha.1.ne', Real.log_exp, neg_neg]

theorem compress_recoverAffineSewingCoordinate {a t : ℝ} (ha : a ∈ Ioo 0 1) (ht : 1 - a < Real.exp (-t)) :
    compressAffineSewingCoordinate a (recoverAffineSewingCoordinate a t) = t := by
  have hR : 0 < (Real.exp (-t) - (1 - a)) / a := div_pos (sub_pos.mpr ht) ha.1
  rw [compressAffineSewingCoordinate, recoverAffineSewingCoordinate, neg_neg, Real.exp_log hR,
    mul_div_cancel₀ _ ha.1.ne', add_sub_cancel, Real.log_exp, neg_neg]

theorem recoverAffineSewingCoordinate_pos {a t : ℝ} (ha : a ∈ Ioo 0 1)
    (ht : 0 < t) (hR : 1 - a < Real.exp (-t)) : 0 < recoverAffineSewingCoordinate a t := by
  apply neg_pos.mpr
  refine Real.log_neg (div_pos (sub_pos.mpr hR) ha.1) ((div_lt_one ha.1).mpr ?_)
  linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]

theorem compressAffineSewingCoordinate_joint_contDiffAt {q : ℝ × ℝ} (hq : q.1 ∈ Ioo 0 1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ compressAffineSewingCoordinate q.1 q.2) q := by
  have hF : ContDiff ℝ ∞ (fun u : ℝ × ℝ ↦ 1 - u.1 + u.1 * Real.exp (-u.2)) :=
    (contDiff_const.sub contDiff_fst).add (contDiff_fst.mul (Real.contDiff_exp.comp contDiff_snd.neg))
  exact (hF.contDiffAt.log (compressBase_pos hq q.2).ne').neg

theorem compressAffineSewingCoordinate_contDiff {a : ℝ} (ha : a ∈ Ioo 0 1) :
    ContDiff ℝ ∞ (compressAffineSewingCoordinate a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  exact (compressAffineSewingCoordinate_joint_contDiffAt (q := (a,t)) ha).comp t
    (contDiffAt_const.prodMk contDiffAt_id)

theorem recoverAffineSewingCoordinate_contDiffAt {a t : ℝ} (ha : a ∈ Ioo 0 1) (hR : 1 - a < Real.exp (-t)) :
    ContDiffAt ℝ ∞ (recoverAffineSewingCoordinate a) t := by
  have hF : ContDiff ℝ ∞ (fun u : ℝ ↦ (Real.exp (-u) - (1 - a)) / a) :=
    ((Real.contDiff_exp.comp contDiff_id.neg).sub contDiff_const).div_const a
  exact (hF.contDiffAt.log (div_pos (sub_pos.mpr hR) ha.1).ne').neg

variable {n b : ℕ}

/-- The body coordinates stay fixed under compression of the sewing coordinates. -/
def compressAffineSewingParameters (a : Fin n → ℝ) (p : SewingParameters n b) : SewingParameters n b :=
  (fun i ↦ compressAffineSewingCoordinate (a i) (p.1 i), p.2)

def recoverAffineSewingParameters (a : Fin n → ℝ) (p : SewingParameters n b) : SewingParameters n b :=
  (fun i ↦ recoverAffineSewingCoordinate (a i) (p.1 i), p.2)

/-- The exact positive image of the compressed sewing coordinates. -/
def compressedAffinePositiveRange (a : Fin n → ℝ) (b : ℕ) : Set (SewingParameters n b) :=
  {p | SewingPositive p ∧ ∀ i, 1 - a i < Real.exp (-(p.1 i))}

theorem compressedAffinePositiveRange_open (a : Fin n → ℝ) (b : ℕ) :
    IsOpen (compressedAffinePositiveRange a b) := by
  have hE : compressedAffinePositiveRange a b =
      ⋂ i : Fin n, {p : SewingParameters n b | 0 < p.1 i ∧ 1 - a i < Real.exp (-(p.1 i))} := by
    ext p
    simpa only [compressedAffinePositiveRange, SewingPositive, mem_ofPred_eq, mem_iInter] using
      (forall_and : (∀ i : Fin n, 0 < p.1 i ∧ 1 - a i < Real.exp (-(p.1 i))) ↔ _ ∧ _).symm
  rw [hE]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have hC : Continuous (fun p : SewingParameters n b ↦ p.1 i) := (continuous_apply i).comp continuous_fst
  exact (isOpen_lt continuous_const hC).inter (isOpen_lt continuous_const (Real.continuous_exp.comp hC.neg))

theorem compressAffineSewingParameters_mapsTo (a : Fin n → ℝ) (ha : ∀ i, a i ∈ Ioo 0 1) :
    MapsTo (compressAffineSewingParameters a) {p : SewingParameters n b | SewingPositive p}
      (compressedAffinePositiveRange a b) := by
  intro p hp
  refine ⟨fun i ↦ compressAffineSewingCoordinate_pos (ha i) (hp i), fun i ↦ ?_⟩
  change 1 - a i < Real.exp (-compressAffineSewingCoordinate (a i) (p.1 i))
  rw [exp_neg_compressAffineSewingCoordinate (ha i)]
  exact lt_add_of_pos_right _ (mul_pos (ha i).1 (Real.exp_pos _))

theorem recoverAffineSewingParameters_mapsTo (a : Fin n → ℝ) (ha : ∀ i, a i ∈ Ioo 0 1) :
    MapsTo (recoverAffineSewingParameters a) (compressedAffinePositiveRange a b)
      {p : SewingParameters n b | SewingPositive p} := by
  intro p hp i
  exact recoverAffineSewingCoordinate_pos (ha i) (hp.1 i) (hp.2 i)

theorem recover_compressAffineSewingParameters (a : Fin n → ℝ) (ha : ∀ i, a i ∈ Ioo 0 1)
    (p : SewingParameters n b) : recoverAffineSewingParameters a (compressAffineSewingParameters a p) = p := by
  exact Prod.ext (funext fun i ↦ recover_compressAffineSewingCoordinate (ha i) (p.1 i)) rfl

theorem compress_recoverAffineSewingParameters (a : Fin n → ℝ) (ha : ∀ i, a i ∈ Ioo 0 1)
    {p : SewingParameters n b} (hp : p ∈ compressedAffinePositiveRange a b) :
    compressAffineSewingParameters a (recoverAffineSewingParameters a p) = p := by
  exact Prod.ext (funext fun i ↦ compress_recoverAffineSewingCoordinate (ha i) (hp.2 i)) rfl

theorem compressAffineSewingParameters_contDiff (a : Fin n → ℝ) (ha : ∀ i, a i ∈ Ioo 0 1) :
    ContDiff ℝ ∞ (compressAffineSewingParameters a : SewingParameters n b → SewingParameters n b) := by
  unfold compressAffineSewingParameters
  exact (contDiff_pi.mpr fun i ↦ (compressAffineSewingCoordinate_contDiff (ha i)).comp
    ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).comp contDiff_fst)).prodMk contDiff_snd

theorem recoverAffineSewingParameters_contDiffOn (a : Fin n → ℝ) (ha : ∀ i, a i ∈ Ioo 0 1) :
    ContDiffOn ℝ ∞ (recoverAffineSewingParameters a) (compressedAffinePositiveRange a b) := by
  intro p hp
  have hS : ContDiffAt ℝ ∞ (fun q : SewingParameters n b ↦ fun i ↦ recoverAffineSewingCoordinate (a i) (q.1 i)) p := by
    apply contDiffAt_pi.mpr
    intro i
    have hi : ContDiffAt ℝ ∞ (fun q : SewingParameters n b ↦ q.1 i) p :=
      ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).comp contDiff_fst).contDiffAt
    have hR : ContDiffAt ℝ ∞ (recoverAffineSewingCoordinate (a i)) (p.1 i) :=
      recoverAffineSewingCoordinate_contDiffAt (ha i) (hp.2 i)
    change ContDiffAt ℝ ∞ ((recoverAffineSewingCoordinate (a i)) ∘ (fun q : SewingParameters n b ↦ q.1 i)) p
    exact hR.comp p hi
  exact (hS.prodMk contDiffAt_snd).contDiffWithinAt

end JainFirst.NativeInterface.V2
