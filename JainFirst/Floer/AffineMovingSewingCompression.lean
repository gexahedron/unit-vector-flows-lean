module

public import JainFirst.Floer.AffineSewingCompression
import all JainFirst.Floer.AffineSewingCompression
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! Signed smooth reparametrizations of the actual sewing coordinates with moving bodies. -/

public noncomputable section

open Function Set
open scoped ContDiff

namespace JainFirst.NativeInterface.V2

theorem compressAffineSewingCoordinate_strictMono {a : ℝ} (ha : a ∈ Ioo 0 1) :
    StrictMono (compressAffineSewingCoordinate a) := by
  intro s t h
  have hE : Real.exp (-t) < Real.exp (-s) := Real.exp_lt_exp.mpr (neg_lt_neg h)
  exact neg_lt_neg (Real.log_lt_log (compressBase_pos ha t)
    (add_lt_add_right (mul_lt_mul_of_pos_left hE ha.1) _))

theorem compressAffineSewingCoordinate_pos_iff {a t : ℝ} (ha : a ∈ Ioo 0 1) :
    0 < compressAffineSewingCoordinate a t ↔ 0 < t := by
  nth_rw 1 [← compressAffineSewingCoordinate_zero a]
  exact (compressAffineSewingCoordinate_strictMono ha).lt_iff_lt

theorem compressAffineSewingCoordinate_nonneg_iff {a t : ℝ} (ha : a ∈ Ioo 0 1) :
    0 ≤ compressAffineSewingCoordinate a t ↔ 0 ≤ t := by
  nth_rw 1 [← compressAffineSewingCoordinate_zero a]
  exact (compressAffineSewingCoordinate_strictMono ha).le_iff_le

theorem recoverAffineSewingCoordinate_joint_contDiffAt {q : ℝ × ℝ}
    (hq : q.1 ∈ Ioo 0 1) (hr : 1 - q.1 < Real.exp (-q.2)) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ recoverAffineSewingCoordinate q.1 q.2) q := by
  have hF : ContDiffAt ℝ ∞ (fun u : ℝ × ℝ ↦ (Real.exp (-u.2) - (1 - u.1)) / u.1) q := by
    exact (((Real.contDiff_exp.comp contDiff_snd.neg).sub (contDiff_const.sub contDiff_fst)).contDiffAt).fun_div
      contDiffAt_fst hq.1.ne'
  exact (hF.log (div_pos (sub_pos.mpr hr) hq.1).ne').neg

variable {n b : ℕ}

abbrev AffineCompressionFractions (n b : ℕ) := (Fin b → ℝ) → Fin n → ℝ

variable (a : AffineCompressionFractions n b)

def compressMovingAffineSewingParameters (p : SewingParameters n b) : SewingParameters n b :=
  compressAffineSewingParameters (a p.2) p

def recoverMovingAffineSewingParameters (p : SewingParameters n b) : SewingParameters n b :=
  recoverAffineSewingParameters (a p.2) p

/-- The open image in the signed physical parameter space. -/
def signedMovingAffineCompressionRange : Set (SewingParameters n b) :=
  {p | ∀ i, 1 - a p.2 i < Real.exp (-(p.1 i))}

variable (ha : ∀ u i, a u i ∈ Ioo 0 1)
  (hA : ∀ i, ContDiff ℝ ∞ (fun u ↦ a u i))

include hA in
theorem signedMovingAffineCompressionRange_open : IsOpen (signedMovingAffineCompressionRange a) := by
  have hEq : signedMovingAffineCompressionRange a =
      ⋂ i, {p : SewingParameters n b | 1 - a p.2 i < Real.exp (-(p.1 i))} := by
    ext p
    simp only [signedMovingAffineCompressionRange, mem_ofPred_eq, mem_iInter]
  rw [hEq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have hL : Continuous (fun p : SewingParameters n b ↦ 1 - a p.2 i) :=
    continuous_const.sub ((hA i).continuous.comp continuous_snd)
  have hR : Continuous (fun p : SewingParameters n b ↦ Real.exp (-(p.1 i))) :=
    Real.continuous_exp.comp (((continuous_apply i).comp continuous_fst).neg)
  exact isOpen_lt hL hR

include ha in
theorem compressMovingAffineSewingParameters_mem_range (p : SewingParameters n b) :
    compressMovingAffineSewingParameters a p ∈ signedMovingAffineCompressionRange a := by
  intro i
  change 1 - a p.2 i < Real.exp (-compressAffineSewingCoordinate (a p.2 i) (p.1 i))
  rw [exp_neg_compressAffineSewingCoordinate (ha p.2 i)]
  exact lt_add_of_pos_right _ (mul_pos (ha p.2 i).1 (Real.exp_pos _))

include ha in
theorem compressMovingAffineSewingParameters_zero_iff (p : SewingParameters n b) (i : Fin n) :
    (compressMovingAffineSewingParameters a p).1 i = 0 ↔ p.1 i = 0 := by
  change compressAffineSewingCoordinate (a p.2 i) (p.1 i) = 0 ↔ _
  nth_rw 1 [← compressAffineSewingCoordinate_zero (a p.2 i)]
  exact (compressAffineSewingCoordinate_strictMono (ha p.2 i)).injective.eq_iff

include ha in
theorem compressMovingAffineSewingParameters_pos_iff (p : SewingParameters n b) (i : Fin n) :
    0 < (compressMovingAffineSewingParameters a p).1 i ↔ 0 < p.1 i :=
  compressAffineSewingCoordinate_pos_iff (ha p.2 i)

include ha in
theorem compressMovingAffineSewingParameters_nonneg_iff (p : SewingParameters n b) (i : Fin n) :
    0 ≤ (compressMovingAffineSewingParameters a p).1 i ↔ 0 ≤ p.1 i :=
  compressAffineSewingCoordinate_nonneg_iff (ha p.2 i)

include ha in
theorem recover_compressMovingAffineSewingParameters (p : SewingParameters n b) :
    recoverMovingAffineSewingParameters a (compressMovingAffineSewingParameters a p) = p := by
  exact recover_compressAffineSewingParameters (a p.2) (ha p.2) p

include ha in
theorem compress_recoverMovingAffineSewingParameters {p : SewingParameters n b}
    (hp : p ∈ signedMovingAffineCompressionRange a) :
    compressMovingAffineSewingParameters a (recoverMovingAffineSewingParameters a p) = p := by
  exact Prod.ext (funext fun i ↦ compress_recoverAffineSewingCoordinate (ha p.2 i) (hp i)) rfl

include hA in
private theorem fractionAndCoordinate_contDiff (i : Fin n) :
    ContDiff ℝ ∞ (fun p : SewingParameters n b ↦ (a p.2 i,p.1 i)) :=
  ((hA i).comp contDiff_snd).prodMk ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).comp contDiff_fst)

include ha hA in
theorem compressMovingAffineSewingParameters_contDiff :
    ContDiff ℝ ∞ (compressMovingAffineSewingParameters a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have h : ContDiffAt ℝ ∞ (fun q : SewingParameters n b ↦
      fun i ↦ compressAffineSewingCoordinate (a q.2 i) (q.1 i)) p := by
    apply contDiffAt_pi.mpr
    intro i
    change ContDiffAt ℝ ∞ ((fun q : ℝ × ℝ ↦ compressAffineSewingCoordinate q.1 q.2) ∘
      (fun q : SewingParameters n b ↦ (a q.2 i,q.1 i))) p
    exact (compressAffineSewingCoordinate_joint_contDiffAt (q := (a p.2 i,p.1 i)) (ha p.2 i)).comp
      p (fractionAndCoordinate_contDiff a hA i).contDiffAt
  exact h.prodMk contDiffAt_snd

include ha hA in
theorem recoverMovingAffineSewingParameters_contDiffOn :
    ContDiffOn ℝ ∞ (recoverMovingAffineSewingParameters a) (signedMovingAffineCompressionRange a) := by
  intro p hp
  have h : ContDiffAt ℝ ∞ (fun q : SewingParameters n b ↦
      fun i ↦ recoverAffineSewingCoordinate (a q.2 i) (q.1 i)) p := by
    apply contDiffAt_pi.mpr
    intro i
    change ContDiffAt ℝ ∞ ((fun q : ℝ × ℝ ↦ recoverAffineSewingCoordinate q.1 q.2) ∘
      (fun q : SewingParameters n b ↦ (a q.2 i,q.1 i))) p
    exact (recoverAffineSewingCoordinate_joint_contDiffAt (q := (a p.2 i,p.1 i)) (ha p.2 i) (hp i)).comp
      p (fractionAndCoordinate_contDiff a hA i).contDiffAt
  exact (h.prodMk contDiffAt_snd).contDiffWithinAt

/-- The actual signed compression and recovery form a homeomorphism between
the full source and an open image, with the smoothness above. -/
def movingAffineCompressionPartialHomeomorph :
    OpenPartialHomeomorph (SewingParameters n b) (SewingParameters n b) where
  toFun := compressMovingAffineSewingParameters a
  invFun := recoverMovingAffineSewingParameters a
  source := univ
  target := signedMovingAffineCompressionRange a
  map_source' p _ := compressMovingAffineSewingParameters_mem_range a ha p
  map_target' _ _ := mem_univ _
  left_inv' p _ := recover_compressMovingAffineSewingParameters a ha p
  right_inv' _ hp := compress_recoverMovingAffineSewingParameters a ha hp
  open_source := isOpen_univ
  open_target := signedMovingAffineCompressionRange_open a hA
  continuousOn_toFun := (compressMovingAffineSewingParameters_contDiff a ha hA).continuous.continuousOn
  continuousOn_invFun := (recoverMovingAffineSewingParameters_contDiffOn a ha hA).continuousOn

end JainFirst.NativeInterface.V2
