module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryUnaryFamily
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinaryUnaryFamily

/-! Ordinary broken-boundary analysis starts with these three actual
unbroken arms. The interior phases are only the positive lengths of the
specified time-independent gradient flow. The beads are the same actual
two-marked orbits used by the ordinary unary differential. -/

public noncomputable section

open Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryBinary

open MorseCarriers
open OrdinaryUnary (Bead)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Λ" => IntegralTrineRelativeSecondHomology

/-- A positive-time string from the centre to an actual input half-ray. -/
inductive InputArm (J : SmoothAlmostComplexStructure triangleModel TrineProduct)
    (d : ProjectiveDiffeomorph) (i : Fin 4) : TrineLevel → Type where
  | bare {q : TrineLevel} (ray : ForwardEdge (cupInputField d) q (cupInputPoint d i)) :
      InputArm J d i q
  | step {q : TrineLevel} (b : Bead J) (duration : Ioi (0 : ℝ))
      (attach : (cupInputField_adapted d).flow duration.val q = b.eval 0)
      (rest : InputArm J d i (b.eval 1)) : InputArm J d i q

/-- A positive-time string from an actual output half-ray to the centre.
The constructors read its beads outward from the centre. -/
inductive OutputArm (J : SmoothAlmostComplexStructure triangleModel TrineProduct)
    (d : ProjectiveDiffeomorph) (z : Fin 4) : TrineLevel → Type where
  | bare {q : TrineLevel} (ray : BackwardEdge (cupInputField d) q (cupInputPoint d z)) :
      OutputArm J d z q
  | step {q : TrineLevel} (b : Bead J) (duration : Ioi (0 : ℝ))
      (attach : (cupInputField_adapted d).flow duration.val (b.eval 1) = q)
      (rest : OutputArm J d z (b.eval 0)) : OutputArm J d z q

variable {J : SmoothAlmostComplexStructure triangleModel TrineProduct} {d : ProjectiveDiffeomorph}
  {i : Fin 4} {q : TrineLevel}

private theorem bead_two_le_maslov (hJ : trineProductForm.Tames J) (u : Bead J) :
    2 ≤ trineRelativeMaslov u.relClass := by
  rw [← u.representative.class_eq]
  exact triangleDisc_two_le_maslov hJ _ u.representative_nonconstant

namespace InputArm

@[expose] def beadCount : {q : TrineLevel} → InputArm J d i q → ℕ
  | _, .bare _ => 0
  | _, .step _ _ _ rest => rest.beadCount + 1

@[expose] def relClass : {q : TrineLevel} → InputArm J d i q → Λ
  | _, .bare _ => 0
  | _, .step b _ _ rest => b.relClass + rest.relClass

theorem two_mul_beadCount_le_maslov (hJ : trineProductForm.Tames J) (u : InputArm J d i q) :
    2 * (u.beadCount : ℤ) ≤ trineRelativeMaslov u.relClass := by
  induction u with
  | bare _ => simp [beadCount, relClass]
  | step b t h r ih =>
    have hb := bead_two_le_maslov hJ b
    rw [relClass, map_add, beadCount, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact (add_le_add ih hb).trans_eq (add_comm _ _)

def bareEdge (u : InputArm J d i q) (h : u.beadCount = 0) :
    ForwardEdge (cupInputField d) q (cupInputPoint d i) := by
  cases u with
  | bare ray => exact ray
  | step b t ht r => simp [beadCount] at h

theorem eq_bare (u : InputArm J d i q) (h : u.beadCount = 0) : u = .bare (u.bareEdge h) := by
  cases u with
  | bare ray => rfl
  | step b t ht r => simp [beadCount] at h

end InputArm

namespace OutputArm

@[expose] def beadCount : {q : TrineLevel} → OutputArm J d i q → ℕ
  | _, .bare _ => 0
  | _, .step _ _ _ rest => rest.beadCount + 1

@[expose] def relClass : {q : TrineLevel} → OutputArm J d i q → Λ
  | _, .bare _ => 0
  | _, .step b _ _ rest => b.relClass + rest.relClass

theorem two_mul_beadCount_le_maslov (hJ : trineProductForm.Tames J) (u : OutputArm J d i q) :
    2 * (u.beadCount : ℤ) ≤ trineRelativeMaslov u.relClass := by
  induction u with
  | bare _ => simp [beadCount, relClass]
  | step b t h r ih =>
    have hb := bead_two_le_maslov hJ b
    rw [relClass, map_add, beadCount, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact (add_le_add ih hb).trans_eq (add_comm _ _)

def bareEdge (u : OutputArm J d i q) (h : u.beadCount = 0) :
    BackwardEdge (cupInputField d) q (cupInputPoint d i) := by
  cases u with
  | bare ray => exact ray
  | step b t ht r => simp [beadCount] at h

theorem eq_bare (u : OutputArm J d i q) (h : u.beadCount = 0) : u = .bare (u.bareEdge h) := by
  cases u with
  | bare ray => rfl
  | step b t ht r => simp [beadCount] at h

end OutputArm

end JainFirst.PaperFaithful.Pearl2.OrdinaryBinary
