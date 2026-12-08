module

public import JainFirst.Unconditional.ContinuationLevelClass.InteriorClippedRadius
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorNativeCircleCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue

/-! The compact-source pinching radius reads the identical original
finite physical clock under its support. Both true original ends and
both literal side edges lie past it. No comparison maps or new clocks
are chosen. -/

@[expose] public noncomputable section

open Complex Set Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local notation "CI" => ChordInterval

/-- Distance from the literal original real-coordinate centre. -/
def interiorPhysicalRadius (x y : ℝ) (z : ℝ × ℝ) : ℝ :=
  ‖(↑(z.1-x):ℂ)+(↑(z.2-y):ℂ)*Complex.I‖

theorem interiorPhysicalRadius_eq_nativeCircleRead (x y : ℝ) (z : ℝ × ℝ) :
    interiorPhysicalRadius x y z = ‖nativeCircleRead x y 1 z‖ := by
  simp [interiorPhysicalRadius,nativeCircleRead]

theorem abs_first_le_interiorPhysicalRadius (x y : ℝ) (z : ℝ × ℝ) :
    |z.1-x| ≤ interiorPhysicalRadius x y z := by
  rw [interiorPhysicalRadius_eq_nativeCircleRead]
  simpa only [nativeCircleRead_re,div_one] using Complex.abs_re_le_norm (nativeCircleRead x y 1 z)

theorem abs_second_le_interiorPhysicalRadius (x y : ℝ) (z : ℝ × ℝ) :
    |z.2-y| ≤ interiorPhysicalRadius x y z := by
  rw [interiorPhysicalRadius_eq_nativeCircleRead]
  simpa only [nativeCircleRead_im,div_one] using Complex.abs_im_le_norm (nativeCircleRead x y 1 z)

theorem interiorSurgeryRadius_eq_nativeCircleRead (A B x y : ℝ) (q : CI × CI) :
    interiorSurgeryRadius A B x y q =
      ‖nativeCircleRead x y 1 (interiorSurgeryClippedLength A B q.1,(q.2:ℝ))‖ := by
  simp [interiorSurgeryRadius,nativeCircleRead]

theorem interiorSurgeryRadius_at_original_physical_clock {A B : ℝ} (x y : ℝ)
    (z : ℝ × ℝ) (hz₁ : z.1 ∈ Icc A B) (hz₂ : z.2 ∈ Icc (0:ℝ) 1) :
    interiorSurgeryRadius A B x y (stripParameter z.1,chordParameter z.2) =
      ‖nativeCircleRead x y 1 z‖ := by
  rw [interiorSurgeryRadius_eq_nativeCircleRead,
    interiorSurgeryClippedLength_stripParameter,min_eq_right hz₁.2,max_eq_right hz₁.1]
  rw [show (chordParameter z.2).val = z.2 from
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz₂)]

theorem interiorSurgeryRadius_exact_original_inverse {A B x y d : ℝ}
    (h₀ : A < x-d) (h₁ : x+d < B) (hd : 0 ≤ d) (q : CI × CI)
    (hq : interiorSurgeryRadius A B x y q ≤ d) :
    (stripParameter (interiorSurgeryClippedLength A B q.1),chordParameter (q.2:ℝ)) = q := by
  have hAB : A ≤ B := by linarith
  rw [interiorSurgeryRadius_eq_nativeCircleRead] at hq
  have hX := Complex.abs_re_le_norm (nativeCircleRead x y 1
    (interiorSurgeryClippedLength A B q.1,(q.2:ℝ)))
  rw [nativeCircleRead_re,div_one] at hX
  have hR := abs_le.1 (hX.trans hq)
  exact Prod.ext (interiorSurgeryClippedLength_actual A B hAB q.1
    ⟨by linarith [hR.1],by linarith [hR.2]⟩)
    (projIcc_of_mem zero_le_one q.2.property)

theorem interiorSurgeryRadius_side_clearances {A B x y d : ℝ}
    (h₀ : d ≤ y) (h₁ : d ≤ 1-y) (s : CI) :
    d ≤ interiorSurgeryRadius A B x y (s,0) ∧
      d ≤ interiorSurgeryRadius A B x y (s,1) := by
  constructor
  · rw [interiorSurgeryRadius_eq_nativeCircleRead]
    have h := Complex.abs_im_le_norm (nativeCircleRead x y 1
      (interiorSurgeryClippedLength A B s,(0:ℝ)))
    rw [nativeCircleRead_im,div_one,zero_sub,abs_neg] at h
    exact h₀.trans ((le_abs_self y).trans h)
  · rw [interiorSurgeryRadius_eq_nativeCircleRead]
    have h := Complex.abs_im_le_norm (nativeCircleRead x y 1
      (interiorSurgeryClippedLength A B s,(1:ℝ)))
    rw [nativeCircleRead_im,div_one] at h
    exact h₁.trans ((le_abs_self (1-y)).trans h)

theorem interiorSurgeryRadius_end_clearances {A B x y d : ℝ}
    (h₀ : A < x-d) (h₁ : x+d < B) (hd : 0 ≤ d) (t : CI) :
    d ≤ interiorSurgeryRadius A B x y (0,t) ∧
      d ≤ interiorSurgeryRadius A B x y (1,t) := by
  have hAB : A ≤ B := by linarith
  constructor
  · rw [interiorSurgeryRadius_eq_nativeCircleRead,
      show (0:CI) = chordStart from rfl,interiorSurgeryClippedLength_start,
      ← interiorPhysicalRadius_eq_nativeCircleRead]
    have hA : d ≤ -(A-x) := by linarith
    exact hA.trans ((neg_le_abs (A-x)).trans
      (abs_first_le_interiorPhysicalRadius x y (A,(t:ℝ))))
  · rw [interiorSurgeryRadius_eq_nativeCircleRead,
      show (1:CI) = chordFinish from rfl,interiorSurgeryClippedLength_finish _ _ hAB,
      ← interiorPhysicalRadius_eq_nativeCircleRead]
    have hB : d ≤ B-x := by linarith
    exact hB.trans ((le_abs_self (B-x)).trans
      (abs_first_le_interiorPhysicalRadius x y (B,(t:ℝ))))

/-- The whole outer pieces, not only their endpoints, lie outside
the original physical cap support. -/
theorem interiorSurgeryRadius_full_exterior_clearance {A B x y d : ℝ}
    (h₀ : A < x-d) (h₁ : x+d < B) (hd : 0 ≤ d) (s t : CI)
    (h : s ≤ stripParameter A ∨ stripParameter B ≤ s) :
    d ≤ interiorSurgeryRadius A B x y (s,t) := by
  have hAB : A ≤ B := by linarith
  have hMono : StrictMono stripParameterHomeomorph := by
    refine stripParameterHomeomorph.continuous.strictMono_of_inj_boundedOrder ?_
      stripParameterHomeomorph.injective
    rw [stripParameterHomeomorph_bot,stripParameterHomeomorph_top]
    exact zero_le_one
  let q := stripParameterHomeomorph.symm s
  have hq : stripParameterHomeomorph q = s := stripParameterHomeomorph.apply_symm_apply s
  rcases h with h|h
  · have hqA : q ≤ (A:EReal) := hMono.le_iff_le.mp (by
      simpa only [hq,stripParameterHomeomorph_coe] using h)
    have hClip : interiorSurgeryClippedLength A B s = A := by
      change (max (A:EReal) (min (B:EReal) q)).toReal = A
      rw [max_eq_left ((min_le_right _ _).trans hqA),EReal.toReal_coe]
    rw [interiorSurgeryRadius_eq_nativeCircleRead,hClip,← interiorPhysicalRadius_eq_nativeCircleRead]
    exact (by linarith : d ≤ -(A-x)).trans
      ((neg_le_abs (A-x)).trans (abs_first_le_interiorPhysicalRadius x y (A,(t:ℝ))))
  · have hBq : (B:EReal) ≤ q := hMono.le_iff_le.mp (by
      simpa only [hq,stripParameterHomeomorph_coe] using h)
    have hClip : interiorSurgeryClippedLength A B s = B := by
      change (max (A:EReal) (min (B:EReal) q)).toReal = B
      rw [min_eq_left hBq,max_eq_right (EReal.coe_le_coe_iff.2 hAB),EReal.toReal_coe]
    rw [interiorSurgeryRadius_eq_nativeCircleRead,hClip,← interiorPhysicalRadius_eq_nativeCircleRead]
    exact (by linarith : d ≤ B-x).trans
      ((le_abs_self (B-x)).trans (abs_first_le_interiorPhysicalRadius x y (B,(t:ℝ))))

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.interiorSurgeryRadius_at_original_physical_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.interiorSurgeryRadius_at_original_physical_clock

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.interiorSurgeryRadius_exact_original_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.interiorSurgeryRadius_exact_original_inverse

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.interiorSurgeryRadius_side_clearances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.interiorSurgeryRadius_side_clearances

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.interiorSurgeryRadius_end_clearances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.interiorSurgeryRadius_end_clearances

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.interiorSurgeryRadius_full_exterior_clearance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.interiorSurgeryRadius_full_exterior_clearance
