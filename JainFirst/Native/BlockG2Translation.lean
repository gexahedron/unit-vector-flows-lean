module

public import JainFirst.Native.BlockGPointwise
public import JainFirst.StripCapsHomotopy
public import JainFirst.StripLevelsMatching
import all JainFirst.Native.GluingConstantStrip
import all JainFirst.Floer.Strip

/-!
# Translation coordinates on the actual compactified block strip

Longitudinal translations extend across the two ends of the native square. The
formula below uses homogeneous coordinates on the compactified real line; it is
continuous even at its endpoints. No analytic regularity theorem is an input.
-/

public noncomputable section

open Filter Function Metric Set TauCeti JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private def lengthHorizontal (x : ChordInterval) : ℝ := 2 * x.val - 1

private def lengthVertical (x : ChordInterval) : ℝ :=
  Real.sqrt (1 - lengthHorizontal x ^ 2)

private theorem lengthHorizontal_sq_le (x : ChordInterval) :
    lengthHorizontal x ^ 2 ≤ 1 := by
  dsimp [lengthHorizontal]
  nlinarith [x.property.1, x.property.2]

private theorem lengthVertical_sq (x : ChordInterval) :
    lengthVertical x ^ 2 = 1 - lengthHorizontal x ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr (lengthHorizontal_sq_le x))

private theorem length_norm_pos (a : ℝ) (x : ChordInterval) :
    0 < (lengthHorizontal x + a * lengthVertical x) ^ 2 + lengthVertical x ^ 2 := by
  have hv := lengthVertical_sq x
  by_contra! h
  have hzero : lengthVertical x = 0 := by
    nlinarith [sq_nonneg (lengthHorizontal x + a * lengthVertical x),
      sq_nonneg (lengthVertical x)]
  rw [hzero] at hv h
  nlinarith

/-- The continuous extension of `s ↦ s + a` to the native compactified length interval. -/
def lengthShift (a : ℝ) (x : ChordInterval) : ChordInterval :=
  let p := lengthHorizontal x + a * lengthVertical x
  let q := Real.sqrt (p ^ 2 + lengthVertical x ^ 2)
  have hq : 0 < q := Real.sqrt_pos.mpr (length_norm_pos a x)
  have hp : |p| ≤ q := by
    dsimp [q]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (lengthVertical x)])
  ⟨(1 + p / q) / 2, by
    have hlo : -1 ≤ p / q := (le_div_iff₀ hq).mpr (by linarith [(abs_le.mp hp).1])
    have hhi : p / q ≤ 1 := (div_le_iff₀ hq).mpr (by linarith [(abs_le.mp hp).2])
    constructor <;> linarith⟩

/-- Native translation coordinates depend continuously on both the shift and the point. -/
theorem continuous_lengthShift :
    Continuous (fun p : ℝ × ChordInterval ↦ lengthShift p.1 p.2) := by
  apply Continuous.subtype_mk
  have hp : Continuous (fun p : ℝ × ChordInterval ↦ lengthHorizontal p.2) := by
    dsimp [lengthHorizontal]
    fun_prop
  have hq : Continuous (fun p : ℝ × ChordInterval ↦ lengthVertical p.2) := by
    exact (continuous_const.sub (hp.pow 2)).sqrt
  exact (continuous_const.add ((hp.add (continuous_fst.mul hq)).div
    (((hp.add (continuous_fst.mul hq)).pow 2).add (hq.pow 2)).sqrt
    (fun p ↦ ne_of_gt (Real.sqrt_pos.mpr (length_norm_pos p.1 p.2))))).div_const 2

/-- Translation fixes the output endpoint of the actual compactified strip. -/
@[simp] theorem lengthShift_start (a : ℝ) : lengthShift a chordStart = chordStart := by
  apply Subtype.ext
  norm_num [lengthShift, lengthHorizontal, lengthVertical]

/-- Translation fixes the input endpoint of the actual compactified strip. -/
@[simp] theorem lengthShift_finish (a : ℝ) : lengthShift a chordFinish = chordFinish := by
  apply Subtype.ext
  norm_num [lengthShift, lengthHorizontal, lengthVertical]

private theorem lengthHorizontal_stripParameter (s : ℝ) :
    lengthHorizontal (stripParameter s) = s / Real.sqrt (1 + s ^ 2) := by
  dsimp [lengthHorizontal, stripParameter]
  ring

private theorem lengthVertical_stripParameter (s : ℝ) :
    lengthVertical (stripParameter s) = 1 / Real.sqrt (1 + s ^ 2) := by
  have hd : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs := Real.sq_sqrt (show 0 ≤ 1 + s ^ 2 by positivity)
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (sub_nonneg.mpr (lengthHorizontal_sq_le _)),
    lengthHorizontal_stripParameter]
  field_simp
  nlinarith

/-- On the infinite strip, the compactified translation is the literal source translation. -/
@[simp] theorem lengthShift_stripParameter (a s : ℝ) :
    lengthShift a (stripParameter s) = stripParameter (s + a) := by
  apply Subtype.ext
  have hd : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs := Real.sq_sqrt (show 0 ≤ 1 + s ^ 2 by positivity)
  have heq : (s / Real.sqrt (1 + s ^ 2) + a * (1 / Real.sqrt (1 + s ^ 2))) ^ 2 +
      (1 / Real.sqrt (1 + s ^ 2)) ^ 2 =
        (1 + (s + a) ^ 2) / (1 + s ^ 2) := by
    field_simp
    nlinarith
  change (1 + (lengthHorizontal (stripParameter s) +
    a * lengthVertical (stripParameter s)) /
      Real.sqrt ((lengthHorizontal (stripParameter s) +
        a * lengthVertical (stripParameter s)) ^ 2 +
          lengthVertical (stripParameter s) ^ 2)) / 2 = _
  rw [lengthHorizontal_stripParameter, lengthVertical_stripParameter, heq,
    Real.sqrt_div (by positivity : 0 ≤ 1 + (s + a) ^ 2)]
  dsimp [stripParameter]
  field_simp

end JainFirst.Native.BlockG2
