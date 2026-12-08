module

public import JainFirst.Unconditional.DiscNonlinear.Scale
public import JainFirst.Native.NativeDiscFacePreglueCutoff

/-!
# Fixed-scale bounds for the exact conformal field of a disc-face chart

The positive lower bound depends on the fixed positive insertion scale.
It does not assert a uniform comparison with the unscaled strip near zero scale.
-/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open JainFirst.NativeDiscFacePreglue

set_option autoImplicit false

/-- The factor is applied at the original attaching side and node. -/
def faceSourceFactor (upper : Bool) (node ε : ℝ) (z : ℝ × ℝ) : ℝ :=
  scaleFactor ε (sideCoordinate upper node z)

theorem faceSourceFactor_bounds (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (z : ℝ × ℝ) :
    ε / (1 + ε) ≤ faceSourceFactor upper node ε z ∧ faceSourceFactor upper node ε z ≤ 1 := by
  let ζ := sideCoordinate upper node z
  have hr := le_radialRadius ε ζ
  have h₀ : 0 < 1 + ε := by linarith
  have h₁ : 0 < 1 + radialRadius ε ζ := by linarith
  have hcut : insertionCutoff ζ / (1 + radialRadius ε ζ) ≤ 1 / (1 + ε) := by
    apply (div_le_div_iff₀ h₁ h₀).2
    exact (mul_le_mul_of_nonneg_right (insertionCutoff_le_one ζ) h₀.le).trans (by linarith)
  refine ⟨?_, scaleFactor_le_one ε ζ⟩
  have he : ε / (1 + ε) = 1 - 1 / (1 + ε) := by
    field_simp [h₀.ne']; ring
  change ε / (1 + ε) ≤ 1 - insertionCutoff ζ / (1 + radialRadius ε ζ)
  rw [he]
  exact sub_le_sub_left hcut _

theorem faceSourceFactor_pos (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (z : ℝ × ℝ) : 0 < faceSourceFactor upper node ε z :=
  scaleFactor_pos hε (sideCoordinate upper node z)

theorem faceSourceFactor_smooth (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (faceSourceFactor upper node ε) :=
  (contDiff_scaleFactor hε).comp (sideCoordinate_contDiff upper node)

theorem faceSourceFactor_eq_one_of_far (upper : Bool) (node ε : ℝ)
    {z : ℝ × ℝ} (hz : 1 / 4 ≤ |z.1 - node|) :
    faceSourceFactor upper node ε z = 1 :=
  scaleFactor_eq_one (hz.trans (abs_longitudinal_le_norm_sideCoordinate upper node z)) ε

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.faceSourceFactor_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.faceSourceFactor_bounds
