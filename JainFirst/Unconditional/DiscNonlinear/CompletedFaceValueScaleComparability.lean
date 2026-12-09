module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceValueScaleScalar
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceConformalBounds

/-! A uniformly comparable local physical radius for the exact
retained disc conformal factor, in either signed boundary orientation. -/

@[expose] public noncomputable section

open Metric Set

namespace JainFirst.Unconditional.DiscNonlinear

open TrineFace JainFirst.NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)

theorem faceSideCoordinate_abs_sub_le (side : Bool) (node : ℝ) (p q : Point) :
    ‖sideCoordinate side node p - sideCoordinate side node q‖ ≤ 2*‖p-q‖ := by
  have h : sideCoordinate side node p - sideCoordinate side node q = sideLinear side (p-q) := by
    rw [sideCoordinate_eq_add side node p,sideCoordinate_eq_add side node q,map_sub]
    abel
  rw [h]
  exact ((sideLinear side).le_opNorm (p-q)).trans
    (mul_le_mul_of_nonneg_right (norm_sideLinear_le side) (norm_nonneg _))

theorem exists_faceSourceFactor_uniform_abs_sub_le :
    ∃ L ≥ (0:ℝ), ∀ (side : Bool) (node ε : ℝ) (p q : Point),
      |faceSourceFactor side node ε p-faceSourceFactor side node ε q| ≤ L*‖p-q‖ := by
  obtain ⟨L,hL,hBound⟩ := exists_faceScaleFactor_uniform_abs_sub_le
  refine ⟨2*L,by positivity,?_⟩
  intro side node ε p q
  calc
    |faceSourceFactor side node ε p-faceSourceFactor side node ε q| ≤
        L*‖sideCoordinate side node p-sideCoordinate side node q‖ :=
      hBound ε _ _
    _ ≤ L*(2*‖p-q‖) := mul_le_mul_of_nonneg_left (faceSideCoordinate_abs_sub_le side node p q) hL
    _ = (2*L)*‖p-q‖ := by ring

/-- The dilation radius is always a fixed multiple of the actual
isotropic conformal source factor; on its closed physical ball both
the derivative and measure comparisons have the same uniform bounds. -/
theorem exists_faceSourceFactor_physical_box_comparison :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧
      ∀ (side : Bool) (node ε : ℝ) (_hε : 0<ε) (z : Point),
        let a := faceSourceFactor side node ε
        let ρ := c * a z
        0 < ρ ∧ ρ ≤ 1/4 ∧ ∀ w ∈ closedBall z ρ,
          a z/2 ≤ a w ∧ a w ≤ 3*a z/2 ∧ ρ ≤ a w ∧ a w ≤ (3/(2*c))*ρ := by
  obtain ⟨L,hL,hLip⟩ := exists_faceSourceFactor_uniform_abs_sub_le
  let c : ℝ := min (1/4) (1/(2*(L+1)))
  have hDen : 0 < 2*(L+1) := by positivity
  have hc : 0 < c := lt_min (by norm_num) (div_pos zero_lt_one hDen)
  have hc₄ : c ≤ 1/4 := min_le_left _ _
  have hcL : c*(2*(L+1)) ≤ 1 := (le_div_iff₀ hDen).1 (min_le_right _ _)
  have hLc : L*c ≤ 1/2 := by nlinarith [hc.le]
  refine ⟨c,hc,hc₄,?_⟩
  intro side node ε hε z
  let a := faceSourceFactor side node ε
  let ρ := c*a z
  have ha : 0 < a z := faceSourceFactor_pos side node hε z
  have ha₁ : a z ≤ 1 := (faceSourceFactor_bounds side node hε z).2
  have hρ₄ : ρ ≤ 1/4 := by
    exact (mul_le_mul_of_nonneg_left ha₁ hc.le).trans (by simpa only [mul_one] using hc₄)
  refine ⟨mul_pos hc ha,hρ₄,?_⟩
  intro w hw
  have hd : ‖w-z‖ ≤ ρ := by simpa only [mem_closedBall,dist_eq_norm] using hw
  have hA : |a w-a z| ≤ a z/2 := by
    calc
      |a w-a z| ≤ L*‖w-z‖ := hLip side node ε w z
      _ ≤ L*ρ := mul_le_mul_of_nonneg_left hd hL
      _ = (L*c)*a z := by dsimp [ρ]; ring
      _ ≤ (1/2)*a z := mul_le_mul_of_nonneg_right hLc ha.le
      _ = a z/2 := by ring
  obtain ⟨hlo,hhi⟩ := abs_le.1 hA
  have hlo' : a z/2 ≤ a w := by linarith
  have hhi' : a w ≤ 3*a z/2 := by linarith
  have hρlo : ρ ≤ a z/2 := by
    calc
      ρ ≤ (1/2)*a z := mul_le_mul_of_nonneg_right (hc₄.trans (by norm_num)) ha.le
      _ = a z/2 := by ring
  refine ⟨hlo',hhi',hρlo.trans hlo',?_⟩
  have he : (3/(2*c))*ρ = 3*a z/2 := by
    dsimp [ρ]
    field_simp [hc.ne']
  exact he.symm ▸ hhi'

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_faceSourceFactor_physical_box_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_faceSourceFactor_physical_box_comparison

end JainFirst.Unconditional.DiscNonlinear
