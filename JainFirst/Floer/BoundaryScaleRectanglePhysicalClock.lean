module

public import JainFirst.Floer.BoundaryScaleRectangleAffineRead
public import JainFirst.Floer.BoundaryScaleRectangleCircleHomotopy
public import JainFirst.Floer.NativeStripBoundaryScaleComplement
public import JainFirst.Floer.SignedSquareReparametrization
import all JainFirst.Floer.BoundaryScaleLowerPatchClassExcision
import all JainFirst.Floer.BoundaryScaleRectangleCircleHomotopy
import all JainFirst.Floer.NativeStripBoundaryScaleComplement
import all JainFirst.Floer.NativeStripBoundaryScaleRectangularSeam
import all JainFirst.Floer.SignedSquareHomotopy
import JainFirst.Floer.StripParameterTopology
import all JainFirst.Floer.StripBreakPhysicalCuts
import all JainFirst.Floer.StripClassCore

/-!
# Match the literal physical bubble clock with the compact prism clock

The actual rescaled strip coordinate is nonlinear after compactifying
the whole longitudinal direction. The finite physical rectangle is
precisely the affine cut square precomposed by an explicit endpoint-fixed
longitudinal map. Thus the change of clocks preserves the full class.
-/

public noncomputable section

open CategoryTheory Complex Metric Set TauCeti
open scoped Topology

namespace JainFirst.Floer.V4

open StripCompactness StripPrism

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "CI" => ChordInterval
local notation "SQ" => CI × CI

variable {M O : Type} [TopologicalSpace M]

/-- The actual oriented compact patch, read from its original normalized
real coordinates in the actual strip. -/
def lowerPhysicalRectangle (g : C(SQ,M)) (s a R : ℝ) : C(SQ,M) :=
  g.comp ⟨lowerSeamSquareRead s a ∘ normalizedBoundaryRectangle R,
    (continuous_lowerSeamSquareRead s a).comp (continuous_normalizedBoundaryRectangle R)⟩

/-- Literal pointwise readback of the normalized coordinates. -/
theorem lowerPhysicalRectangle_apply (g : C(SQ,M)) (s a R : ℝ) (p : SQ) :
    lowerPhysicalRectangle g s a R p = g (lowerSeamSquareRead s a (normalizedBoundaryRectangle R p)) := by
  unfold lowerPhysicalRectangle
  rfl

private theorem abs_rectangleBottom_le {R : ℝ} (hR : 0 ≤ R) (x : CI) :
    |rectangleBottom R x| ≤ R := by
  rw [rectangleBottom, abs_mul, abs_of_nonneg hR]
  exact mul_le_of_le_one_right hR (abs_le.2 ⟨by linarith only [x.property.1],
    by linarith only [x.property.2]⟩)

private theorem lowerRectangle_norm_le {R : ℝ} (hR : 0 ≤ R) (p : SQ) :
    ‖normalizedBoundaryRectangle R p‖ ≤ 2*R := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |rectangleBottom R p.1| + |R*(p.2 : ℝ)| ≤ _
  rw [abs_of_nonneg (mul_nonneg hR p.2.property.1)]
  linarith only [abs_rectangleBottom_le hR p.1, mul_le_of_le_one_right hR p.2.property.2]

private theorem normalizedRectangle_artificial_seam {R : ℝ} (hR : 0 < R) :
    (∀ y, normalizedBoundaryRectangle R (0,y) ∈ lowerBoundaryRectSeam R) ∧
    (∀ y, normalizedBoundaryRectangle R (1,y) ∈ lowerBoundaryRectSeam R) ∧
    (∀ x, normalizedBoundaryRectangle R (x,1) ∈ lowerBoundaryRectSeam R) := by
  have hY (y : CI) : R*(y : ℝ) ∈ Icc (0 : ℝ) R :=
    ⟨mul_nonneg hR.le y.property.1, mul_le_of_le_one_right hR.le y.property.2⟩
  have hx₀ : rectangleBottom R 0 = -R := by norm_num [rectangleBottom]
  have hx₁ : rectangleBottom R 1 = R := by norm_num [rectangleBottom]
  refine ⟨fun y ↦ ⟨?_,hY y,Or.inl ?_⟩, fun y ↦ ⟨?_,hY y,Or.inl ?_⟩,
    fun x ↦ ⟨abs_rectangleBottom_le hR.le x,hY 1,Or.inr ?_⟩⟩
  · change |rectangleBottom R 0| ≤ R
    rw [hx₀, abs_neg, abs_of_pos hR]
  · change |rectangleBottom R 0| = R
    rw [hx₀, abs_neg, abs_of_pos hR]
  · change |rectangleBottom R 1| ≤ R
    rw [hx₁, abs_of_pos hR]
  · change |rectangleBottom R 1| = R
    rw [hx₁, abs_of_pos hR]
  · change R*((1 : CI) : ℝ) = R
    simp

private theorem physical_stripX_between (s : ℝ) {a R : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R) (x : CI) :
    stripParameter (s + a*rectangleBottom R x) ∈ Icc (stripParameter (s-a*R)) (stripParameter (s+a*R)) := by
  have hx := abs_le.1 (abs_rectangleBottom_le hR x)
  exact ⟨stripParameter_strictMono.monotone (by
      linarith only [mul_le_mul_of_nonneg_left hx.1 ha]),
    stripParameter_strictMono.monotone (by linarith only [mul_le_mul_of_nonneg_left hx.2 ha])⟩

private theorem physical_strip_cut_lt (s : ℝ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    stripParameter (s-a*R) < stripParameter (s+a*R) :=
  stripParameter_strictMono (by linarith only [mul_pos ha hR])

/-- The compact longitudinal affine clock pulled back by the actual
compactification of the physical real rescaling. -/
private def physicalRectangleClock (s : ℝ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) : C(CI,CI) := by
  let l := stripParameter (s-a*R)
  let b := stripParameter (s+a*R)
  let f (x : CI) := ((stripParameter (s + a*rectangleBottom R x)).val - l.val) / (b.val-l.val)
  have hc : Continuous f := by
    have hf : Continuous (fun x : CI ↦ s + a*rectangleBottom R x) := by unfold rectangleBottom; fun_prop
    exact (((continuous_subtype_val.comp continuous_stripParameter).comp hf).sub continuous_const).div_const _
  have hb : (0 : ℝ) < b.val-l.val := sub_pos.2
    (show l.val < b.val from physical_strip_cut_lt s ha hR)
  have h (x : CI) : f x ∈ Icc (0 : ℝ) 1 := by
    have hx := physical_stripX_between s ha.le hR.le x
    have hxl : l.val ≤ (stripParameter (s + a*rectangleBottom R x)).val := hx.1
    have hxu : (stripParameter (s + a*rectangleBottom R x)).val ≤ b.val := hx.2
    exact ⟨div_nonneg (sub_nonneg.2 hxl) hb.le, (div_le_one hb).2 (sub_le_sub_right hxu _)⟩
  exact ⟨fun x ↦ ⟨f x, h x⟩, hc.subtype_mk h⟩

private theorem physicalRectangleClock_coe (s : ℝ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (x : CI) :
    (physicalRectangleClock s ha hR x : ℝ) =
      ((stripParameter (s+a*rectangleBottom R x)).val - (stripParameter (s-a*R)).val) /
        ((stripParameter (s+a*R)).val-(stripParameter (s-a*R)).val) := rfl

/-- The actual physical rectangle and the literal relative prism
piece differ by only an explicitly constructed reparametrization. -/
theorem patchRectangleClass_eq_lowerPhysicalRectangle (L : O → Set M) (l₀ l₁ : O)
    (g : C(SQ,M)) (s : ℝ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (ht : a*R ≤ 1) :
    let l := stripParameter (s-a*R)
    let b := stripParameter (s+a*R)
    let m := chordParameter (a*R)
    ∀ (hlb : l ≤ b)
      (hp₀ : ∀ x, lowerPatchPrism g l b hlb (x,0) ∈ L l₀)
      (hp₁ : ∀ x, lowerPatchPrism g l b hlb (x,m) ∈ L l₁)
      (h₀ : ∀ x, lowerPhysicalRectangle g s a R (x,0) ∈ L l₀)
      (h₁ : ∀ x, lowerPhysicalRectangle g s a R (x,1) ∈ L l₁),
    patchRectangleClass L l₀ l₁ (lowerPatchPrism g l b hlb) l b 0 m hp₀ hp₁ =
      signedSquareClass L l₀ l₁ (lowerPhysicalRectangle g s a R) h₀ h₁ := by
  let l := stripParameter (s-a*R)
  let b := stripParameter (s+a*R)
  let m := chordParameter (a*R)
  dsimp only
  intro hlb hp₀ hp₁ h₀ h₁
  let F := lowerPatchPrism g l b hlb
  let G := rectangleAffineRead F l b 0 m
  let k := physicalRectangleClock s ha hR
  have hm : (m : ℝ) = a*R :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨mul_nonneg ha.le hR.le,ht⟩)
  have hbd : (b : ℝ) - l ≠ 0 := (sub_pos.2
    (show l.val < b.val from physical_strip_cut_lt s ha hR)).ne'
  have hk₀ : k 0 = 0 := by
    apply Subtype.ext
    rw [physicalRectangleClock_coe, show rectangleBottom R 0 = -R by norm_num [rectangleBottom],
      mul_neg, ← sub_eq_add_neg, sub_self, zero_div, Set.Icc.coe_zero]
  have hk₁ : k 1 = 1 := by
    apply Subtype.ext
    rw [physicalRectangleClock_coe, show rectangleBottom R 1 = R by norm_num [rectangleBottom],
      div_self hbd, Set.Icc.coe_one]
  have hG₀ (x : CI) : G (x,0) ∈ L l₀ := by
    change F (l.val+(b.val-l.val)*(x : ℝ),0+(m.val-0)*((0 : CI) : ℝ)) ∈ L l₀
    simpa only [Set.Icc.coe_zero, mul_zero, add_zero] using hp₀ (l.val+(b.val-l.val)*(x : ℝ))
  have hG₁ (x : CI) : G (x,1) ∈ L l₁ := by
    change F (l.val+(b.val-l.val)*(x : ℝ),0+(m.val-0)*((1 : CI) : ℝ)) ∈ L l₁
    simpa only [Set.Icc.coe_one, mul_one, sub_zero, zero_add] using hp₁ (l.val+(b.val-l.val)*(x : ℝ))
  have hRead : G.comp (squareLengthReparam k) = lowerPhysicalRectangle g s a R := by
    apply ContinuousMap.ext
    intro p
    have hx : l.val+(b.val-l.val)*(k p.1 : ℝ) =
        (stripParameter (s+a*rectangleBottom R p.1)).val := by
      rw [physicalRectangleClock_coe]
      change l.val + (b.val-l.val) * (((stripParameter (s+a*rectangleBottom R p.1)).val-l.val)/(b.val-l.val)) = _
      field_simp [hbd]
      ring
    change F (l.val+(b.val-l.val)*(k p.1 : ℝ),0+(m.val-0)*(p.2 : ℝ)) =
      g (lowerSeamSquareRead s a (⟨rectangleBottom R p.1, R * (p.2 : ℝ)⟩ : ℂ))
    have hX := physical_stripX_between s ha.le hR.le p.1
    rw [hx, lowerPatchPrism_apply, stripPatchX_identity _ _ _ hX,
      show chordParameter (stripParameter (s+a*rectangleBottom R p.1)).val =
        stripParameter (s+a*rectangleBottom R p.1) from
          projIcc_of_mem zero_le_one (stripParameter (s+a*rectangleBottom R p.1)).property,
      lowerSeamSquareRead_pair s a (rectangleBottom R p.1) (R * (p.2 : ℝ)),
      zero_add, sub_zero, hm, mul_assoc]
  have hClass := signedSquareClass_length_reparam L l₀ l₁ G hG₀ hG₁ k hk₀ hk₁
  exact (patchRectangleClass_eq_signedAffineRead L l₀ l₁ F l b 0 m hp₀ hp₁ hG₀ hG₁).trans
    (hClass.symm.trans (signedSquareClass_congr L l₀ l₁ hRead _ _ h₀ h₁))

end JainFirst.Floer.V4
