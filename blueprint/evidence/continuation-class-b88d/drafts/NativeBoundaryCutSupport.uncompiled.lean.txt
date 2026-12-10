module

public import JainFirst.Floer.NativeStripBoundaryDiscMainComponent
public import JainFirst.Floer.NativeStripUpperDiscMainComponent
public import JainFirst.Unconditional.ContinuationLevelClass.ActualForestSlowRadiusDiagonal
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximal
import JainFirst.Unconditional.ContinuationBreakingPreglue.Coordinates

/-! Full native boundary cut rectangles lie inside their physical bounding balls. These bounds retain the square clamp and both seam orientations. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer Floer.V4 StripCompactness StripPrism ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "R2" => (ℝ × ℝ)
local notation "CI" => ChordInterval

private theorem complex_dist_le_two_mul_of_rectangular_bounds
    {z c : ℂ} {w : ℝ} (hRe : |z.re-c.re| ≤ w) (hIm : |z.im-c.im| ≤ w) :
    dist z c ≤ 2*w := by
  have hSplit : z-c = ((z.re-c.re:ℝ):ℂ)+((z.im-c.im:ℝ):ℂ)*Complex.I := by
    apply Complex.ext <;> simp
  calc
    dist z c = ‖((z.re-c.re:ℝ):ℂ)+((z.im-c.im:ℝ):ℂ)*Complex.I‖ := by
      rw [dist_eq_norm,hSplit]
    _ ≤ ‖((z.re-c.re:ℝ):ℂ)‖+‖((z.im-c.im:ℝ):ℂ)*Complex.I‖ := norm_add_le _ _
    _ = |z.re-c.re|+|z.im-c.im| := by
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
    _ ≤ w+w := add_le_add hRe hIm
    _ = 2*w := by ring

/-- The entire closed lower rectangle, including its seam, is inside
the physical ball of twice its radius. Its clamped height is explicit. -/
theorem native_lower_cut_support_radius_le {s a R : ℝ} {z : ℂ}
    (hCut : a*R ∈ Icc (0:ℝ) 1) (hz : z.im ∈ Icc (0:ℝ) 1)
    (hInside : (stripParameter z.re,chordParameter z.im) ∈
      Icc (stripParameter (s-a*R)) (stripParameter (s+a*R)) ×ˢ
        Iic (chordParameter (a*R))) :
    dist z (s:ℂ) ≤ 2*(a*R) := by
  have hLeft := ContinuationBreakingPreglue.stripParameter_strictMono.le_iff_le.1 hInside.1.1
  have hRight := ContinuationBreakingPreglue.stripParameter_strictMono.le_iff_le.1 hInside.1.2
  have hHeight : (chordParameter z.im).val ≤ (chordParameter (a*R)).val := hInside.2
  rw [congrArg Subtype.val (projIcc_of_mem zero_le_one hz),
    congrArg Subtype.val (projIcc_of_mem zero_le_one hCut)] at hHeight
  have hRe : |z.re-s| ≤ a*R := abs_le.2 ⟨by linarith,by linarith⟩
  have hIm : |z.im| ≤ a*R := abs_le.2 ⟨by linarith [hz.1,hCut.1],hHeight⟩
  apply complex_dist_le_two_mul_of_rectangular_bounds
  · simpa only [Complex.ofReal_re] using hRe
  · simpa only [Complex.ofReal_im,sub_zero] using hIm

/-- The upper rectangle is bounded around the literal center s+i;
its reversed vertical coordinate does not change the support radius. -/
theorem native_upper_cut_support_radius_le {s a R : ℝ} {z : ℂ}
    (hCut : a*R ∈ Icc (0:ℝ) 1) (hz : z.im ∈ Icc (0:ℝ) 1)
    (hInside : (stripParameter z.re,chordParameter z.im) ∈
      Icc (stripParameter (s-a*R)) (stripParameter (s+a*R)) ×ˢ
        Ici (chordParameter (1-a*R))) :
    dist z ((s:ℂ)+Complex.I) ≤ 2*(a*R) := by
  have hLeft := ContinuationBreakingPreglue.stripParameter_strictMono.le_iff_le.1 hInside.1.1
  have hRight := ContinuationBreakingPreglue.stripParameter_strictMono.le_iff_le.1 hInside.1.2
  have hUpper : 1-a*R ∈ Icc (0:ℝ) 1 := ⟨by linarith [hCut.2],by linarith [hCut.1]⟩
  have hHeight : (chordParameter (1-a*R)).val ≤ (chordParameter z.im).val := hInside.2
  rw [congrArg Subtype.val (projIcc_of_mem zero_le_one hUpper),
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)] at hHeight
  have hRe : |z.re-s| ≤ a*R := abs_le.2 ⟨by linarith,by linarith⟩
  have hIm : |z.im-1| ≤ a*R := abs_le.2 ⟨by linarith,by linarith [hz.2,hCut.1]⟩
  apply complex_dist_le_two_mul_of_rectangular_bounds
  · simpa only [Complex.add_re,Complex.ofReal_re,Complex.I_re,add_zero] using hRe
  · simpa only [Complex.add_im,Complex.ofReal_im,Complex.I_im,zero_add] using hIm

/-- A physical lower-edge ball fits inside the full native closed
rectangle. This is the containment needed to absorb child cuts into a
larger parent cut while retaining the original square clamp. -/
theorem native_lower_ball_mem_cut {s a R : ℝ} {z : ℂ}
    (hCut : a*R ∈ Icc (0:ℝ) 1) (hz : z.im ∈ Icc (0:ℝ) 1)
    (hBall : dist z (s:ℂ) ≤ a*R) :
    (stripParameter z.re,chordParameter z.im) ∈
      Icc (stripParameter (s-a*R)) (stripParameter (s+a*R)) ×ˢ
        Iic (chordParameter (a*R)) := by
  have hNorm : ‖z-(s:ℂ)‖ ≤ a*R := by simpa only [dist_eq_norm] using hBall
  have hRe : |z.re-s| ≤ a*R := by
    simpa only [Complex.sub_re,Complex.ofReal_re] using
      (Complex.abs_re_le_norm (z-(s:ℂ))).trans hNorm
  have hIm : |z.im| ≤ a*R := by
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using
      (Complex.abs_im_le_norm (z-(s:ℂ))).trans hNorm
  refine ⟨⟨ContinuationBreakingPreglue.stripParameter_strictMono.monotone ?_,
    ContinuationBreakingPreglue.stripParameter_strictMono.monotone ?_⟩,?_⟩
  · linarith only [(abs_le.1 hRe).1]
  · linarith only [(abs_le.1 hRe).2]
  · change (chordParameter z.im).val ≤ (chordParameter (a*R)).val
    rw [congrArg Subtype.val (projIcc_of_mem zero_le_one hz),
      congrArg Subtype.val (projIcc_of_mem zero_le_one hCut)]
    exact (le_abs_self _).trans hIm

/-- The corresponding physical upper-edge ball lies in the entire
upper rectangle, with its literal centre and reversed vertical cut. -/
theorem native_upper_ball_mem_cut {s a R : ℝ} {z : ℂ}
    (hCut : a*R ∈ Icc (0:ℝ) 1) (hz : z.im ∈ Icc (0:ℝ) 1)
    (hBall : dist z ((s:ℂ)+Complex.I) ≤ a*R) :
    (stripParameter z.re,chordParameter z.im) ∈
      Icc (stripParameter (s-a*R)) (stripParameter (s+a*R)) ×ˢ
        Ici (chordParameter (1-a*R)) := by
  have hNorm : ‖z-((s:ℂ)+Complex.I)‖ ≤ a*R := by
    simpa only [dist_eq_norm] using hBall
  have hRe : |z.re-s| ≤ a*R := by
    simpa only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.I_re,add_zero] using
      (Complex.abs_re_le_norm (z-((s:ℂ)+Complex.I))).trans hNorm
  have hIm : |z.im-1| ≤ a*R := by
    simpa only [Complex.sub_im,Complex.add_im,Complex.ofReal_im,Complex.I_im,zero_add] using
      (Complex.abs_im_le_norm (z-((s:ℂ)+Complex.I))).trans hNorm
  have hUpper : 1-a*R ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith only [hCut.2],by linarith only [hCut.1]⟩
  refine ⟨⟨ContinuationBreakingPreglue.stripParameter_strictMono.monotone ?_,
    ContinuationBreakingPreglue.stripParameter_strictMono.monotone ?_⟩,?_⟩
  · linarith only [(abs_le.1 hRe).1]
  · linarith only [(abs_le.1 hRe).2]
  · change (chordParameter (1-a*R)).val ≤ (chordParameter z.im).val
    rw [congrArg Subtype.val (projIcc_of_mem zero_le_one hUpper),
      congrArg Subtype.val (projIcc_of_mem zero_le_one hz)]
    linarith only [(abs_le.1 hIm).1]

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.native_lower_cut_support_radius_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.native_lower_cut_support_radius_le

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.native_upper_cut_support_radius_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.native_upper_cut_support_radius_le

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.native_lower_ball_mem_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.native_lower_ball_mem_cut

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.native_upper_ball_mem_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.native_upper_ball_mem_cut
