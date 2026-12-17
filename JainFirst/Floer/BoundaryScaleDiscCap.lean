module

public import JainFirst.Floer.Cards.MinimalDiscCompactnessClass
public import JainFirst.Floer.StripDomain
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all JainFirst.Floer.Disc
import all JainFirst.DiscAreaClassSource

/-!
# Concrete boundary-scale capping of an actual disc

In the Cayley coordinate `w = (z - I) / (z + I)`, the radius of a
half-plane point is `‖1 + w‖ / ‖1 - w‖`. We keep the original map
on a prescribed inner radius and collapse the entire exterior to the
literal boundary point `1`, including the point at infinity. The transition
is an explicit homotopy of the closed pair, preserving the original disc's
integral relative class. There is no assumption of a gluing collar or
extension of an artificial class across the cutoff.
-/

public noncomputable section

open CategoryTheory Complex Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private def capInside (R : ℝ) (w : ℂ) : ℝ := max 0 (R * ‖1 - w‖ - ‖1 + w‖)
private def capOutside (r : ℝ) (w : ℂ) : ℝ := max 0 (‖1 + w‖ - r * ‖1 - w‖)

/-- A continuous cutoff of the Cayley radius, which is not itself finite
at the node. Division occurs only by the sum of two disjoint deficiencies. -/
def boundaryScaleCutoff (r R : ℝ) (w : ℂ) : ℝ :=
  capInside R w / (capInside R w + capOutside r w)

private theorem cap_denominator_pos {r R : ℝ} (hrR : r < R) (w : ℂ) :
    0 < capInside R w + capOutside r w := by
  have hP : 0 ≤ capInside R w := le_max_left _ _
  have hQ : 0 ≤ capOutside r w := le_max_left _ _
  by_contra! h
  have hP₀ : capInside R w = 0 := le_antisymm (by linarith only [h, hQ]) hP
  have hQ₀ : capOutside r w = 0 := le_antisymm (by linarith only [h, hP]) hQ
  have hp : R * ‖1 - w‖ - ‖1 + w‖ ≤ 0 := (le_max_right _ _).trans_eq hP₀
  have hq : ‖1 + w‖ - r * ‖1 - w‖ ≤ 0 := (le_max_right _ _).trans_eq hQ₀
  have hN : ‖1 - w‖ = 0 := by
    by_contra hne
    have hl := mul_pos (sub_pos.2 hrR) (lt_of_le_of_ne (norm_nonneg (1 - w : ℂ)) (Ne.symm hne))
    linarith only [hp, hq, hl]
  have hw : w = 1 := (sub_eq_zero.mp (norm_eq_zero.mp hN)).symm
  rw [hw] at hq
  norm_num at hq

private theorem continuous_boundaryScaleCutoff {r R : ℝ} (hrR : r < R) :
    Continuous (boundaryScaleCutoff r R) := by
  have hP : Continuous (capInside R) := by unfold capInside; fun_prop
  have hQ : Continuous (capOutside r) := by unfold capOutside; fun_prop
  exact hP.div (hP.add hQ) (fun w ↦ (cap_denominator_pos hrR w).ne')

private theorem boundaryScaleCutoff_mem {r R : ℝ} (hrR : r < R) (w : ℂ) :
    boundaryScaleCutoff r R w ∈ Icc (0 : ℝ) 1 := by
  have hP : 0 ≤ capInside R w := le_max_left _ _
  have hQ : 0 ≤ capOutside r w := le_max_left _ _
  exact ⟨div_nonneg hP (cap_denominator_pos hrR w).le,
    (div_le_one (cap_denominator_pos hrR w)).2 (le_add_of_nonneg_right hQ)⟩

private theorem boundaryScaleCutoff_eq_one {r R : ℝ} (hrR : r < R) {w : ℂ}
    (hw : ‖1 + w‖ ≤ r * ‖1 - w‖) : boundaryScaleCutoff r R w = 1 := by
  have hQ : capOutside r w = 0 := max_eq_left (sub_nonpos.2 hw)
  have hP : 0 < capInside R w := by simpa only [hQ, add_zero] using cap_denominator_pos hrR w
  rw [boundaryScaleCutoff, hQ, add_zero, div_self hP.ne']

private theorem boundaryScaleCutoff_eq_zero {r R : ℝ} {w : ℂ}
    (hw : R * ‖1 - w‖ ≤ ‖1 + w‖) : boundaryScaleCutoff r R w = 0 := by
  have hP : capInside R w = 0 := max_eq_left (sub_nonpos.2 hw)
  rw [boundaryScaleCutoff, hP, zero_div]

private def capCoefficient (r R : ℝ) (τ : ChordInterval) (w : closedDisc) : ℝ :=
  (1 - (τ : ℝ)) + (τ : ℝ) * boundaryScaleCutoff r R w.val

private theorem capCoefficient_mem {r R : ℝ} (hrR : r < R) (τ : ChordInterval) (w : closedDisc) :
    capCoefficient r R τ w ∈ Icc (0 : ℝ) 1 := by
  have hw := boundaryScaleCutoff_mem hrR w.val
  refine ⟨add_nonneg (sub_nonneg.2 τ.property.2) (mul_nonneg τ.property.1 hw.1), ?_⟩
  have H := mul_le_mul_of_nonneg_left hw.2 τ.property.1
  rw [mul_one] at H
  unfold capCoefficient
  linarith only [H]

private theorem capCoefficient_eq_one_of_inside {r R : ℝ} (hrR : r < R) (τ : ChordInterval)
    {w : closedDisc} (hw : ‖1 + w.val‖ ≤ r * ‖1 - w.val‖) : capCoefficient r R τ w = 1 := by
  rw [capCoefficient, boundaryScaleCutoff_eq_one hrR hw, mul_one, sub_add_cancel]

private def capNum (k : ℝ) (w : ℂ) : ℂ := (1 - (k : ℂ)) + (1 + (k : ℂ)) * w
private def capDen (k : ℝ) (w : ℂ) : ℂ := (1 + (k : ℂ)) + (1 - (k : ℂ)) * w

private theorem capDen_ne_zero {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (τ : ChordInterval) (w : closedDisc) : capDen (capCoefficient r R τ w) w.val ≠ 0 := by
  let k := capCoefficient r R τ w
  have hk := capCoefficient_mem hrR τ w
  change k ∈ Icc (0 : ℝ) 1 at hk
  have hn := mem_closedBall_zero_iff.1 w.property
  change ‖w.val‖ ≤ 1 at hn
  have hre : -1 ≤ w.val.re := (neg_le_neg hn).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  by_cases hk₀ : k = 0
  · intro h
    change capDen k w.val = 0 at h
    rw [hk₀] at h
    have he : (1 : ℂ) + w.val = 0 := by simpa [capDen] using h
    have hw : w.val = -1 := by linear_combination he
    have hone : k = 1 := capCoefficient_eq_one_of_inside hrR τ (by
      rw [hw, add_neg_cancel, norm_zero]
      exact mul_nonneg hr (norm_nonneg _))
    exact zero_ne_one (hk₀.symm.trans hone)
  · intro h
    have hd := congrArg Complex.re h
    have hp : 0 < k := lt_of_le_of_ne hk.1 (Ne.symm hk₀)
    change (capDen k w.val).re = (0 : ℂ).re at hd
    simp only [capDen, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.mul_re, Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_self,
      zero_mul, sub_zero, Complex.zero_re] at hd
    have H := mul_le_mul_of_nonneg_left hre (sub_nonneg.2 hk.2)
    linarith only [hd, hp, H]

private theorem cap_normSq_difference (k : ℝ) (w : ℂ) :
    Complex.normSq (capDen k w) - Complex.normSq (capNum k w) = 4 * k * (1 - Complex.normSq w) := by
  simp only [capDen, capNum, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
    Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
    Complex.one_im, Complex.ofReal_im, Complex.mul_im, sub_self, zero_add, zero_mul, sub_zero, add_zero]
  ring

private def boundaryScaleFun (r R : ℝ) (p : ChordInterval × closedDisc) : ℂ :=
  capNum (capCoefficient r R p.1 p.2) p.2.val / capDen (capCoefficient r R p.1 p.2) p.2.val

private theorem continuous_boundaryScaleFun {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    Continuous (boundaryScaleFun r R) := by
  have hb : Continuous (fun p : ChordInterval × closedDisc ↦ boundaryScaleCutoff r R p.2.val) :=
    (continuous_boundaryScaleCutoff hrR).comp (continuous_subtype_val.comp continuous_snd)
  have hcoef : Continuous (fun p : ChordInterval × closedDisc ↦ capCoefficient r R p.1 p.2) := by
    unfold capCoefficient
    fun_prop
  have hz : Continuous (fun p : ChordInterval × closedDisc ↦ p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hc : Continuous (fun p : ChordInterval × closedDisc ↦ (capCoefficient r R p.1 p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp hcoef
  unfold boundaryScaleFun capNum capDen
  exact (by fun_prop : Continuous (fun p : ChordInterval × closedDisc ↦
    (1 - (capCoefficient r R p.1 p.2 : ℂ)) + (1 + (capCoefficient r R p.1 p.2 : ℂ)) * p.2.val)).div
    (by fun_prop) (fun p ↦ capDen_ne_zero hr hrR p.1 p.2)

private theorem boundaryScaleFun_mem {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (p : ChordInterval × closedDisc) : boundaryScaleFun r R p ∈ closedDisc := by
  have hp := mem_closedBall_zero_iff.1 p.2.property
  let k := capCoefficient r R p.1 p.2
  have hs : Complex.normSq p.2.val ≤ 1 := by
    rw [← Complex.sq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 hp |>.trans_eq (one_pow 2)
  have he := cap_normSq_difference k p.2.val
  have hge : 0 ≤ 4 * k * (1 - Complex.normSq p.2.val) :=
    mul_nonneg (mul_nonneg (by norm_num) (capCoefficient_mem hrR p.1 p.2).1) (sub_nonneg.2 hs)
  have hle : ‖capNum k p.2.val‖ ≤ ‖capDen k p.2.val‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.sq_norm]
    linarith only [he, hge]
  exact mem_closedBall_zero_iff.2 (by
    change ‖capNum k p.2.val / capDen k p.2.val‖ ≤ 1
    rw [norm_div, div_le_one (norm_pos_iff.2 (capDen_ne_zero hr hrR p.1 p.2))]
    exact hle)

/-- The actual closed-source homotopy expanding the neighborhood of the
boundary-scale node. It keeps both the interior and all boundary values in
the correct closed source and fixes the node at every time. -/
def boundaryScaleDeformation {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    C(ChordInterval × closedDisc, closedDisc) :=
  ⟨fun p ↦ ⟨boundaryScaleFun r R p, boundaryScaleFun_mem hr hrR p⟩,
    (continuous_boundaryScaleFun hr hrR).subtype_mk _⟩

/-- The genuine relative boundary is preserved during the deformation. -/
theorem boundaryScaleDeformation_boundary {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (τ : ChordInterval) (w : closedDisc) (hw : w.val ∈ discBoundary) :
    (boundaryScaleDeformation hr hrR (τ, w)).val ∈ discBoundary := by
  have hnorm := mem_sphere_zero_iff_norm.1 hw
  have hz : Complex.normSq w.val = 1 := by rw [← Complex.sq_norm, hnorm, one_pow]
  let k := capCoefficient r R τ w
  have he := cap_normSq_difference k w.val
  rw [hz, sub_self, mul_zero] at he
  have hEq : ‖capNum k w.val‖ = ‖capDen k w.val‖ := by
    apply le_antisymm <;> apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <;>
      simp only [Complex.sq_norm, sub_eq_zero.mp he, le_refl]
  apply mem_sphere_zero_iff_norm.2
  change ‖capNum k w.val / capDen k w.val‖ = 1
  rw [norm_div, hEq, div_self (norm_ne_zero_iff.2 (capDen_ne_zero hr hrR τ w))]

/-- Time zero is the untouched physical disc. -/
@[simp] theorem boundaryScaleDeformation_zero {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (w : closedDisc) : boundaryScaleDeformation hr hrR (0, w) = w := by
  apply Subtype.ext
  have h : capCoefficient r R 0 w = 1 := by simp [capCoefficient]
  change boundaryScaleFun r R (0, w) = w.val
  unfold boundaryScaleFun
  rw [h]
  simp [capNum, capDen]

/-- All times keep the prescribed inner half-plane footprint literally
unchanged when read in Cayley coordinates. -/
theorem boundaryScaleDeformation_inside {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (τ : ChordInterval) {w : closedDisc} (hw : ‖1 + w.val‖ ≤ r * ‖1 - w.val‖) :
    boundaryScaleDeformation hr hrR (τ, w) = w := by
  apply Subtype.ext
  change boundaryScaleFun r R (τ, w) = w.val
  unfold boundaryScaleFun
  rw [capCoefficient_eq_one_of_inside hrR τ hw]
  simp [capNum, capDen]

/-- The terminal map fills the whole exterior with the actual marked point. -/
theorem boundaryScaleDeformation_outside {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    {w : closedDisc} (hw : R * ‖1 - w.val‖ ≤ ‖1 + w.val‖) :
    (boundaryScaleDeformation hr hrR (1, w)).val = 1 := by
  have h : capCoefficient r R 1 w = 0 := by simp [capCoefficient, boundaryScaleCutoff_eq_zero hw]
  have hn := capDen_ne_zero hr hrR 1 w
  rw [h] at hn
  change boundaryScaleFun r R (1, w) = 1
  unfold boundaryScaleFun
  rw [h, show capNum 0 w.val = capDen 0 w.val by simp [capNum, capDen]]
  exact div_self hn

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {L : Set M}

/-- The continuous cap of a genuine smooth disc is an actual map of pairs.
It is not renamed as a solution of a perturbed equation. -/
def Disc.boundaryScaleCap (u : Disc IM L) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    diskBoundaryPair.{0} 2 ⟶ TopPair.ofSubset (X := TopCat.of M) L := by
  let f : C(TopCat.disk.{0} 2, M) := u.closedMap.comp ((boundaryScaleDeformation hr hrR).comp
    ((ContinuousMap.const _ (1 : ChordInterval)).prodMk discParameter))
  let g := f.comp (TopCat.diskBoundaryInclusion 2).hom
  have hg (z : TopCat.diskBoundary.{0} 2) : g z ∈ L :=
    u.boundary (boundaryScaleDeformation_boundary hr hrR 1 _ (discParameter_boundary z))
  exact TopPair.ofHom (TopCat.ofHom f) (TopCat.ofHom ⟨fun z ↦ ⟨g z, hg z⟩, g.continuous.subtype_mk hg⟩)
    (TopCat.ext fun _ ↦ rfl)

omit [IsManifold IM ∞ M] in
/-- The concrete filled cap carries precisely the original integral oriented
disc class, also when inserted on one of several distinct labels. -/
theorem Disc.boundaryScaleCap_class (u : Disc IM L) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    TopPair.singularHomologyMap (u.boundaryScaleCap hr hrR) (ModuleCat.of ℤ ℤ) 2 complexOrientedDiskClass =
      u.relClass := by
  let F := u.closedMap.comp (boundaryScaleDeformation hr hrR)
  have H : TopPair.Homotopy u.pairMap (u.boundaryScaleCap hr hrR) :=
    pairHomotopyOfDisc (M := M) (L := L) F (fun z ↦ congrArg u.closedMap (boundaryScaleDeformation_zero hr hrR (discParameter z)))
      (fun _ ↦ rfl) (fun τ w hw ↦ u.boundary (boundaryScaleDeformation_boundary hr hrR τ w hw))
  exact (ConcreteCategory.congr_hom (H.congr_singularHomologyMap (ModuleCat.of ℤ ℤ) 2)
    complexOrientedDiskClass).symm

end JainFirst.Floer
