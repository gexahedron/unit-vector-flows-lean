module

public import JainFirst.NativeInterface.V2.AffineSpliceCoordinates
import all JainFirst.NativeInterface.V2.AffineSpliceCoordinates
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.ComponentLabels
import all JainFirst.Floer.Polygon

/-!
# Limits of the finite coordinates of one affine splice

The finite-mark formula is defined at a zero parameter. In that case the
whole child block is repeated at the old parent mark. This allows passing
to real-coordinate limits before the repeated marks are removed.
-/

open Filter Function Set Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open EdgeContraction

set_option backward.isDefEq.respectTransparency false

variable {p c : ℕ}

/-- The same gap used by the marked splice, on real coordinate vectors. -/
def coordinateGap (xs : Fin p → ℝ) (b : Fin p) : ℝ :=
  if h : b.val + 1 < p then xs ⟨b.val + 1, h⟩ - xs b else 1

/-- Difference of last and first coordinates. -/
def coordinateWidth (ys : Fin c → ℝ) (hc : 1 ≤ c) : ℝ :=
  ys ⟨c - 1, by omega⟩ - ys ⟨0, hc⟩

theorem inputGap_eq_coordinateGap (d : Domain p) (b : Fin p) :
    inputGap d b = coordinateGap (finiteCoordinate d) b := by
  unfold inputGap nextGap coordinateGap
  rfl

theorem inputWidth_eq_coordinateWidth (e : Domain c) (hc : 1 ≤ c) :
    inputWidth e hc = coordinateWidth (finiteCoordinate e) hc := by
  unfold inputWidth width coordinateWidth first last
  rfl

/-- The dilation computed from the coordinate vectors at the splice. -/
def coordinateDilation (xs : Fin p → ℝ) (ys : Fin c → ℝ) (b : Fin p) (hc : 1 ≤ c) (r : ℝ) : ℝ :=
  (2 * r) * coordinateGap xs b / (coordinateGap xs b + coordinateWidth ys hc)

theorem childAffine_scale_eq_coordinateDilation (d : Domain p) (e : Domain c)
    (b : Fin p) (hc : 1 ≤ c) (r : ℝ) (hr : 0 < r) :
    (childAffine d e b hc r hr).scale = coordinateDilation (finiteCoordinate d) (finiteCoordinate e) b hc r := by
  rw [childAffine_scale_eq, inputGap_eq_coordinateGap, inputWidth_eq_coordinateWidth]
  rfl

private def coordinateOfSource (xs : Fin p → ℝ) (ys : Fin c → ℝ) (b : Fin p) (hc : 1 ≤ c) (r : ℝ) :
    ({i : Fin p // i ≠ b} ⊕ Fin c) → ℝ :=
  Sum.elim (xs ∘ Subtype.val) (fun j ↦
    xs b + coordinateDilation xs ys b hc r * (ys j - ys ⟨0, hc⟩))

/-- Complete splice of the finite real marks, allowing a repeated zero-sewn block. -/
def coordinateSplice (xs : Fin p → ℝ) (ys : Fin c → ℝ) (b : Fin p) (hc : 1 ≤ c) (r : ℝ) :
    Fin (p + c - 1) → ℝ :=
  coordinateOfSource xs ys b hc r ∘ (spliceInputEquiv b hc).symm

theorem coordinateSplice_parent (xs : Fin p → ℝ) (ys : Fin c → ℝ) (b : Fin p) (hc : 1 ≤ c) (r : ℝ)
    (i : {i : Fin p // i ≠ b}) : coordinateSplice xs ys b hc r (spliceInput b hc (.inl i)) = xs i.val := by
  change coordinateOfSource xs ys b hc r ((spliceInputEquiv b hc).symm ((spliceInputEquiv b hc) (.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem coordinateSplice_child (xs : Fin p → ℝ) (ys : Fin c → ℝ) (b : Fin p) (hc : 1 ≤ c) (r : ℝ) (j : Fin c) :
    coordinateSplice xs ys b hc r (spliceInput b hc (.inr j)) =
      xs b + coordinateDilation xs ys b hc r * (ys j - ys ⟨0, hc⟩) := by
  change coordinateOfSource xs ys b hc r ((spliceInputEquiv b hc).symm ((spliceInputEquiv b hc) (.inr j))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem coordinateDilation_zero (xs : Fin p → ℝ) (ys : Fin c → ℝ) (b : Fin p) (hc : 1 ≤ c) :
    coordinateDilation xs ys b hc 0 = 0 := by
  simp [coordinateDilation]

/-- At zero scale the underlying distinct marks are exactly the parent marks. -/
theorem range_coordinateSplice_zero (xs : Fin p → ℝ) (ys : Fin c → ℝ) (b : Fin p) (hc : 1 ≤ c) :
    range (coordinateSplice xs ys b hc 0) = range xs := by
  let E := spliceInputEquiv b hc
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨w, rfl⟩ := E.surjective j
    cases w with
    | inl w => exact ⟨w.val, (coordinateSplice_parent xs ys b hc 0 w).symm⟩
    | inr w =>
      refine ⟨b, ?_⟩
      change xs b = coordinateSplice xs ys b hc 0 (spliceInput b hc (.inr w))
      rw [coordinateSplice_child, coordinateDilation_zero, zero_mul, add_zero]
  · rintro ⟨j, rfl⟩
    by_cases hj : j = b
    · subst j
      refine ⟨spliceInput b hc (.inr ⟨0, hc⟩), ?_⟩
      rw [coordinateSplice_child, sub_self, mul_zero, add_zero]
    · exact ⟨spliceInput b hc (.inl ⟨j, hj⟩), coordinateSplice_parent xs ys b hc 0 _⟩

/-- The real vector formula agrees with the actual marked splice at positive scale. -/
theorem finiteCoordinate_mergedDomain_eq_coordinateSplice (d : Domain p) (e : Domain c)
    (b : Fin p) (hc : 1 ≤ c) (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    finiteCoordinate (mergedDomain d e b hc r hr hr') =
      coordinateSplice (finiteCoordinate d) (finiteCoordinate e) b hc r := by
  let E := spliceInputEquiv b hc
  funext i
  obtain ⟨j, rfl⟩ := E.surjective i
  cases j with
  | inl j =>
    change finiteCoordinate (mergedDomain d e b hc r hr hr') (spliceInput b hc (.inl j)) =
      coordinateSplice (finiteCoordinate d) (finiteCoordinate e) b hc r (spliceInput b hc (.inl j))
    rw [finiteCoordinate_merged_parent, coordinateSplice_parent]
  | inr j =>
    change finiteCoordinate (mergedDomain d e b hc r hr hr') (spliceInput b hc (.inr j)) =
      coordinateSplice (finiteCoordinate d) (finiteCoordinate e) b hc r (spliceInput b hc (.inr j))
    rw [finiteCoordinate_merged_child, coordinateSplice_child,
      ← childAffine_scale_eq_coordinateDilation d e b hc r hr]
    unfold BoundaryAffine.apply
    have hOffset : (childAffine d e b hc r hr).offset = finiteCoordinate d b -
        (childAffine d e b hc r hr).scale * finiteCoordinate e ⟨0, hc⟩ := rfl
    rw [hOffset]
    ring

theorem coordinateGap_tendsto {xs : ℕ → Fin p → ℝ} {x : Fin p → ℝ}
    (hx : Tendsto xs atTop (𝓝 x)) (b : Fin p) :
    Tendsto (fun k ↦ coordinateGap (xs k) b) atTop (𝓝 (coordinateGap x b)) := by
  by_cases h : b.val + 1 < p
  · rw [tendsto_pi_nhds] at hx
    simpa only [coordinateGap, dite_eq_left h] using
      (hx (⟨b.val + 1, h⟩ : Fin p)).sub (hx b)
  · simp only [coordinateGap, dite_eq_right h]
    exact tendsto_const_nhds

theorem coordinateWidth_tendsto {ys : ℕ → Fin c → ℝ} {y : Fin c → ℝ}
    (hy : Tendsto ys atTop (𝓝 y)) (hc : 1 ≤ c) :
    Tendsto (fun k ↦ coordinateWidth (ys k) hc) atTop (𝓝 (coordinateWidth y hc)) := by
  rw [tendsto_pi_nhds] at hy
  exact (hy (⟨c - 1, by omega⟩ : Fin c)).sub (hy ⟨0, hc⟩)

/-- Dilation is continuous at every list with positive gap and nonnegative width. -/
theorem coordinateDilation_tendsto {xs : ℕ → Fin p → ℝ} {ys : ℕ → Fin c → ℝ}
    {x : Fin p → ℝ} {y : Fin c → ℝ} {rs : ℕ → ℝ} {r : ℝ}
    (hx : Tendsto xs atTop (𝓝 x)) (hy : Tendsto ys atTop (𝓝 y)) (hr : Tendsto rs atTop (𝓝 r))
    (b : Fin p) (hc : 1 ≤ c) (hgap : 0 < coordinateGap x b) (hwidth : 0 ≤ coordinateWidth y hc) :
    Tendsto (fun k ↦ coordinateDilation (xs k) (ys k) b hc (rs k)) atTop
      (𝓝 (coordinateDilation x y b hc r)) := by
  exact ((hr.const_mul 2).mul (coordinateGap_tendsto hx b)).div
    ((coordinateGap_tendsto hx b).add (coordinateWidth_tendsto hy hc))
    (add_pos_of_pos_of_nonneg hgap hwidth).ne'

/-- The real list converges even when a child block collapses to its seam. -/
theorem coordinateSplice_tendsto {xs : ℕ → Fin p → ℝ} {ys : ℕ → Fin c → ℝ}
    {x : Fin p → ℝ} {y : Fin c → ℝ} {rs : ℕ → ℝ} {r : ℝ}
    (hx : Tendsto xs atTop (𝓝 x)) (hy : Tendsto ys atTop (𝓝 y)) (hr : Tendsto rs atTop (𝓝 r))
    (b : Fin p) (hc : 1 ≤ c) (hgap : 0 < coordinateGap x b) (hwidth : 0 ≤ coordinateWidth y hc) :
    Tendsto (fun k ↦ coordinateSplice (xs k) (ys k) b hc (rs k)) atTop
      (𝓝 (coordinateSplice x y b hc r)) := by
  have hg := coordinateDilation_tendsto hx hy hr b hc hgap hwidth
  rw [tendsto_pi_nhds] at hx hy ⊢
  intro i
  let E := spliceInputEquiv b hc
  obtain ⟨j, rfl⟩ := E.surjective i
  cases j with
  | inl j =>
    change Tendsto (fun k ↦ coordinateSplice (xs k) (ys k) b hc (rs k) (spliceInput b hc (.inl j))) atTop
      (𝓝 (coordinateSplice x y b hc r (spliceInput b hc (.inl j))))
    simpa only [coordinateSplice_parent] using hx j.val
  | inr j =>
    change Tendsto (fun k ↦ coordinateSplice (xs k) (ys k) b hc (rs k) (spliceInput b hc (.inr j))) atTop
      (𝓝 (coordinateSplice x y b hc r (spliceInput b hc (.inr j))))
    simpa only [coordinateSplice_child] using (hx b).add (hg.mul ((hy j).sub (hy ⟨0, hc⟩)))

theorem continuous_finiteCoordinate (i : Fin p) :
    Continuous (fun d : Domain p ↦ finiteCoordinate d i) := by
  apply continuous_iff_continuousAt.mpr
  intro d
  let θ := d.angle i.succ - d.angle 0
  have h : Real.sin (θ / 2) ≠ 0 := (sin_half_pos (angle_gap_mem d i)).ne'
  have hc : ContinuousAt boundaryCayleyCoordinate θ := by
    unfold boundaryCayleyCoordinate
    fun_prop
  have hD : Continuous (fun d' : Domain p ↦ d'.angle i.succ - d'.angle 0) :=
    (continuous_angle i.succ).sub (continuous_angle (0 : Fin (p + 1)))
  exact ContinuousAt.comp (x := d) (g := boundaryCayleyCoordinate) hc hD.continuousAt

theorem continuous_finiteCoordinates :
    Continuous (finiteCoordinate (p := p)) :=
  continuous_pi fun i ↦ continuous_finiteCoordinate i

private theorem ofCoordinates_angle_zero {n : ℕ} (xs : Fin n → ℝ) (h : StrictMono xs) :
    (ofCoordinates xs h).angle 0 = 0 := by
  cases n <;> rfl

private theorem mergedAngle_zero (d : Domain p) (e : Domain c) (b : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) : (mergedDomain d e b hc r hr hr').angle 0 = 0 :=
  ofCoordinates_angle_zero _ _

private theorem mergedAngle_succ (d : Domain p) (e : Domain c) (b : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (i : Fin (p + c - 1)) :
    (mergedDomain d e b hc r hr hr').angle i.succ =
      boundaryCayleyAngle (finiteCoordinate (mergedDomain d e b hc r hr hr') i) := by
  have h0 := mergedAngle_zero d e b hc r hr hr'
  let D := mergedDomain d e b hc r hr hr'
  have hM := angle_gap_mem D i
  have h := boundaryCayleyAngle_coordinate hM
  change boundaryCayleyAngle (finiteCoordinate D i) = D.angle i.succ - D.angle 0 at h
  change D.angle i.succ = _
  rw [h, h0, sub_zero]

/-- Actual domain convergence for a splice whose scale stays positive at the limit. -/
theorem mergedDomain_tendsto_positive {ds : ℕ → Domain p} {es : ℕ → Domain c} {d : Domain p} {e : Domain c}
    {rs : ℕ → ℝ} {r : ℝ} (hd : Tendsto ds atTop (𝓝 d)) (he : Tendsto es atTop (𝓝 e))
    (hr : Tendsto rs atTop (𝓝 r)) (b : Fin p) (hc : 1 ≤ c)
    (hp : ∀ k, 0 < rs k) (hq : ∀ k, rs k < 1 / 2) (hp₀ : 0 < r) (hq₀ : r < 1 / 2) :
    Tendsto (fun k ↦ mergedDomain (ds k) (es k) b hc (rs k) (hp k) (hq k)) atTop
      (𝓝 (mergedDomain d e b hc r hp₀ hq₀)) := by
  have hg : 0 < coordinateGap (finiteCoordinate d) b := by
    rw [← inputGap_eq_coordinateGap]
    exact inputGap_pos d b
  have hw : 0 ≤ coordinateWidth (finiteCoordinate e) hc := by
    rw [← inputWidth_eq_coordinateWidth]
    exact inputWidth_nonneg e hc
  have hx := coordinateSplice_tendsto (continuous_finiteCoordinates.continuousAt.tendsto.comp hd)
    (continuous_finiteCoordinates.continuousAt.tendsto.comp he) hr b hc hg hw
  have hI : IsInducing (fun d : Domain (p + c - 1) ↦ d.angle) := ⟨rfl⟩
  apply hI.tendsto_nhds_iff.mpr
  rw [tendsto_pi_nhds] at hx ⊢
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Function.comp_def, mergedAngle_zero]
    exact tendsto_const_nhds
  · have hcayley : Continuous boundaryCayleyAngle := by unfold boundaryCayleyAngle; fun_prop
    simpa only [mergedAngle_succ, finiteCoordinate_mergedDomain_eq_coordinateSplice, Function.comp_def] using
      hcayley.continuousAt.tendsto.comp (hx j)

end JainFirst.NativeInterface.V2.MarkedAffineSplice

