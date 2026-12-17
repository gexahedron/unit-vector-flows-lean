module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Newton--Picard correction in a transverse slice

For an equation `f : E → F`, a right inverse `Q` to its linearization `D` specifies the slice
`range Q`. A quadratic remainder bound makes the frozen Newton map a contraction on a small
closed ball. The correction is a zero, is unique in this slice and ball, and is the limit of
the iterates starting at zero. Uniqueness on the whole source would be false when `D` has kernel.

The quadratic estimate follows from a pointwise bound on the variation of the derivative.
For strip gluing, the Banach spaces are the section and equation spaces in a boundary-preserving
Sobolev chart. Construction of that chart and its uniform derivative bound remain geometric work.
-/

public noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace JainFirst.StripGluing

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The nonlinear remainder after removing the value and the proposed linearization at zero. -/
@[expose] def remainder (f : E → F) (D : E →L[ℝ] F) (x : E) : F := f x - f 0 - D x

/-- The remainder vanishes at zero. -/
@[simp] theorem remainder_zero (f : E → F) (D : E →L[ℝ] F) : remainder f D 0 = 0 := by
  simp [remainder]

/-- A derivative varying at most linearly from `D` gives the quadratic difference estimate
on a closed ball. In particular, `D` need not be supplied as an unproved differentiability field.
-/
theorem quadratic_estimate_of_derivative_bound {f : E → F} {D : E →L[ℝ] F} {C r : ℝ}
    (hC : 0 ≤ C)
    (hf : ∀ z ∈ closedBall (0 : E) r, DifferentiableAt ℝ f z)
    (hderiv : ∀ z ∈ closedBall (0 : E) r, ‖fderiv ℝ f z - D‖ ≤ C * ‖z‖)
    {x y : E} (hx : x ∈ closedBall (0 : E) r) (hy : y ∈ closedBall (0 : E) r) :
    ‖remainder f D x - remainder f D y‖ ≤ C * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  let s := closedBall (0 : E) r ∩ closedBall (0 : E) (‖x‖ + ‖y‖)
  have hs : Convex ℝ s := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have hxs : x ∈ s := ⟨hx, by
    simpa only [mem_closedBall, dist_zero_right] using le_add_of_nonneg_right (norm_nonneg y)⟩
  have hys : y ∈ s := ⟨hy, by
    simpa only [mem_closedBall, dist_zero_right] using le_add_of_nonneg_left (norm_nonneg x)⟩
  have hd : ∀ z ∈ s, HasFDerivWithinAt (remainder f D) (fderiv ℝ f z - D) s z := by
    intro z hz
    change HasFDerivWithinAt ((fun w ↦ f w - f 0) - ⇑D) _ s z
    exact (((hf z hz.1).hasFDerivAt.sub_const (f 0)).sub D.hasFDerivAt).hasFDerivWithinAt
  apply hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hd _ hys hxs
  intro z hz
  exact (hderiv z hz.1).trans (mul_le_mul_of_nonneg_left
    (by simpa only [mem_closedBall, dist_zero_right] using hz.2) hC)

/-- The quadratic difference estimate controls the remainder by `C ‖x‖²` on the ball. -/
theorem norm_remainder_le {f : E → F} {D : E →L[ℝ] F} {C r : ℝ} (hr : 0 ≤ r)
    (hquadratic : ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ‖remainder f D x - remainder f D y‖ ≤ C * (‖x‖ + ‖y‖) * ‖x - y‖)
    {x : E} (hx : x ∈ closedBall (0 : E) r) :
    ‖remainder f D x‖ ≤ C * ‖x‖ ^ 2 := by
  simpa [pow_two, mul_assoc] using hquadratic x hx 0 (by simpa using hr)

/-- The frozen Newton map with zero component along the kernel of `D`. -/
@[expose] def picardMap (f : E → F) (D : E →L[ℝ] F) (Q : F →L[ℝ] E) (x : E) : E :=
  -Q (f 0 + remainder f D x)

/-- At zero the Newton map is the negative right inverse applied to the defect. -/
@[simp] theorem picardMap_zero (f : E → F) (D : E →L[ℝ] F) (Q : F →L[ℝ] E) :
    picardMap f D Q 0 = -Q (f 0) := by simp [picardMap]

private theorem picardMap_sub (f : E → F) (D : E →L[ℝ] F) (Q : F →L[ℝ] E) (x y : E) :
    picardMap f D Q x - picardMap f D Q y =
      -Q (remainder f D x - remainder f D y) := by
  simp only [picardMap, map_add, map_sub]
  abel

private theorem picardMap_lipschitz {f : E → F} {D : E →L[ℝ] F} {Q : F →L[ℝ] E}
    {B C r : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hQ : ‖Q‖ ≤ B)
    (hsmall : 4 * B * C * r ≤ 1)
    (hquadratic : ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ‖remainder f D x - remainder f D y‖ ≤ C * (‖x‖ + ‖y‖) * ‖x - y‖)
    {x y : E} (hx : x ∈ closedBall (0 : E) r) (hy : y ∈ closedBall (0 : E) r) :
    ‖picardMap f D Q x - picardMap f D Q y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
  have hx' : ‖x‖ ≤ r := by simpa using hx
  have hy' : ‖y‖ ≤ r := by simpa using hy
  have hcoeff : B * C * (‖x‖ + ‖y‖) ≤ 1 / 2 := by
    calc
      B * C * (‖x‖ + ‖y‖) ≤ B * C * (r + r) := by gcongr
      _ ≤ 1 / 2 := by nlinarith
  rw [picardMap_sub, norm_neg]
  calc
    ‖Q (remainder f D x - remainder f D y)‖ ≤
        B * ‖remainder f D x - remainder f D y‖ :=
      (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
    _ ≤ B * (C * (‖x‖ + ‖y‖) * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left (hquadratic x hx y hy) hB
    _ = (B * C * (‖x‖ + ‖y‖)) * ‖x - y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

/-- A bounded right inverse, a quadratic remainder and a small defect give a unique zero in
the transverse slice and closed ball. The correction has norm at most `2 B ‖f 0‖`, and the
Newton--Picard iterates from zero converge to it. The inequalities include all size conditions.
-/
theorem exists_unique_zero_in_slice [CompleteSpace E]
    (f : E → F) (D : E →L[ℝ] F) (Q : F →L[ℝ] E) {B C r : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hDQ : D.comp Q = ContinuousLinearMap.id ℝ F) (hQ : ‖Q‖ ≤ B)
    (hquadratic : ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ‖remainder f D x - remainder f D y‖ ≤ C * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hsmall : 4 * B * C * r ≤ 1) (hdefect : B * ‖f 0‖ ≤ r / 2) :
    ∃ x ∈ closedBall (0 : E) r, x ∈ Q.range ∧ f x = 0 ∧ ‖x‖ ≤ 2 * B * ‖f 0‖ ∧
      (∀ y ∈ closedBall (0 : E) r, y ∈ Q.range → f y = 0 → y = x) ∧
      Tendsto (fun n : ℕ ↦ (picardMap f D Q)^[n] 0) atTop (𝓝 x) := by
  have hzero : (0 : E) ∈ closedBall (0 : E) r := by simpa using hr
  have hLip {x y : E} (hx : x ∈ closedBall (0 : E) r) (hy : y ∈ closedBall (0 : E) r) :=
    picardMap_lipschitz hB hC hQ hsmall hquadratic hx hy
  have hnorm x (hx : x ∈ closedBall (0 : E) r) :
      ‖picardMap f D Q x‖ ≤ (1 / 2 : ℝ) * ‖x‖ + B * ‖f 0‖ := by
    calc
      ‖picardMap f D Q x‖ ≤
          ‖picardMap f D Q x - picardMap f D Q 0‖ + ‖picardMap f D Q 0‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ (1 / 2 : ℝ) * ‖x‖ + B * ‖f 0‖ := by
        gcongr
        · simpa using hLip hx hzero
        · simpa using (Q.le_opNorm (f 0)).trans
            (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
  have hmaps : MapsTo (picardMap f D Q) (closedBall (0 : E) r) (closedBall (0 : E) r) := by
    intro x hx
    have hx' : ‖x‖ ≤ r := by simpa using hx
    have hn := hnorm x hx
    simp only [mem_closedBall, dist_zero_right]
    linarith
  let T : closedBall (0 : E) r → closedBall (0 : E) r := fun x ↦ ⟨_, hmaps x.2⟩
  have hT : ContractingWith (1 / 2) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    simpa [Subtype.dist_eq, dist_eq_norm, T] using
      hLip x.2 y.2
  let z : closedBall (0 : E) r := ⟨0, hzero⟩
  let : Nonempty (closedBall (0 : E) r) := ⟨z⟩
  let : CompleteSpace (closedBall (0 : E) r) := isClosed_closedBall.completeSpace_coe
  let x := ContractingWith.fixedPoint T hT
  have hfix : picardMap f D Q (x : E) = (x : E) :=
    congrArg Subtype.val hT.fixedPoint_isFixedPt
  have hDQy y : D (Q y) = y := DFunLike.congr_fun hDQ y
  have hDx : -(f 0 + remainder f D (x : E)) = D (x : E) := by
    simpa only [picardMap, map_neg, hDQy] using congrArg D hfix
  have hfx : f (x : E) = 0 := by
    rw [show f (x : E) = f 0 + remainder f D (x : E) + D (x : E) by
      unfold remainder; abel, ← hDx, add_neg_cancel]
  have himage : (x : E) ∈ Q.range := by
    change ∃ η : F, Q η = (x : E)
    refine ⟨-(f 0 + remainder f D (x : E)), ?_⟩
    rw [map_neg]
    exact hfix
  have hxnorm : ‖(x : E)‖ ≤ 2 * B * ‖f 0‖ := by
    have hn := hnorm x x.2
    rw [hfix] at hn
    linarith
  refine ⟨x, x.2, himage, hfx, hxnorm, ?_, ?_⟩
  · intro y hy hyimage hyzero
    have hproj : Q (D y) = y := by
      obtain ⟨η, rfl⟩ := hyimage
      exact congrArg Q (hDQy η)
    have hyfix : picardMap f D Q y = y := by
      simp only [picardMap, remainder, hyzero, zero_sub, map_add, map_sub, map_neg, hproj]
      abel
    exact congrArg Subtype.val (hT.fixedPoint_unique (x := ⟨y, hy⟩) (Subtype.ext hyfix))
  · have hi n : ((T^[n] z : closedBall (0 : E) r) : E) =
        (picardMap f D Q)^[n] 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [iterate_succ_apply', T, ih]
    have ht := (continuous_subtype_val.tendsto x).comp (hT.tendsto_iterate_fixedPoint z)
    change Tendsto (fun n ↦ ((T^[n] z : closedBall (0 : E) r) : E)) atTop (𝓝 (x : E)) at ht
    simpa only [hi] using ht

end JainFirst.StripGluing
