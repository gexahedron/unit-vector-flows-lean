module

public import JainFirst.Pairwise.PlaneHandleGlobalCover
import all JainFirst.Pairwise.PlaneHandle

/-! # The topology of the actual exterior pieces

The longitude exterior is the ordinary argument interval
`(-π+1, π-1)`. The meridian exterior is cut out by `|h| > 1/4`.
These are descriptions of the original closed-disk cutoff used to define
the surgery surface.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder

set_option backward.isDefEq.respectTransparency false

local notation "A" => (ℂ × (heightDomain × Circle))

theorem planeHandleCore_height_bound {b : heightDomain × Circle}
    (hb : b ∈ planeHandleCore) : |(b.1 : ℝ)| ≤ 1 / 4 := by
  obtain ⟨w, rfl⟩ := hb
  have hw : ‖w.val‖ ≤ 1 / 2 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using w.property
  have hi := (Complex.abs_im_le_norm w.val).trans hw
  change |w.val.im / 2| ≤ 1 / 4
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem surgeryMeridian_mem_core_iff (h : heightDomain) :
    surgeryMeridian h ∈ planeHandleCore ↔ |(h : ℝ)| ≤ 1 / 4 := by
  constructor
  · exact planeHandleCore_height_bound
  · intro hh
    let w : Metric.closedBall (0 : ℂ) (1 / 2) :=
      ⟨((2 * (h : ℝ) : ℝ) : ℂ) * Complex.I, by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith⟩
    refine ⟨w, Prod.ext (Subtype.ext ?_) ?_⟩
    · change ((((2 * (h : ℝ) : ℝ) : ℂ) * Complex.I).im / 2) = (h : ℝ)
      simp
    · change Circle.exp (Real.pi + 2 * ((((2 * (h : ℝ) : ℝ) : ℂ) * Complex.I).re)) = -1
      simpa using planeHandle_circleExp_pi

theorem surgeryEquator_mem_core_iff (c : Circle) :
    surgeryEquator c ∈ planeHandleCore ↔
      ∃ x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), Circle.exp (Real.pi + 2 * x) = c := by
  constructor
  · rintro ⟨w, hw⟩
    have hn : ‖w.val‖ ≤ 1 / 2 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using w.property
    refine ⟨w.val.re, ?_, congrArg Prod.snd hw⟩
    exact abs_le.mp ((Complex.abs_re_le_norm w.val).trans hn)
  · rintro ⟨x, hx, hc⟩
    let w : Metric.closedBall (0 : ℂ) (1 / 2) := ⟨(x : ℂ), by
      simpa [Metric.mem_closedBall, dist_zero_right] using (abs_le.mpr hx)⟩
    exact ⟨w, Prod.ext (Subtype.ext (by change (0 : ℝ) / 2 = 0; norm_num)) hc⟩

/-- The complementary longitude arc has the indicated ordinary argument bounds. -/
theorem surgeryEquator_exp_not_mem_core_iff {θ : ℝ}
    (hθ₀ : -Real.pi < θ) (hθ₁ : θ ≤ Real.pi) :
    surgeryEquator (Circle.exp θ) ∉ planeHandleCore ↔ |θ| < Real.pi - 1 := by
  rw [surgeryEquator_mem_core_iff]
  constructor
  · intro hn
    by_contra h
    have hbound : Real.pi - 1 ≤ |θ| := le_of_not_gt h
    apply hn
    by_cases hθ : 0 ≤ θ
    · rw [abs_of_nonneg hθ] at hbound
      refine ⟨(θ - Real.pi) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      congr 1
      ring
    · have hneg : θ < 0 := lt_of_not_ge hθ
      rw [abs_of_neg hneg] at hbound
      refine ⟨(θ + Real.pi) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [show Real.pi + 2 * ((θ + Real.pi) / 2) = θ + 2 * Real.pi by ring,
        Circle.exp_add_two_pi]
  · intro hθ
    rintro ⟨x, hx, he⟩
    have hx' : Real.pi + 2 * x ∈ Ico 0 (2 * Real.pi) := by
      constructor <;> linarith [hx.1, hx.2, Real.pi_gt_three]
    have hinj := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by linarith)
    by_cases hnonneg : 0 ≤ θ
    · have heq := hinj hx' (show θ ∈ Ico 0 (2 * Real.pi) from
        ⟨hnonneg, by linarith [Real.pi_pos]⟩) he
      linarith [(abs_lt.mp hθ).2, hx.1]
    · have hneg : θ < 0 := lt_of_not_ge hnonneg
      have heq := hinj hx' (show θ + 2 * Real.pi ∈ Ico 0 (2 * Real.pi) from
        ⟨by linarith [Real.pi_pos], by linarith⟩)
        (he.trans (Circle.exp_add_two_pi θ).symm)
      linarith [(abs_lt.mp hθ).1, hx.2]

theorem surgeryEquator_not_mem_core_iff_arg (c : Circle) :
    surgeryEquator c ∉ planeHandleCore ↔ |Complex.arg (c : ℂ)| < Real.pi - 1 := by
  simpa only [Circle.exp_arg] using surgeryEquator_exp_not_mem_core_iff
    (Complex.neg_pi_lt_arg (c : ℂ)) (Complex.arg_le_pi (c : ℂ))

/-- The actual complementary longitude arc. -/
def traceExteriorCircle : Opens Circle :=
  ⟨{c | surgeryEquator c ∉ planeHandleCore},
    isClosed_planeHandleCore.isOpen_compl.preimage surgeryEquator_isClosedEmbedding.continuous⟩

theorem traceExteriorCircle_mem_slit (c : traceExteriorCircle) : c.val ∈ traceCircleSlit := by
  have h := (surgeryEquator_not_mem_core_iff_arg c.val).mp c.property
  have he := traceCircleSlit_exp_mem
    (show Complex.arg (c.val : ℂ) ∈ Ioo (-Real.pi) Real.pi from
      ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩)
  simpa only [Circle.exp_arg] using he

/-- The argument coordinate is a homeomorphism for the actual exterior arc. -/
def traceExteriorCircleAngle :
    traceExteriorCircle ≃ₜ Ioo (-(Real.pi - 1)) (Real.pi - 1) where
  toFun c := ⟨Complex.arg (c.val : ℂ),
    abs_lt.mp ((surgeryEquator_not_mem_core_iff_arg c.val).mp c.property)⟩
  invFun θ := ⟨Circle.exp θ,
    (surgeryEquator_exp_not_mem_core_iff
      (by linarith [θ.property.1]) (by linarith [θ.property.2])).mpr
      (abs_lt.mpr θ.property)⟩
  left_inv c := Subtype.ext (Circle.exp_arg c.val)
  right_inv θ := Subtype.ext (Circle.arg_exp
    (by linarith [θ.property.1]) (by linarith [θ.property.2]))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro c
    have hc : Continuous (fun x : traceExteriorCircle => (x.val : ℂ)) := by fun_prop
    exact (Complex.continuousAt_arg (traceCircleSlit_mem_slitPlane
      ⟨c.val, traceExteriorCircle_mem_slit c⟩)).comp (x := c) hc.continuousAt
  continuous_invFun := by fun_prop

theorem traceExteriorCircle_contractible : ContractibleSpace traceExteriorCircle := by
  let : ContractibleSpace (Ioo (-(Real.pi - 1)) (Real.pi - 1)) :=
    (convex_Ioo (-(Real.pi - 1)) (Real.pi - 1)).contractibleSpace
      ⟨0, by constructor <;> linarith [Real.pi_gt_three]⟩
  exact traceExteriorCircleAngle.contractibleSpace

/-- The existing exterior product, now regarded as a map into the actual surface. -/
def traceEquatorExteriorMap {R : ℝ} (hR : 0 < R) :
    C(ℝ × traceExteriorCircle, planeHandle hR) where
  toFun p := ⟨equatorTraceProduct R (p.1, p.2.val),
    Or.inr ⟨Or.inl (mem_range_self _), p.2.property⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (equatorTraceProduct_isClosedEmbedding hR).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem traceEquatorExteriorMap_range {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    range (traceEquatorExteriorMap hR) = traceCoverEquator hR := by
  ext p
  constructor
  · rintro ⟨⟨q, c⟩, rfl⟩
    refine ⟨c.property, ?_⟩
    change c.val ≠ -1
    exact mem_range_equatorTraceProduct_longitude_ne
      (p := equatorTraceProduct R (q, c.val)) ⟨(q, c.val), rfl⟩ c.property
  · intro hp
    rcases (mem_planeHandle_outside_core_iff hR (by linarith) hp.1).mp p.property with
        ⟨⟨q, c⟩, he⟩ | ⟨q, he⟩
    · have hc : surgeryEquator c ∉ planeHandleCore := by
        change (equatorTraceProduct R (q, c)).2 ∉ planeHandleCore
        rw [he]
        exact hp.1
      exact ⟨(q, ⟨c, hc⟩), Subtype.ext he⟩
    · exact False.elim (hp.2 (by rw [← he]; rfl))

theorem traceEquatorExteriorMap_isOpenEmbedding {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) : IsOpenEmbedding (traceEquatorExteriorMap hR) := by
  refine ⟨?_, ?_⟩
  · apply IsEmbedding.subtypeVal.of_comp_iff.mp
    exact (equatorTraceProduct_isClosedEmbedding hR).isEmbedding.comp
      (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  · rw [traceEquatorExteriorMap_range hR hsmall]
    exact traceCoverEquator_isOpen hR

def traceEquatorExteriorHomeomorph {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    (ℝ × traceExteriorCircle) ≃ₜ traceCoverEquator hR :=
  (traceEquatorExteriorMap_isOpenEmbedding hR hsmall).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (traceEquatorExteriorMap_range hR hsmall))

theorem traceCoverEquator_contractible {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    ContractibleSpace (traceCoverEquator hR) := by
  let := traceExteriorCircle_contractible
  exact (traceEquatorExteriorHomeomorph hR hsmall).symm.contractibleSpace

/-- A signed meridian interval, with the original height coordinate. -/
def traceSignedHeight (sign : ℝ) : Opens ℝ :=
  ⟨Ioo (-1 : ℝ) 1 ∩ {h | 1 / 4 < sign * h},
    isOpen_Ioo.inter (isOpen_lt continuous_const (by fun_prop))⟩

theorem traceSignedHeight_contractible {sign : ℝ} (hsign : sign ^ 2 = 1) :
    ContractibleSpace (traceSignedHeight sign) := by
  have hc : Convex ℝ (Ioo (-1 : ℝ) 1 ∩ {h : ℝ | 1 / 4 < sign * h}) := by
    refine (convex_Ioo (-1 : ℝ) 1).inter ?_
    intro x hx y hy a b ha hb hab
    change 1 / 4 < sign * (a * x + b * y)
    change 1 / 4 < sign * x at hx
    change 1 / 4 < sign * y at hy
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      simpa [hb0, ha1] using hx
    · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      nlinarith [mul_nonneg ha (le_of_lt (sub_pos.mpr hx)),
        mul_pos hbpos (sub_pos.mpr hy)]
  apply hc.contractibleSpace
  refine ⟨sign / 2, ?_⟩
  rcases sq_eq_one_iff.mp hsign with rfl | rfl <;> norm_num [traceSignedHeight]

def traceSignedHeightInclusion (sign : ℝ) : C(traceSignedHeight sign, heightDomain) where
  toFun h := ⟨h.val, h.property.1⟩
  continuous_toFun := by fun_prop

theorem traceSignedHeightInclusion_isEmbedding (sign : ℝ) :
    IsEmbedding (traceSignedHeightInclusion sign) := by
  apply IsEmbedding.of_comp (traceSignedHeightInclusion sign).continuous continuous_subtype_val
  exact IsEmbedding.subtypeVal

theorem traceSignedHeight_abs_gt {sign : ℝ} (hsign : sign ^ 2 = 1)
    {h : ℝ} (hh : 1 / 4 < sign * h) : 1 / 4 < |h| := by
  have ha : |sign| = 1 := by nlinarith [sq_abs sign, abs_nonneg sign]
  exact hh.trans_le (by simpa only [abs_mul, ha, one_mul] using le_abs_self (sign * h))

/-- Each signed exterior is an open subset of the actual reduced surface. -/
def traceCoverSignedMeridian {R : ℝ} (hR : 0 < R) (sign : ℝ) : Set (planeHandle hR) :=
  {p | 1 / 4 < sign * (p.val.2.1 : ℝ)}

theorem traceCoverSignedMeridian_isOpen {R : ℝ} (hR : 0 < R) (sign : ℝ) :
    IsOpen (traceCoverSignedMeridian hR sign) :=
  isOpen_lt continuous_const (by fun_prop)

def traceMeridianExteriorMap {R sign : ℝ} (hR : 0 < R) (hsign : sign ^ 2 = 1) :
    C(ℝ × traceSignedHeight sign, planeHandle hR) where
  toFun p := ⟨meridianTraceProduct R (p.1, traceSignedHeightInclusion sign p.2),
    Or.inr ⟨Or.inr (mem_range_self _), by
      apply (surgeryMeridian_mem_core_iff _).not.mpr
      exact not_le_of_gt (traceSignedHeight_abs_gt hsign p.2.property.2)⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (meridianTraceProduct_isClosedEmbedding hR).continuous.comp
      (continuous_fst.prodMk ((traceSignedHeightInclusion sign).continuous.comp continuous_snd))

theorem traceMeridianExteriorMap_range {R sign : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hsign : sign ^ 2 = 1) :
    range (traceMeridianExteriorMap hR hsign) = traceCoverSignedMeridian hR sign := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact q.2.property.2
  · intro hp
    have hh : 1 / 4 < |(p.val.2.1 : ℝ)| := traceSignedHeight_abs_gt hsign hp
    have hk : p.val.2 ∉ planeHandleCore := fun hk =>
      (not_le_of_gt hh) (planeHandleCore_height_bound hk)
    rcases (mem_planeHandle_outside_core_iff hR (by linarith) hk).mp p.property with
        ⟨q, he⟩ | ⟨⟨q, h⟩, he⟩
    · have hzero : (p.val.2.1 : ℝ) = 0 := by rw [← he]; rfl
      change 1 / 4 < sign * (p.val.2.1 : ℝ) at hp
      rw [hzero, mul_zero] at hp
      norm_num at hp
    · have hc : (h : ℝ) ∈ traceSignedHeight sign := by
        refine ⟨h.property, ?_⟩
        change 1 / 4 < sign * (p.val.2.1 : ℝ) at hp
        rw [← he] at hp
        exact hp
      exact ⟨(q, ⟨h.val, hc⟩), Subtype.ext he⟩

theorem traceMeridianExteriorMap_isOpenEmbedding {R sign : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hsign : sign ^ 2 = 1) :
    IsOpenEmbedding (traceMeridianExteriorMap hR hsign) := by
  refine ⟨?_, ?_⟩
  · apply IsEmbedding.subtypeVal.of_comp_iff.mp
    exact (meridianTraceProduct_isClosedEmbedding hR).isEmbedding.comp
      (IsEmbedding.id.prodMap (traceSignedHeightInclusion_isEmbedding sign))
  · rw [traceMeridianExteriorMap_range hR hsmall hsign]
    exact traceCoverSignedMeridian_isOpen hR sign

def traceMeridianExteriorHomeomorph {R sign : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hsign : sign ^ 2 = 1) :
    (ℝ × traceSignedHeight sign) ≃ₜ traceCoverSignedMeridian hR sign :=
  (traceMeridianExteriorMap_isOpenEmbedding hR hsmall hsign).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (traceMeridianExteriorMap_range hR hsmall hsign))

theorem traceCoverSignedMeridian_contractible {R sign : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hsign : sign ^ 2 = 1) :
    ContractibleSpace (traceCoverSignedMeridian hR sign) := by
  let := traceSignedHeight_contractible hsign
  exact (traceMeridianExteriorHomeomorph hR hsmall hsign).symm.contractibleSpace

theorem traceCoverMeridian_eq_signed_union {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    traceCoverMeridian hR = traceCoverSignedMeridian hR 1 ∪ traceCoverSignedMeridian hR (-1) := by
  ext p
  constructor
  · intro hp
    rcases (mem_planeHandle_outside_core_iff hR (by linarith) hp.1).mp p.property with
        ⟨q, he⟩ | ⟨q, he⟩
    · exact False.elim (hp.2 (by rw [← he]; rfl))
    · have hh : 1 / 4 < |(p.val.2.1 : ℝ)| := by
        have hk := hp.1
        rw [← he] at hk ⊢
        exact lt_of_not_ge ((surgeryMeridian_mem_core_iff q.2).not.mp hk)
      rcases lt_abs.mp hh with h | h
      · exact Or.inl (by change 1 / 4 < 1 * (p.val.2.1 : ℝ); simpa using h)
      · exact Or.inr (by change 1 / 4 < -1 * (p.val.2.1 : ℝ); simpa using h)
  · rintro (hp | hp)
    all_goals
      have hh : 1 / 4 < |(p.val.2.1 : ℝ)| :=
        traceSignedHeight_abs_gt (by norm_num) hp
      refine ⟨fun hk => (not_le_of_gt hh) (planeHandleCore_height_bound hk), ?_⟩
      intro hz
      rw [hz, abs_zero] at hh
      norm_num at hh

theorem traceCover_signed_disjoint {R : ℝ} (hR : 0 < R) :
    Disjoint (traceCoverSignedMeridian hR 1) (traceCoverSignedMeridian hR (-1)) := by
  rw [Set.disjoint_left]
  intro p hp hn
  change 1 / 4 < 1 * (p.val.2.1 : ℝ) at hp
  change 1 / 4 < -1 * (p.val.2.1 : ℝ) at hn
  linarith

/-- Four actual open sets cover the reduced surface; all three exterior
pieces have explicit contractible product parametrizations. -/
theorem traceCover_four_union {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    traceCoverLocal hR hsmall ∪ traceCoverEquator hR ∪
      (traceCoverSignedMeridian hR 1 ∪ traceCoverSignedMeridian hR (-1)) = univ := by
  rw [← traceCoverMeridian_eq_signed_union hR hsmall]
  exact traceCover_union hR hsmall

end JainFirst.Pairwise.GraphTrace
