module

public import JainFirst.Pairwise.CompletedTraceEnds

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open RoundedAbsoluteValue

set_option backward.isDefEq.respectTransparency false

/-- The Euclidean radius used to recover the two incoming sheets. -/
def incomingRadius (z : TraceBase) : ℝ := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)

theorem incomingRadius_sq (z : TraceBase) :
    incomingRadius z ^ 2 = z.1 ^ 2 + z.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem incomingRadius_pos (z : TraceBase) (hz : 0 < z.1) : 0 < incomingRadius z := by
  apply Real.sqrt_pos.mpr
  nlinarith [sq_nonneg z.2]

theorem incomingRadius_fst_le (z : TraceBase) : z.1 ≤ incomingRadius z := by
  have hr := Real.sqrt_nonneg (z.1 ^ 2 + z.2 ^ 2)
  have hs := incomingRadius_sq z
  dsimp only [incomingRadius] at hs ⊢
  nlinarith [sq_nonneg z.2]

/-- The common base half-plane on both straight incoming ends. -/
def incomingEndDomain (R : ℝ) : Opens TraceBase :=
  ⟨{z | 5 * R < z.1}, isOpen_lt continuous_const continuous_fst⟩

theorem incomingEndDomain_lower (R : ℝ) (z : incomingEndDomain R) :
    5 * R < (z : TraceBase).1 := z.property

/-- Actual circular coordinates on either incoming sheet. -/
def incomingCirclePoint (κ : ℝ) (hκ : κ ^ 2 = 1) (z : TraceBase)
    (hz : 0 < z.1) : Circle :=
  ⟨⟨z.1 / incomingRadius z, κ * z.2 / incomingRadius z⟩,
    mem_sphere_zero_iff_norm.mpr (by
      have hr := (incomingRadius_pos z hz).ne'
      have hs := incomingRadius_sq z
      have he : Complex.normSq
          (⟨z.1 / incomingRadius z, κ * z.2 / incomingRadius z⟩ : ℂ) = 1 := by
        simp only [Complex.normSq_apply]
        field_simp [hr]
        nlinarith [congrArg (fun x : ℝ => x * z.2 ^ 2) hκ]
      rw [Complex.normSq_eq_norm_sq] at he
      nlinarith [norm_nonneg
        (⟨z.1 / incomingRadius z, κ * z.2 / incomingRadius z⟩ : ℂ)])⟩

/-- Polar coordinates give actual points of the single completed source. -/
def incomingTraceCoordinates {R : ℝ} (hR : 0 < R) (κ : ℝ) (hκ : κ ^ 2 = 1)
    (z : incomingEndDomain R) : completedTraceDomain :=
  ⟨(κ * incomingRadius z,
      incomingCirclePoint κ hκ z (by linarith [incomingEndDomain_lower R z])), by
    have hp : 0 < (z : TraceBase).1 / incomingRadius z :=
      div_pos (by linarith [incomingEndDomain_lower R z])
        (incomingRadius_pos z (by linarith [incomingEndDomain_lower R z]))
    change -1 < (z : TraceBase).1 / incomingRadius z
    linarith⟩

theorem incomingTraceCoordinates_time_abs {R : ℝ} (hR : 0 < R)
    (κ : ℝ) (hκ : κ ^ 2 = 1) (z : incomingEndDomain R) :
    |(incomingTraceCoordinates hR κ hκ z).val.1| = incomingRadius z := by
  have hr := (incomingRadius_pos z (by linarith [incomingEndDomain_lower R z])).le
  rcases sq_eq_one_iff.mp hκ with rfl | rfl <;>
    simp [incomingTraceCoordinates, abs_of_nonneg hr]

theorem incomingTraceCoordinates_time_large {R : ℝ} (hR : 0 < R)
    (κ : ℝ) (hκ : κ ^ 2 = 1) (z : incomingEndDomain R) :
    R < |(incomingTraceCoordinates hR κ hκ z).val.1| := by
  rw [incomingTraceCoordinates_time_abs]
  have hf := incomingRadius_fst_le (z : TraceBase)
  linarith [incomingEndDomain_lower R z]

theorem incomingTraceCoordinates_re_pos {R : ℝ} (hR : 0 < R)
    (κ : ℝ) (hκ : κ ^ 2 = 1) (z : incomingEndDomain R) :
    0 < ((incomingTraceCoordinates hR κ hκ z).val.2 : ℂ).re := by
  exact div_pos (by linarith [incomingEndDomain_lower R z])
    (incomingRadius_pos z (by linarith [incomingEndDomain_lower R z]))

/-- The retained base coordinates recover the supplied point exactly. -/
theorem incomingTraceCoordinates_base {R : ℝ} (hR : 0 < R)
    (κ : ℝ) (hκ : κ ^ 2 = 1) (z : incomingEndDomain R) :
    stretchedHandleBase R (incomingTraceCoordinates hR κ hκ z) = z := by
  rw [stretchedHandleBase_unchanged R _
    (by linarith [incomingTraceCoordinates_re_pos hR κ hκ z])]
  have hf := scaled_eq_abs_of_radius_le hR
    (incomingTraceCoordinates_time_large hR κ hκ z).le
  rw [incomingTraceCoordinates_time_abs] at hf
  have hr := (incomingRadius_pos z (by linarith [incomingEndDomain_lower R z])).ne'
  apply Prod.ext
  · change ((z : TraceBase).1 / incomingRadius z) *
      scaled R (incomingTraceCoordinates hR κ hκ z).val.1 = (z : TraceBase).1
    rw [hf]
    exact div_mul_cancel₀ _ hr
  · change (κ * (z : TraceBase).2 / incomingRadius z) *
      (κ * incomingRadius z) = (z : TraceBase).2
    field_simp
    nlinarith [congrArg (fun x : ℝ => x * (z : TraceBase).2) hκ]

theorem incomingTraceCoordinates_endSign {R : ℝ} (hR : 0 < R)
    (κ : ℝ) (hκ : κ ^ 2 = 1) (z : incomingEndDomain R) :
    roundedHandleEndSign (incomingTraceCoordinates hR κ hκ z) = κ := by
  apply roundedHandleEndSign_eq_of_tail hR κ hκ
  change R ≤ κ * (κ * incomingRadius z)
  have hr := incomingRadius_fst_le (z : TraceBase)
  have he : κ * (κ * incomingRadius z) = incomingRadius z := by
    nlinarith [congrArg (fun x : ℝ => x * incomingRadius z) hκ]
  rw [he]
  linarith [incomingEndDomain_lower R z]

/-- On each complete incoming half-plane the completed map is literally the
horizontal planar factor times the corresponding original coordinate axis. -/
theorem completedLocalTrace_incoming_coordinates {R : ℝ} (hR : 0 < R)
    (κ : ℝ) (hκ : κ ^ 2 = 1) {ν : ℂ} (hν : ν.re = -ν.im)
    (z : incomingEndDomain R) :
    completedLocalTrace R ν (incomingTraceCoordinates hR κ hκ z) =
      ((⟨-ν.im * (2 * (z : TraceBase).1 - 4 * R * (κ + 1)),
          4 * R * (κ + 1) * ν.im⟩ : ℂ),
        ν * (((κ * (z : TraceBase).2 : ℝ) : ℂ) -
          Complex.I * ((z : TraceBase).2 : ℂ))) := by
  have hq : 5 * R < (stretchedHandleBase R (incomingTraceCoordinates hR κ hκ z)).1 := by
    rw [incomingTraceCoordinates_base]
    exact z.property
  rw [completedLocalTrace_incoming_horizontal hR hν _ hq,
    incomingTraceCoordinates_base, incomingTraceCoordinates_endSign]

/-- The displayed polar coordinates recover every point of either incoming end. -/
theorem incomingTraceCoordinates_inverse {R : ℝ} (hR : 0 < R)
    (p : completedTraceDomain) (hp : 5 * R < (stretchedHandleBase R p).1) :
    incomingTraceCoordinates hR (roundedHandleEndSign p) (roundedHandleEndSign_sq p)
      ⟨stretchedHandleBase R p, hp⟩ = p := by
  apply completedLocalTrace_injective hR (ν := 1 - Complex.I) (by
    intro h
    have he := congrArg Complex.im h
    norm_num at he)
  rw [completedLocalTrace_incoming_coordinates hR _ _ (by simp),
    completedLocalTrace_incoming_horizontal hR (by simp) p hp]

theorem continuous_incomingTraceCoordinates {R : ℝ} (hR : 0 < R)
    (κ : ℝ) (hκ : κ ^ 2 = 1) : Continuous (incomingTraceCoordinates hR κ hκ) := by
  have hr : Continuous (fun z : incomingEndDomain R => incomingRadius z) := by
    unfold incomingRadius
    fun_prop
  have hn (z : incomingEndDomain R) : incomingRadius z ≠ 0 :=
    (incomingRadius_pos z (by linarith [incomingEndDomain_lower R z])).ne'
  apply Continuous.subtype_mk
  apply Continuous.prodMk (continuous_const.mul hr)
  apply Continuous.subtype_mk
  have hq : Continuous (fun z : incomingEndDomain R =>
      (z : TraceBase).1 / incomingRadius z) := continuous_subtype_val.fst.div hr hn
  have ht : Continuous (fun z : incomingEndDomain R =>
      κ * (z : TraceBase).2 / incomingRadius z) :=
    (continuous_const.mul continuous_subtype_val.snd).div hr hn
  convert (Complex.continuous_ofReal.comp hq).add
    ((Complex.continuous_ofReal.comp ht).mul
      (continuous_const : Continuous (fun _ : incomingEndDomain R => Complex.I))) using 1
  funext z
  apply Complex.ext <;> simp

/-- One actual incoming source component, selected by its time sign. -/
def incomingSheetDomain (R κ : ℝ) : Opens completedTraceDomain :=
  ⟨{p | 5 * R < (stretchedHandleBase R p).1 ∧ 0 < κ * p.val.1}, by
    have hq : IsOpen {p : completedTraceDomain | 5 * R < (stretchedHandleBase R p).1} :=
      isOpen_lt continuous_const (continuous_stretchedHandleBase R).fst
    have ht : IsOpen {p : completedTraceDomain | 0 < κ * p.val.1} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_subtype_val.fst)
    exact hq.inter ht⟩

theorem incomingTraceCoordinates_mem_sheet {R : ℝ} (hR : 0 < R)
    (κ : ℝ) (hκ : κ ^ 2 = 1) (z : incomingEndDomain R) :
    incomingTraceCoordinates hR κ hκ z ∈ incomingSheetDomain R κ := by
  refine ⟨?_, ?_⟩
  · rw [incomingTraceCoordinates_base]
    exact z.property
  · change 0 < κ * (κ * incomingRadius z)
    have hr := incomingRadius_pos z (by linarith [incomingEndDomain_lower R z])
    nlinarith [congrArg (fun x : ℝ => x * incomingRadius z) hκ]

theorem incomingSheet_endSign {R κ : ℝ} (hκ : κ ^ 2 = 1)
    (p : incomingSheetDomain R κ) : roundedHandleEndSign p.val = κ := by
  have hp : 0 < κ * p.val.val.1 := p.property.2
  rcases sq_eq_one_iff.mp hκ with rfl | rfl
  · have ht : ¬ p.val.val.1 < 0 := by linarith
    simp only [roundedHandleEndSign, ht, ite_false]
  · have ht : p.val.val.1 < 0 := by linarith
    simp only [roundedHandleEndSign, ht, ite_true]

/-- Each straight incoming end is the ordinary base half-plane, with an
explicit inverse. This identifies the source, not merely its ambient image. -/
def incomingSheetHomeomorph {R : ℝ} (hR : 0 < R) (κ : ℝ) (hκ : κ ^ 2 = 1) :
    incomingEndDomain R ≃ₜ incomingSheetDomain R κ where
  toFun := fun z => ⟨incomingTraceCoordinates hR κ hκ z,
    incomingTraceCoordinates_mem_sheet hR κ hκ z⟩
  invFun := fun p => ⟨stretchedHandleBase R p.val, p.property.1⟩
  left_inv := fun z => Subtype.ext (incomingTraceCoordinates_base hR κ hκ z)
  right_inv := by
    intro p
    apply Subtype.ext
    have he := incomingTraceCoordinates_inverse hR p.val p.property.1
    have hs := incomingSheet_endSign hκ p
    simpa only [hs] using he
  continuous_toFun := (continuous_incomingTraceCoordinates hR κ hκ).subtype_mk _
  continuous_invFun :=
    ((continuous_stretchedHandleBase R).comp continuous_subtype_val).subtype_mk _

end JainFirst.Pairwise.GraphTrace
