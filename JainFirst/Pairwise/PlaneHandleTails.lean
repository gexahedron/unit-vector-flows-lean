module

public import JainFirst.Pairwise.HorizontalPlanarCaps
public import JainFirst.Pairwise.IncomingTraceCoordinates

/-! The exact exterior overlap of the completed plane handle. -/

@[expose] public noncomputable section

open Set Topology TauCeti

namespace JainFirst.Pairwise.GraphTrace

open RoundedAbsoluteValue

set_option backward.isDefEq.respectTransparency false

local notation "ν₀" => horizontalTraceRotation

private def traceSecond (ν : ℂ) (a t : ℝ) : ℂ :=
  ν * ((a : ℂ) - Complex.I * (t : ℂ))

private def tailSign (t : ℝ) : ℝ := roundedHandleEndSign (t, 1)

private theorem tailSign_sq (t : ℝ) : tailSign t ^ 2 = 1 :=
  roundedHandleEndSign_sq (t, 1)

private theorem tailSign_mul (t : ℝ) : tailSign t * t = |t| :=
  roundedHandleEndSign_mul (t, 1)

private theorem abs_of_sq_one {a : ℝ} (ha : a ^ 2 = 1) : |a| = 1 := by
  rcases sq_eq_one_iff.mp ha with rfl | rfl <;> norm_num

private theorem horizontalTraceRotation_norm : ‖ν₀‖ = 1 := by
  have h := horizontalTraceRotation_normSq
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg ν₀]

private theorem norm_traceSecond_le (a t : ℝ) : ‖traceSecond ν₀ a t‖ ≤ |a| + |t| := by
  rw [traceSecond, norm_mul, horizontalTraceRotation_norm, one_mul]
  simpa only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] using
    norm_sub_le (a : ℂ) (Complex.I * (t : ℂ))

private theorem norm_rounded_traceSecond_le {R σ : ℝ} (hR : 0 < R)
    (hσ : σ ^ 2 = 1) (t : ℝ) :
    ‖traceSecond ν₀ (σ * scaled R t) t‖ ≤ 2 * |t| + R / 2 := by
  have h := norm_traceSecond_le (σ * scaled R t) t
  rw [abs_mul, abs_of_sq_one hσ, one_mul, abs_of_pos (scaled_pos hR t)] at h
  linarith [roundedRadius_upper_bound hR t]

private theorem norm_rotatedRoundedHandle_snd_le {R : ℝ} (hR : 0 < R) (p : ℝ × Circle) :
    ‖(rotatedRoundedHandle R ν₀ p).2‖ ≤ 2 * |(roundedHandleBase R p).2| + R / 2 := by
  let c : ℝ := (p.2 : ℂ).im
  have hc : |c| ≤ 1 := (Complex.abs_im_le_norm (p.2 : ℂ)).trans_eq (Circle.norm_coe p.2)
  change ‖ν₀ * (((scaled R p.1 : ℂ) - Complex.I * (p.1 : ℂ)) * (c : ℂ))‖ ≤ _
  rw [← mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  change ‖traceSecond ν₀ (scaled R p.1) p.1‖ * |c| ≤ 2 * |c * p.1| + R / 2
  calc
    _ ≤ (2 * |p.1| + R / 2) * |c| := mul_le_mul_of_nonneg_right
      (by simpa only [one_mul] using norm_rounded_traceSecond_le hR (by norm_num : (1 : ℝ) ^ 2 = 1) p.1)
      (abs_nonneg c)
    _ ≤ _ := by
      rw [abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ R / 2)]

private theorem norm_horizontalIncomingHandle_snd_le {R : ℝ} (hR : 0 < R) (p : ℝ × Circle) :
    ‖(horizontalIncomingHandle R ν₀ p).2‖ ≤ 2 * |(roundedHandleBase R p).2| + R := by
  let z := roundedHandleBase R p
  by_cases houter : 2 * R < z.1
  · rw [horizontalIncomingHandle, ite_eq_left houter, horizontalIncomingProduct_formula hR]
    let κ := roundedHandleEndSign p
    change ‖traceSecond ν₀ (κ * z.2) z.2‖ ≤ _
    have h := norm_traceSecond_le (κ * z.2) z.2
    rw [abs_mul, abs_of_sq_one (roundedHandleEndSign_sq p), one_mul] at h
    linarith
  · rw [horizontalIncomingHandle, ite_eq_right houter]
    by_cases hmiddle : |z.1| < R / 6
    · rw [globalFlattenedHandle, ite_eq_left hmiddle]
      let σ := roundedHandleSign p
      let η := (concreteFlattenedGraph R σ (R / 8) 1 z).2 (0, 1)
      change ‖traceSecond ν₀ (σ * scaled R z.2 + η) z.2‖ ≤ 2 * |z.2| + R
      have hb : |η| < R / 4 := concreteFlattenedGraph_stays_in_band hR σ
        (roundedHandleSign_sq p) (R / 8) (by norm_num) le_rfl z (by linarith)
      have ha := abs_add_le (σ * scaled R z.2) η
      rw [abs_mul, abs_of_sq_one (roundedHandleSign_sq p), one_mul,
        abs_of_pos (scaled_pos hR z.2)] at ha
      linarith [norm_traceSecond_le (σ * scaled R z.2 + η) z.2, roundedRadius_upper_bound hR z.2]
    · rw [globalFlattenedHandle, ite_eq_right hmiddle]
      exact (norm_rotatedRoundedHandle_snd_le hR p).trans (by linarith)

/-- The actual second coordinate is bounded by the retained base coordinate and
one radius, uniformly across the outgoing, flattened and incoming regions. -/
theorem norm_completedLocalTrace_snd_le {R : ℝ} (hR : 0 < R) (p : completedTraceDomain) :
    ‖(completedLocalTrace R ν₀ p).2‖ ≤ 2 * |(stretchedHandleBase R p).2| + R := by
  change ‖(completedHandle R ν₀ p).2‖ ≤ _
  by_cases hp : (p.val.2 : ℂ).re < 0
  · have hq := stretchedHandleBase_first_neg hR p ⟨p.property, hp⟩
    rw [completedHandle_outgoing R ν₀ p hp, horizontalOutgoingGraph_product hR _ 1 ν₀ _ (by linarith)]
    exact (norm_rounded_traceSecond_le hR (roundedHandleSign_sq p)
      (stretchedHandleBase R p).2).trans (by linarith)
  · have hp' := le_of_not_gt hp
    rw [completedHandle_incoming R ν₀ p hp', stretchedHandleBase_unchanged R p (by linarith)]
    exact norm_horizontalIncomingHandle_snd_le hR p

private theorem horizontalOutgoingGraph_retained_tail {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (ν : ℂ) (z : TraceBase) (hq : z.1 < R / 4)
    (ht : R < |z.2|) :
    horizontalOutgoingGraph R σ ν z =
      (horizontalPlanarArc R (σ * tailSign z.2) ν z.1,
       traceSecond ν ((σ * tailSign z.2) * z.2) z.2) := by
  have htail : R < tailSign z.2 * z.2 := by rwa [tailSign_mul]
  rw [horizontalOutgoingGraph_on_tail hR σ _ hσ (tailSign_sq z.2) ν z hq htail,
    scaled_eq_abs_of_radius_le hR ht.le, ← tailSign_mul z.2, ← mul_assoc]
  rfl

private theorem roundedHandleSign_mul_tailSign {R : ℝ} (p : ℝ × Circle)
    (ht : (roundedHandleBase R p).2 ≠ 0) :
    roundedHandleSign p * tailSign (roundedHandleBase R p).2 = roundedHandleEndSign p := by
  let c : ℝ := (p.2 : ℂ).im
  change tailSign c * tailSign (c * p.1) = tailSign p.1
  have hc : tailSign c * |c| = c := by
    rw [← tailSign_mul c, ← mul_assoc, ← pow_two, tailSign_sq, one_mul]
  apply mul_right_cancel₀ ht
  calc
    _ = tailSign c * |c * p.1| := by
      change (tailSign c * tailSign (c * p.1)) * (c * p.1) = _
      rw [mul_assoc, tailSign_mul]
    _ = c * |p.1| := by rw [abs_mul, ← mul_assoc, hc]
    _ = _ := by
      change _ = tailSign p.1 * (c * p.1)
      rw [← tailSign_mul p.1]
      ring

private theorem horizontalIncomingHandle_retained_tail {R : ℝ} (hR : 0 < R)
    (ν : ℂ) (p : ℝ × Circle) (hq : 0 ≤ (roundedHandleBase R p).1)
    (ht : R < |(roundedHandleBase R p).2|) :
    horizontalIncomingHandle R ν p =
      (horizontalPlanarArc R (roundedHandleEndSign p) ν (roundedHandleBase R p).1,
       traceSecond ν (roundedHandleEndSign p * (roundedHandleBase R p).2) (roundedHandleBase R p).2) := by
  let z := roundedHandleBase R p
  by_cases hlarge : R / 8 < z.1
  · apply horizontalIncomingHandle_outer_tail hR _ (roundedHandleEndSign_sq p) ν p hlarge
    rw [roundedHandleEndSign_mul]
    have hc : |(p.2 : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm (p.2 : ℂ)).trans_eq (Circle.norm_coe p.2)
    have hb : |z.2| ≤ |p.1| := by
      change |(p.2 : ℂ).im * p.1| ≤ _
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hc (abs_nonneg p.1)).trans_eq (one_mul _)
    exact (ht.trans_le hb).le
  · have hsmall : z.1 < R / 6 := by linarith [le_of_not_gt hlarge]
    have ht₀ : z.2 ≠ 0 := by intro h; rw [h, abs_zero] at ht; linarith
    rw [horizontalIncomingHandle_outgoing_overlap hR ν p hq hsmall,
      horizontalOutgoingGraph_retained_tail hR _ (roundedHandleSign_sq p) ν z (by linarith) ht,
      roundedHandleSign_mul_tailSign p ht₀]

private theorem incoming_retained_tail_preimage {R : ℝ} (hR : 0 < R)
    (κ : ℝ) (hκ : κ ^ 2 = 1) (z : TraceBase) (hq : 0 ≤ z.1) (ht : R < |z.2|) :
    ∃ p : ℝ × Circle, 0 ≤ (p.2 : ℂ).re ∧ roundedHandleBase R p = z ∧
      roundedHandleEndSign p = κ := by
  let ρ := incomingRadius z
  have hr : R < ρ := ht.trans_le (Real.le_sqrt_of_sq_le (by
    rw [sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg z.1)))
  have hr₀ : 0 < ρ := hR.trans hr
  let c : Circle := ⟨⟨z.1 / ρ, κ * z.2 / ρ⟩, mem_sphere_zero_iff_norm.mpr (by
    have hs : ρ ^ 2 = z.1 ^ 2 + z.2 ^ 2 := incomingRadius_sq z
    have he : Complex.normSq (⟨z.1 / ρ, κ * z.2 / ρ⟩ : ℂ) = 1 := by
      simp only [Complex.normSq_apply]
      field_simp [hr₀.ne']
      nlinarith [congrArg (fun x : ℝ => x * z.2 ^ 2) hκ]
    rw [Complex.normSq_eq_norm_sq] at he
    nlinarith [norm_nonneg (⟨z.1 / ρ, κ * z.2 / ρ⟩ : ℂ)])⟩
  have hτ : |κ * ρ| = ρ := by rw [abs_mul, abs_of_sq_one hκ, one_mul, abs_of_pos hr₀]
  have hτlarge : R ≤ |κ * ρ| := by
    rw [hτ]
    exact hr.le
  refine ⟨(κ * ρ, c), div_nonneg hq hr₀.le, ?_, ?_⟩
  · apply Prod.ext
    · change z.1 / ρ * scaled R (κ * ρ) = z.1
      rw [scaled_eq_abs_of_radius_le hR hτlarge, hτ, div_mul_cancel₀ _ hr₀.ne']
    · change κ * z.2 / ρ * (κ * ρ) = z.2
      calc
        _ = (κ * z.2 / ρ * ρ) * κ := by ring
        _ = _ := by
          rw [div_mul_cancel₀ _ hr₀.ne']
          linear_combination z.2 * hκ
  · apply roundedHandleEndSign_eq_of_tail hR κ hκ
    change R ≤ κ * (κ * ρ)
    rw [← mul_assoc, ← pow_two, hκ, one_mul]
    exact hr.le

/-- Every prescribed planar and longitudinal coordinate on a straight tail has
an actual preimage in the completed source, with the retained base prescribed. -/
theorem completedLocalTrace_tail_preimage {R : ℝ} (hR : 0 < R)
    (κ : ℝ) (hκ : κ ^ 2 = 1) (ν : ℂ) (z : TraceBase) (ht : R < |z.2|) :
    ∃ p : completedTraceDomain, stretchedHandleBase R p = z ∧
      completedLocalTrace R ν p =
        (horizontalPlanarArc R κ ν z.1,
          ν * (((κ * z.2 : ℝ) : ℂ) - Complex.I * (z.2 : ℂ))) := by
  by_cases hq : z.1 < 0
  · let σ := κ * tailSign z.2
    have hσ : σ ^ 2 = 1 := by rw [show σ = κ * tailSign z.2 from rfl, mul_pow, hκ, tailSign_sq, mul_one]
    have hκ' : σ * tailSign z.2 = κ := by
      dsimp only [σ]
      rw [mul_assoc, ← pow_two, tailSign_sq, mul_one]
    obtain ⟨p, _, _, hb, he⟩ := completedLocalTrace_outgoing_preimage hR σ hσ ν z hq
    refine ⟨p, hb, ?_⟩
    rw [he, horizontalOutgoingGraph_retained_tail hR σ hσ ν z (by linarith) ht, hκ']
    rfl
  · obtain ⟨x, hx, hb, hκ'⟩ := incoming_retained_tail_preimage hR κ hκ z (le_of_not_gt hq) ht
    let p : completedTraceDomain := ⟨x, by change -1 < (x.2 : ℂ).re; linarith⟩
    have hp : stretchedHandleBase R p = z :=
      (stretchedHandleBase_unchanged R x (by linarith)).trans hb
    refine ⟨p, hp, ?_⟩
    change completedHandle R ν x = _
    rw [completedHandle_incoming R ν x hx]
    simpa only [hb, hκ', traceSecond] using horizontalIncomingHandle_retained_tail hR ν x
      (by rw [hb]; exact le_of_not_gt hq) (by rwa [hb])

/-- Exterior points of the completed trace have the literal product formula,
with the planar factor evaluated at the retained planar coordinate. -/
theorem completedLocalTrace_exterior_coordinates {R : ℝ} (hR : 0 < R) (p : completedTraceDomain)
    (hw : 4 * R < ‖(completedLocalTrace R ν₀ p).2‖) :
    ∃ κ : ℝ, κ ^ 2 = 1 ∧
      completedLocalTrace R ν₀ p =
        (horizontalPlanarArc R κ ν₀ (stretchedHandleBase R p).1,
         ν₀ * (((κ * (stretchedHandleBase R p).2 : ℝ) : ℂ) - Complex.I * ((stretchedHandleBase R p).2 : ℂ))) := by
  have ht : R < |(stretchedHandleBase R p).2| := by
    linarith [norm_completedLocalTrace_snd_le hR p]
  change ∃ κ : ℝ, κ ^ 2 = 1 ∧ completedHandle R ν₀ p = _
  by_cases hp : (p.val.2 : ℂ).re < 0
  · have hq := stretchedHandleBase_first_neg hR p ⟨p.property, hp⟩
    refine ⟨roundedHandleSign p * tailSign (stretchedHandleBase R p).2, ?_, ?_⟩
    · rw [mul_pow, roundedHandleSign_sq, tailSign_sq, mul_one]
    · rw [completedHandle_outgoing R ν₀ p hp]
      exact horizontalOutgoingGraph_retained_tail hR _ (roundedHandleSign_sq p) ν₀ _ (by linarith) ht
  · have hp' := le_of_not_gt hp
    have hb := stretchedHandleBase_unchanged R p (by linarith : -(1 : ℝ) / 4 ≤ (p.val.2 : ℂ).re)
    refine ⟨roundedHandleEndSign p, roundedHandleEndSign_sq p, ?_⟩
    rw [hb] at ht
    rw [completedHandle_incoming R ν₀ p hp', hb]
    exact horizontalIncomingHandle_retained_tail hR ν₀ p
      (hb ▸ stretchedHandleBase_first_nonneg hR p hp') ht

private theorem traceSecond_neg_one (t : ℝ) :
    traceSecond ν₀ ((-1) * t) t = ((2 * (ν₀).im * t : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [traceSecond, Complex.mul_re, Complex.mul_im, horizontalTraceRotation_re]
  ring

private theorem traceSecond_one (t : ℝ) :
    traceSecond ν₀ (1 * t) t = ((2 * (ν₀).im * t : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [traceSecond, Complex.mul_re, Complex.mul_im, horizontalTraceRotation_re]
  ring

/-- Outside the radius `4R` in the second coordinate, the completed handle is
exactly the two completed planar arcs times the respective original axes. -/
theorem completedLocalTrace_mem_range_iff_exterior {R : ℝ} (hR : 0 < R) (z : ℂ × ℂ)
    (hz : 4 * R < ‖z.2‖) :
    z ∈ Set.range (completedLocalTrace R ν₀) ↔
      z ∈ Set.range (fun p : ℝ × ℝ => (horizontalPlanarArc R (-1) ν₀ p.1, (p.2 : ℂ))) ∪
        Set.range (fun p : ℝ × ℝ => (horizontalPlanarArc R 1 ν₀ p.1, (p.2 : ℂ) * Complex.I)) := by
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨κ, hκ, h⟩ := completedLocalTrace_exterior_coordinates hR p hz
    let b := stretchedHandleBase R p
    let t := (2 * (ν₀).im) * b.2
    rcases sq_eq_one_iff.mp hκ with rfl | rfl
    · refine Or.inr ⟨(b.1, t), ?_⟩
      rw [h]
      exact congrArg (Prod.mk (horizontalPlanarArc R 1 ν₀ b.1)) (traceSecond_one b.2).symm
    · refine Or.inl ⟨(b.1, t), ?_⟩
      rw [h]
      exact congrArg (Prod.mk (horizontalPlanarArc R (-1) ν₀ b.1)) (traceSecond_neg_one b.2).symm
  · have hm (κ : ℝ) (hκ : κ ^ 2 = 1) (q t : ℝ) (hw : 4 * R < ‖traceSecond ν₀ (κ * t) t‖) :
        (horizontalPlanarArc R κ ν₀ q, traceSecond ν₀ (κ * t) t) ∈
          Set.range (completedLocalTrace R ν₀) := by
      have hb := norm_traceSecond_le (κ * t) t
      rw [abs_mul, abs_of_sq_one hκ, one_mul] at hb
      obtain ⟨p, _, h⟩ := completedLocalTrace_tail_preimage hR κ hκ ν₀ (q, t) (by linarith)
      exact ⟨p, h⟩
    let a := 2 * (ν₀).im
    have ha : a ≠ 0 := (mul_pos (by norm_num) horizontalTraceRotation_im_pos).ne'
    have hs (s : ℝ) : 2 * (ν₀).im * (s / a) = s := by
      change a * (s / a) = s
      rw [mul_comm, div_mul_cancel₀ _ ha]
    rintro (⟨⟨q, s⟩, rfl⟩ | ⟨⟨q, s⟩, rfl⟩)
    · have h : traceSecond ν₀ ((-1) * (s / a)) (s / a) = (s : ℂ) := by
        rw [traceSecond_neg_one, hs]
      change 4 * R < ‖(s : ℂ)‖ at hz
      change (horizontalPlanarArc R (-1) ν₀ q, (s : ℂ)) ∈ _
      rw [← h] at hz ⊢
      exact hm (-1) (by norm_num) q (s / a) hz
    · have h : traceSecond ν₀ (1 * (s / a)) (s / a) = (s : ℂ) * Complex.I := by
        rw [traceSecond_one, hs]
      change 4 * R < ‖(s : ℂ) * Complex.I‖ at hz
      change (horizontalPlanarArc R 1 ν₀ q, (s : ℂ) * Complex.I) ∈ _
      rw [← h] at hz ⊢
      exact hm 1 (by norm_num) q (s / a) hz

end JainFirst.Pairwise.GraphTrace
