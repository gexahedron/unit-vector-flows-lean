module

public import JainFirst.Pairwise.NativeSingleSourceTrace

@[expose] public noncomputable section

open Set Topology Filter TauCeti TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open RoundedAbsoluteValue

set_option backward.isDefEq.respectTransparency false

/-- Both open negative semicircle branches are explicit native circle points. -/
def outgoingCirclePoint (r σ : ℝ) (hr : r ∈ Ioo (-1 : ℝ) 0) (hσ : σ ^ 2 = 1) : Circle :=
  ⟨⟨r, σ * Real.sqrt (1 - r ^ 2)⟩, mem_sphere_zero_iff_norm.mpr (by
    have hs : (Real.sqrt (1 - r ^ 2)) ^ 2 = 1 - r ^ 2 :=
      Real.sq_sqrt (by nlinarith [hr.1, hr.2])
    have hc : Complex.normSq (⟨r, σ * Real.sqrt (1 - r ^ 2)⟩ : ℂ) = 1 := by
      simp only [Complex.normSq_apply]
      rw [show r * r + σ * Real.sqrt (1 - r ^ 2) * (σ * Real.sqrt (1 - r ^ 2)) =
        r ^ 2 + σ ^ 2 * (Real.sqrt (1 - r ^ 2)) ^ 2 by ring]
      rw [hσ, hs]
      ring
    rw [Complex.normSq_eq_norm_sq] at hc
    nlinarith [norm_nonneg (⟨r, σ * Real.sqrt (1 - r ^ 2)⟩ : ℂ)])⟩

theorem outgoingCirclePoint_sign (τ r σ : ℝ) (hr : r ∈ Ioo (-1 : ℝ) 0)
    (hσ : σ ^ 2 = 1) :
    roundedHandleSign (τ, outgoingCirclePoint r σ hr hσ) = σ := by
  have hs : 0 < Real.sqrt (1 - r ^ 2) := outgoingRoot_pos ⟨hr.1, by linarith [hr.2]⟩
  unfold roundedHandleSign outgoingCirclePoint
  rcases sq_eq_one_iff.mp hσ with h | h <;> subst σ
  · simp [not_lt_of_ge hs.le]
  · simp [hs]

/-- Every point of either complete outgoing half-plane is attained on its
specified negative semicircle branch. -/
theorem completedLocalTrace_outgoing_preimage {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (ν : ℂ) (z : TraceBase) (hz : z.1 < 0) :
    ∃ p : completedTraceDomain,
      (p.val.2 : ℂ).re < 0 ∧ roundedHandleSign p = σ ∧
        stretchedHandleBase R p = z ∧
        completedLocalTrace R ν p = horizontalOutgoingGraph R σ ν z := by
  have himage : (z.1, σ * z.2) ∈
      outgoingBase R '' {p : ℝ × ℝ | p.2 ∈ Ioo (-1 : ℝ) 0} := by
    rw [outgoingBase_image hR]
    exact hz
  obtain ⟨a, ha, he⟩ := himage
  let c := outgoingCirclePoint a.2 σ ha hσ
  let p : completedTraceDomain := ⟨(a.1, c), ha.1⟩
  have hp : (p.val.2 : ℂ).re < 0 := ha.2
  have hs : roundedHandleSign p = σ := outgoingCirclePoint_sign a.1 a.2 σ ha hσ
  have hbase : stretchedHandleBase R p = z := by
    have hq : scaled R a.1 * outgoingStretch a.2 = z.1 :=
      congrArg (fun w : TraceBase => w.1) he
    have ht : a.1 * Real.sqrt (1 - a.2 ^ 2) = σ * z.2 :=
      congrArg (fun w : TraceBase => w.2) he
    apply Prod.ext hq
    change a.1 * (σ * Real.sqrt (1 - a.2 ^ 2)) = z.2
    calc a.1 * (σ * Real.sqrt (1 - a.2 ^ 2)) =
        σ * (a.1 * Real.sqrt (1 - a.2 ^ 2)) := by ring
      _ = σ * (σ * z.2) := by rw [ht]
      _ = z.2 := by nlinarith [congrArg (fun x : ℝ => x * z.2) hσ]
  refine ⟨p, hp, hs, hbase, ?_⟩
  change completedHandle R ν p = _
  rw [completedHandle_outgoing R ν p hp, hs, hbase]

/-- The single-source map has exactly the intended local trace as image:
the incoming closed semicircle and the two complete negative outgoing
half-planes. It adds no additional component. -/
theorem completedLocalTrace_range {R : ℝ} (hR : 0 < R) (ν : ℂ) :
    Set.range (completedLocalTrace R ν) =
      Set.range (horizontalIncomingTrace R ν) ∪
        (horizontalOutgoingGraph R 1 ν '' {z : TraceBase | z.1 < 0} ∪
          horizontalOutgoingGraph R (-1) ν '' {z : TraceBase | z.1 < 0}) := by
  apply Set.Subset.antisymm
  · rintro w ⟨p, rfl⟩
    by_cases hp : (p.val.2 : ℂ).re < 0
    · have hq := stretchedHandleBase_first_neg hR p ⟨p.property, hp⟩
      change completedHandle R ν p ∈ _
      rw [completedHandle_outgoing R ν p hp]
      rcases sq_eq_one_iff.mp (roundedHandleSign_sq p) with hs | hs
      · rw [hs]
        exact Or.inr (Or.inl ⟨stretchedHandleBase R p, hq, rfl⟩)
      · rw [hs]
        exact Or.inr (Or.inr ⟨stretchedHandleBase R p, hq, rfl⟩)
    · refine Or.inl ⟨⟨p, le_of_not_gt hp⟩, ?_⟩
      exact (completedHandle_incoming R ν p (le_of_not_gt hp)).symm
  · intro w hw
    rcases hw with ⟨p, rfl⟩ | hw
    · have hp : 0 ≤ (p.val.2 : ℂ).re := p.property
      let q : completedTraceDomain := ⟨p.val, by
        change -1 < (p.val.2 : ℂ).re
        linarith⟩
      exact ⟨q, completedHandle_incoming R ν p p.property⟩
    · rcases hw with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · obtain ⟨p, _, _, _, he⟩ := completedLocalTrace_outgoing_preimage hR 1 (by norm_num) ν z hz
        exact ⟨p, he⟩
      · obtain ⟨p, _, _, _, he⟩ := completedLocalTrace_outgoing_preimage hR (-1) (by norm_num) ν z hz
        exact ⟨p, he⟩

theorem completedLocalTrace_outgoing_horizontal {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν.re = -ν.im) (p : completedTraceDomain)
    (hq : (stretchedHandleBase R p).1 < -5 * R) :
    completedLocalTrace R ν p =
      ((⟨-ν.im * (2 * (stretchedHandleBase R p).1 + 4 * R), -4 * R * ν.im⟩ : ℂ),
       ν * (((roundedHandleSign p * scaled R (stretchedHandleBase R p).2 : ℝ) : ℂ) -
         Complex.I * ((stretchedHandleBase R p).2 : ℂ))) := by
  have hr : (p.val.2 : ℂ).re < 0 := by
    by_contra hp
    have h := stretchedHandleBase_first_nonneg hR p (le_of_not_gt hp)
    linarith
  change completedHandle R ν p = _
  rw [completedHandle_outgoing R ν p hr,
    horizontalOutgoingGraph_horizontal_end hR _ hν _ hq]

theorem completedLocalTrace_incoming_horizontal {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν.re = -ν.im) (p : completedTraceDomain)
    (hq : 5 * R < (stretchedHandleBase R p).1) :
    completedLocalTrace R ν p =
      ((⟨-ν.im * (2 * (stretchedHandleBase R p).1 - 4 * R * (roundedHandleEndSign p + 1)),
         4 * R * (roundedHandleEndSign p + 1) * ν.im⟩ : ℂ),
       ν * (((roundedHandleEndSign p * (stretchedHandleBase R p).2 : ℝ) : ℂ) -
         Complex.I * ((stretchedHandleBase R p).2 : ℂ))) := by
  have hr : 0 ≤ (p.val.2 : ℂ).re := by
    by_contra hp
    have h := stretchedHandleBase_first_neg hR p ⟨p.property, lt_of_not_ge hp⟩
    linarith
  have hb := stretchedHandleBase_unchanged R p (by linarith : -(1 : ℝ) / 4 ≤ (p.val.2 : ℂ).re)
  rw [hb] at hq ⊢
  change completedHandle R ν p = _
  rw [completedHandle_incoming R ν p hr,
    horizontalIncomingHandle_horizontal_end hR hν p hq]

end JainFirst.Pairwise.GraphTrace
