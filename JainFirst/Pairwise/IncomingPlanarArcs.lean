module

public import JainFirst.Pairwise.ExactStraightTails

@[expose] public noncomputable section

open Set Topology Filter TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

/-- The common planar primitive, extended by zero over the outgoing ray. -/
def incomingPlanarPrimitive (R q : ℝ) : ℝ :=
  if q < R / 32 then 0 else straightTailPrimitive (R / 8) 1 q

theorem incomingPlanarPrimitive_zero_near (R q : ℝ) (hq : q < R / 32) :
    incomingPlanarPrimitive R =ᶠ[𝓝 q] fun _ => 0 := by
  filter_upwards [isOpen_Iio.mem_nhds hq] with t ht
  exact ite_eq_left ht

theorem incomingPlanarPrimitive_eq_tail {R : ℝ} (hR : 0 < R) (q : ℝ)
    (hq : -R / 16 < q) : incomingPlanarPrimitive R q = straightTailPrimitive (R / 8) 1 q := by
  unfold incomingPlanarPrimitive
  split_ifs with h
  · have hb : |q| ≤ (R / 8) / 2 := (abs_le.mpr ⟨by linarith, by linarith⟩)
    simp [straightTailPrimitive, collarFactor, collarCutoff_zero (by positivity : 0 < R / 8) hb]
  · rfl

theorem incomingPlanarPrimitive_tail_near {R : ℝ} (hR : 0 < R) (q : ℝ)
    (hq : -R / 16 < q) :
    incomingPlanarPrimitive R =ᶠ[𝓝 q] straightTailPrimitive (R / 8) 1 := by
  filter_upwards [isOpen_Ioi.mem_nhds hq] with t ht
  exact incomingPlanarPrimitive_eq_tail hR t ht

theorem contDiff_incomingPlanarPrimitive {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ ∞ (incomingPlanarPrimitive R) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q < R / 32
  · exact contDiffAt_const.congr_of_eventuallyEq (incomingPlanarPrimitive_zero_near R q hq)
  · exact (contDiff_straightTailPrimitive (R / 8) 1).contDiffAt.congr_of_eventuallyEq
      (incomingPlanarPrimitive_tail_near hR q (by linarith [le_of_not_gt hq]))

theorem incomingPlanarPrimitive_deriv_zero (R q : ℝ) (hq : q < R / 32) :
    deriv (incomingPlanarPrimitive R) q = 0 := by
  rw [(incomingPlanarPrimitive_zero_near R q hq).deriv_eq]
  simp

theorem incomingPlanarPrimitive_deriv_tail {R : ℝ} (hR : 0 < R) (q : ℝ)
    (hq : R / 8 < q) : deriv (incomingPlanarPrimitive R) q = q := by
  have he : incomingPlanarPrimitive R =ᶠ[𝓝 q] fun t => t ^ 2 / 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds hq] with t ht
    change R / 8 < t at ht
    rw [incomingPlanarPrimitive_eq_tail hR t (by linarith)]
    have hb : R / 8 ≤ |t| := (le_of_lt ht).trans (le_abs_self t)
    simp [straightTailPrimitive, collarFactor, collarCutoff_one (by positivity : 0 < R / 8) hb]
  rw [he.deriv_eq]
  simp

/-- The two incoming planar arcs are graphs over the same rotated real axis. -/
def incomingPlanarArc (R κ : ℝ) (ν : ℂ) (q : ℝ) : ℂ :=
  ν * ((q : ℂ) - Complex.I * ((κ * deriv (incomingPlanarPrimitive R) q : ℝ) : ℂ))

theorem contDiff_incomingPlanarArc {R : ℝ} (hR : 0 < R) (κ : ℝ) (ν : ℂ) :
    ContDiff ℝ ∞ (incomingPlanarArc R κ ν) := by
  have hd := (contDiff_infty_iff_deriv.mp (contDiff_incomingPlanarPrimitive hR)).2
  unfold incomingPlanarArc
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.sub
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hd))))

theorem incomingPlanarArc_base (R κ : ℝ) {ν : ℂ} (hν : ν ≠ 0) (q : ℝ) :
    (ν⁻¹ * incomingPlanarArc R κ ν q).re = q := by
  simp [incomingPlanarArc, ← mul_assoc, hν]

theorem incomingPlanarArc_injective (R κ : ℝ) {ν : ℂ} (hν : ν ≠ 0) :
    Function.Injective (incomingPlanarArc R κ ν) := by
  intro q t h
  have hh := congrArg (fun z : ℂ => (ν⁻¹ * z).re) h
  simpa only [incomingPlanarArc_base R κ hν] using hh

theorem incomingPlanarArc_isProperMap {R : ℝ} (hR : 0 < R) (κ : ℝ)
    {ν : ℂ} (hν : ν ≠ 0) : IsProperMap (incomingPlanarArc R κ ν) := by
  apply isProperMap_of_comp_of_t2 (contDiff_incomingPlanarArc hR κ ν).continuous
    (show Continuous (fun z : ℂ => (ν⁻¹ * z).re) by fun_prop)
  have he : (fun z : ℂ => (ν⁻¹ * z).re) ∘ incomingPlanarArc R κ ν = id :=
    funext (incomingPlanarArc_base R κ hν)
  rw [he]
  exact isProperMap_id

theorem incomingPlanarArc_isClosedEmbedding {R : ℝ} (hR : 0 < R) (κ : ℝ)
    {ν : ℂ} (hν : ν ≠ 0) : IsClosedEmbedding (incomingPlanarArc R κ ν) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap
    (contDiff_incomingPlanarArc hR κ ν).continuous
    (incomingPlanarArc_injective R κ hν)
    (incomingPlanarArc_isProperMap hR κ hν).isClosedMap

theorem incomingPlanarArc_fderiv_injective {R : ℝ} (hR : 0 < R) (κ : ℝ)
    {ν : ℂ} (hν : ν ≠ 0) (q : ℝ) :
    Function.Injective (fderiv ℝ (incomingPlanarArc R κ ν) q) := by
  let g : ℂ → ℝ := fun z => (ν⁻¹ * z).re
  have hg : Differentiable ℝ g := by unfold g; fun_prop
  have hγ := (contDiff_incomingPlanarArc hR κ ν).differentiable (by simp) q
  have he : g ∘ incomingPlanarArc R κ ν = id := funext (incomingPlanarArc_base R κ hν)
  have hd := fderiv_comp q (hg _) hγ
  rw [he, fderiv_id] at hd
  intro u w hw
  have hv := congrArg (fderiv ℝ g (incomingPlanarArc R κ ν q)) hw
  have hu := congrArg (fun L : ℝ →L[ℝ] ℝ => L u) hd
  have hh := congrArg (fun L : ℝ →L[ℝ] ℝ => L w) hd
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
    hu.trans (hv.trans hh.symm)

/-- The displayed exterior arc is a smooth proper embedding, including its
outgoing ray and incoming straight end. -/
theorem incomingPlanarArc_isSmoothEmbedding {R : ℝ} (hR : 0 < R) (κ : ℝ)
    {ν : ℂ} (hν : ν ≠ 0) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (incomingPlanarArc R κ ν) := by
  refine ⟨(contDiff_incomingPlanarArc hR κ ν).contMDiff.isImmersion_of_injective_mfderiv
    (by simp) ?_, (incomingPlanarArc_isClosedEmbedding hR κ hν).isEmbedding⟩
  intro q
  rw [mfderiv_eq_fderiv]
  exact incomingPlanarArc_fderiv_injective hR κ hν q

theorem incomingPlanarArc_outgoing (R κ : ℝ) (ν : ℂ) (q : ℝ) (hq : q < R / 32) :
    incomingPlanarArc R κ ν q = ν * (q : ℂ) := by
  simp [incomingPlanarArc, incomingPlanarPrimitive_deriv_zero R q hq]

theorem incomingPlanarArc_incoming {R : ℝ} (hR : 0 < R) (κ : ℝ)
    (ν : ℂ) (q : ℝ) (hq : R / 8 < q) :
    incomingPlanarArc R κ ν q = ν * ((q : ℂ) - Complex.I * ((κ * q : ℝ) : ℂ)) := by
  rw [incomingPlanarArc, incomingPlanarPrimitive_deriv_tail hR q hq]

theorem outgoingPrimitive_on_tail {R : ℝ} (hR : 0 < R)
    (σ ε : ℝ) (hσ : σ ^ 2 = 1) (hε : ε ^ 2 = 1)
    (z : TraceBase) (hz : z.1 < R / 4) (htail : R ≤ ε * z.2) :
    outgoingPrimitive R σ z = -σ * ε * incomingPlanarPrimitive R z.1 := by
  by_cases hq : z.1 < R / 32
  · simp [outgoingPrimitive, incomingPlanarPrimitive, hq]
  · simp only [outgoingPrimitive, incomingPlanarPrimitive, ite_eq_right hq]
    exact concreteFlattenedPrimitive_on_tail hR σ ε hσ hε (R / 8) 1 z
      (abs_lt.mpr ⟨by linarith [le_of_not_gt hq], hz⟩) htail

/-- The two outgoing collar charts match the same planar arc on both sides
of each unchanged incoming curve. -/
theorem outgoingGraph_on_tail {R : ℝ} (hR : 0 < R)
    (σ ε : ℝ) (hσ : σ ^ 2 = 1) (hε : ε ^ 2 = 1)
    (ν : ℂ) (z : TraceBase) (hz : z.1 < R / 4) (htail : R < ε * z.2) :
    outgoingGraph R σ ν z =
      (incomingPlanarArc R (σ * ε) ν z.1,
       ν * (((σ * RoundedAbsoluteValue.scaled R z.2 : ℝ) : ℂ) - Complex.I * (z.2 : ℂ))) := by
  have he : outgoingPrimitive R σ =ᶠ[𝓝 z]
      fun w => -σ * ε * incomingPlanarPrimitive R w.1 := by
    have hb : ∀ᶠ w : TraceBase in 𝓝 z, w.1 < R / 4 :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds hz
    have ht : ∀ᶠ w : TraceBase in 𝓝 z, R < ε * w.2 :=
      (isOpen_lt continuous_const (continuous_const.mul continuous_snd)).mem_nhds htail
    filter_upwards [hb, ht] with w hw ht
    exact outgoingPrimitive_on_tail hR σ ε hσ hε w hw ht.le
  have hd := (((contDiff_incomingPlanarPrimitive hR).differentiable (by simp) z.1).hasDerivAt.const_mul
    (-σ * ε)).hasFDerivAt.comp z hasFDerivAt_fst
  unfold outgoingGraph differentialGraph
  rw [Function.comp_apply, he.fderiv_eq (𝕜 := ℝ)]
  change graphAreaChart (RoundedAbsoluteValue.scaled R) σ ν
    (z, fderiv ℝ (((fun y : ℝ => -σ * ε * incomingPlanarPrimitive R y)) ∘ Prod.fst) z) = _
  rw [hd.fderiv]
  simp only [graphAreaChart, incomingPlanarArc]
  apply Prod.ext
  · simp [mul_assoc, mul_comm, mul_left_comm, sub_eq_add_neg]
  · simp

/-- The unmodified outer handle has exactly the same incoming product
parametrization as the extended collar. -/
theorem globalFlattenedHandle_outer_tail {R : ℝ} (hR : 0 < R)
    (κ : ℝ) (hκ : κ ^ 2 = 1) (v : ℝ) (ν : ℂ) (p : ℝ × Circle)
    (hq : R / 8 < (roundedHandleBase R p).1) (htail : R ≤ κ * p.1) :
    globalFlattenedHandle R v ν p =
      (incomingPlanarArc R κ ν (roundedHandleBase R p).1,
       ν * (((κ * (roundedHandleBase R p).2 : ℝ) : ℂ) -
         Complex.I * ((roundedHandleBase R p).2 : ℂ))) := by
  have ha : R ≤ |p.1| := htail.trans (by
    calc κ * p.1 ≤ |κ * p.1| := le_abs_self _
         _ = |p.1| := by
           have hk : |κ| = 1 := by
             rcases sq_eq_one_iff.mp hκ with h | h <;> simp [h]
           rw [abs_mul, hk, one_mul])
  have hf : RoundedAbsoluteValue.scaled R p.1 = κ * p.1 := by
    rw [RoundedAbsoluteValue.scaled_eq_abs_of_radius_le hR ha]
    rcases sq_eq_one_iff.mp hκ with h | h
    · subst κ
      simp only [one_mul] at htail ⊢
      exact abs_of_pos (lt_of_lt_of_le hR htail)
    · subst κ
      simp only [neg_one_mul] at htail ⊢
      exact abs_of_neg (by linarith)
  rw [globalFlattenedHandle_eq_original hR v ν p (hq.trans_le (le_abs_self _)),
    incomingPlanarArc_incoming hR κ ν _ hq]
  simp only [rotatedRoundedHandle, roundedHandle, roundedHandleBase, hf]
  apply Prod.ext
  · push_cast
    have hk : (κ : ℂ) ^ 2 = 1 := by exact_mod_cast hκ
    linear_combination ν * Complex.I * ((p.2 : ℂ).re : ℂ) * (p.1 : ℂ) * hk
  · push_cast
    ring

/-- The zero-extended outgoing graph agrees with the complete handle on
the entire positive overlap used in the attachment. -/
theorem globalFlattenedHandle_outgoing_overlap {R : ℝ} (hR : 0 < R)
    (ν : ℂ) (p : ℝ × Circle)
    (hlo : 0 ≤ (roundedHandleBase R p).1)
    (hhi : (roundedHandleBase R p).1 < R / 6) :
    globalFlattenedHandle R 1 ν p =
      outgoingGraph R (roundedHandleSign p) ν (roundedHandleBase R p) := by
  have hab : |(roundedHandleBase R p).1| < R / 6 := by rwa [abs_of_nonneg hlo]
  rw [globalFlattenedHandle, ite_eq_left hab,
    outgoingGraph_eq_original hR _ ν _ (by linarith)]

end JainFirst.Pairwise.GraphTrace
