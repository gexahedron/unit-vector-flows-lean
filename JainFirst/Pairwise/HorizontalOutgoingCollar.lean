module

public import JainFirst.Pairwise.NativeExactTraceGraph
public import JainFirst.Pairwise.PlanarHorizontalRays

@[expose] public noncomputable section

open Set Topology Filter TauCeti TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open RoundedAbsoluteValue

/-- A primitive of the common outgoing bend, in closed form. Its additive
constant is immaterial to the exact graph. -/
def outgoingBendPrimitive (R q : ℝ) : ℝ :=
  (scaledPrimitive R (-q - 4 * R) + (-q - 4 * R) ^ 2 / 2) / 2

theorem contDiff_outgoingBendPrimitive (R : ℝ) :
    ContDiff ℝ ∞ (outgoingBendPrimitive R) := by
  have hg := contDiff_scaledPrimitive R
  unfold outgoingBendPrimitive
  fun_prop

theorem hasDerivAt_outgoingBendPrimitive {R : ℝ} (hR : 0 < R) (q : ℝ) :
    HasDerivAt (outgoingBendPrimitive R)
      (-roundedPositivePart R (-q - 4 * R)) q := by
  have hx : HasDerivAt (fun t : ℝ => -t - 4 * R) (-1) q :=
    (hasDerivAt_id q).neg.sub_const (4 * R)
  have hg := ((hasDerivAt_scaledPrimitive hR (-q - 4 * R)).comp q hx).add
    ((hx.pow 2).div_const 2)
  convert hg.div_const 2 using 1
  · rfl
  · norm_num [roundedPositivePart]
    ring

def horizontalOutgoingPrimitive (R σ : ℝ) (z : TraceBase) : ℝ :=
  outgoingPrimitive R σ z + outgoingBendPrimitive R z.1

theorem contDiffAt_horizontalOutgoingPrimitive {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (z : TraceBase) (hz : z.1 < R / 4) :
    ContDiffAt ℝ ∞ (horizontalOutgoingPrimitive R σ) z :=
  (contDiffAt_outgoingPrimitive hR σ z hz).add
    ((contDiff_outgoingBendPrimitive R).contDiffAt.comp z contDiffAt_fst)

theorem fderiv_horizontalOutgoingPrimitive {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (z : TraceBase) (hz : z.1 < R / 4) :
    fderiv ℝ (horizontalOutgoingPrimitive R σ) z =
      fderiv ℝ (outgoingPrimitive R σ) z +
        (-roundedPositivePart R (-z.1 - 4 * R)) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
  have hf := (contDiffAt_outgoingPrimitive hR σ z hz).differentiableAt (by simp)
  have hb := (hasDerivAt_outgoingBendPrimitive hR z.1).hasFDerivAt.comp z hasFDerivAt_fst
  change fderiv ℝ (outgoingPrimitive R σ + outgoingBendPrimitive R ∘ Prod.fst) z = _
  rw [(hf.hasFDerivAt.add hb).fderiv]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  simp [mul_comm]

def horizontalOutgoingGraph (R σ : ℝ) (ν : ℂ) : TraceBase → ℂ × ℂ :=
  exactTraceGraph (scaled R) σ ν (horizontalOutgoingPrimitive R σ)

theorem horizontalOutgoingGraph_unchanged {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (ν : ℂ) (z : TraceBase) (hlo : -3 * R ≤ z.1) (hhi : z.1 < R / 4) :
    horizontalOutgoingGraph R σ ν z = outgoingGraph R σ ν z := by
  have hb : -z.1 - 4 * R ≤ -R := by linarith
  unfold horizontalOutgoingGraph exactTraceGraph outgoingGraph differentialGraph
  rw [Function.comp_apply, Function.comp_apply, fderiv_horizontalOutgoingPrimitive hR σ z hhi,
    roundedPositivePart_zero hR hb]
  simp

theorem horizontalOutgoingGraph_formula {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (ν : ℂ) (z : TraceBase) (hz : z.1 < R / 4) :
    horizontalOutgoingGraph R σ ν z =
      ((outgoingGraph R σ ν z).1 +
        ν * (Complex.I * ((-roundedPositivePart R (-z.1 - 4 * R) : ℝ) : ℂ)),
       (outgoingGraph R σ ν z).2) := by
  unfold horizontalOutgoingGraph exactTraceGraph outgoingGraph differentialGraph
  rw [Function.comp_apply, fderiv_horizontalOutgoingPrimitive hR σ z hz]
  simp [graphAreaChart, mul_add, add_assoc]

theorem horizontalOutgoingGraph_product {R : ℝ} (hR : 0 < R)
    (σ κ : ℝ) (ν : ℂ) (z : TraceBase) (hz : z.1 < R / 32) :
    horizontalOutgoingGraph R σ ν z =
      (horizontalPlanarArc R κ ν z.1,
       ν * (((σ * scaled R z.2 : ℝ) : ℂ) - Complex.I * (z.2 : ℂ))) := by
  rw [horizontalOutgoingGraph_formula hR σ ν z (by linarith), outgoingGraph_product R σ ν z hz]
  have hp : z.1 - 4 * R ≤ -R := by linarith
  simp [horizontalPlanarArc, horizontalPlanarHeight,
    incomingPlanarPrimitive_deriv_zero R z.1 hz, roundedPositivePart_zero hR hp,
    mul_add]

/-- Both horizontalized graph charts have the same literal exterior arcs
as the completed incoming products. -/
theorem horizontalOutgoingGraph_on_tail {R : ℝ} (hR : 0 < R)
    (σ ε : ℝ) (hσ : σ ^ 2 = 1) (hε : ε ^ 2 = 1)
    (ν : ℂ) (z : TraceBase) (hz : z.1 < R / 4) (htail : R < ε * z.2) :
    horizontalOutgoingGraph R σ ν z =
      (horizontalPlanarArc R (σ * ε) ν z.1,
       ν * (((σ * scaled R z.2 : ℝ) : ℂ) - Complex.I * (z.2 : ℂ))) := by
  rw [horizontalOutgoingGraph_formula hR σ ν z hz,
    outgoingGraph_on_tail hR σ ε hσ hε ν z hz htail]
  have hp : z.1 - 4 * R ≤ -R := by linarith
  simp [horizontalPlanarArc, horizontalPlanarHeight, incomingPlanarArc,
    roundedPositivePart_zero hR hp, mul_add, mul_sub]
  ring

def nativeHorizontalOutgoingCollar (R σ : ℝ) (ν : ℂ) :
    outgoingCollarDomain R → ℂ × ℂ :=
  nativeExactTraceGraph (outgoingCollarDomain R) (scaled R) σ ν
    (horizontalOutgoingPrimitive R σ)

/-- The complete outgoing graph, with its horizontal cylindrical end,
is an actual native Lagrangian embedding. -/
theorem nativeHorizontalOutgoingCollar_isLagrangianEmbedding {R : ℝ} (hR : 0 < R)
    (σ : ℝ) {ν : ℂ} (hν : Complex.normSq ν = 1) :
    nativeComplexPairNondegenerate.IsLagrangianEmbedding 𝓘(ℝ, TraceBase)
      (nativeHorizontalOutgoingCollar R σ ν) :=
  nativeExactTraceGraph_isLagrangianEmbedding (outgoingCollarDomain R)
    (contDiff_scaled R) σ hν
    (fun z hz => contDiffAt_horizontalOutgoingPrimitive hR σ z hz)

theorem globalFlattenedHandle_horizontal_outgoing_overlap {R : ℝ} (hR : 0 < R)
    (ν : ℂ) (p : ℝ × Circle)
    (hlo : 0 ≤ (roundedHandleBase R p).1)
    (hhi : (roundedHandleBase R p).1 < R / 6) :
    globalFlattenedHandle R 1 ν p =
      horizontalOutgoingGraph R (roundedHandleSign p) ν (roundedHandleBase R p) := by
  rw [horizontalOutgoingGraph_unchanged hR _ ν _ (by linarith) (by linarith)]
  exact globalFlattenedHandle_outgoing_overlap hR ν p hlo hhi

theorem handleAmbientBase_horizontalOutgoingGraph (R σ : ℝ)
    {ν : ℂ} (hν : ν ≠ 0) (z : TraceBase) :
    handleAmbientBase ν (horizontalOutgoingGraph R σ ν z) = z :=
  handleAmbientBase_exactTraceGraph (scaled R) σ hν (horizontalOutgoingPrimitive R σ) z

/-- The horizontal completion still lands in the same ambient half-space. -/
def horizontalOutgoingCollarInAmbient (R σ : ℝ) (ν : ℂ) (hν : ν ≠ 0)
    (z : outgoingCollarDomain R) : outgoingAmbientDomain R ν :=
  ⟨nativeHorizontalOutgoingCollar R σ ν z, by
    change (handleAmbientBase ν (horizontalOutgoingGraph R σ ν z)).1 < R / 4
    rw [handleAmbientBase_horizontalOutgoingGraph R σ hν]
    exact z.property⟩

theorem horizontalOutgoingCollarInAmbient_isProperMap {R : ℝ} (hR : 0 < R)
    (σ : ℝ) {ν : ℂ} (hν : ν ≠ 0) :
    IsProperMap (horizontalOutgoingCollarInAmbient R σ ν hν) := by
  have hc : Continuous (horizontalOutgoingCollarInAmbient R σ ν hν) :=
    (contMDiff_nativeExactTraceGraph (outgoingCollarDomain R) (contDiff_scaled R) σ ν
      (fun z hz => contDiffAt_horizontalOutgoingPrimitive hR σ z hz)).continuous.subtype_mk _
  apply isProperMap_of_comp_of_t2 hc (continuous_outgoingAmbientProjection R ν)
  have he : outgoingAmbientProjection R ν ∘ horizontalOutgoingCollarInAmbient R σ ν hν = id := by
    funext z
    apply Subtype.ext
    exact handleAmbientBase_horizontalOutgoingGraph R σ hν z
  rw [he]
  exact isProperMap_id

theorem horizontalOutgoingCollarInAmbient_isClosedEmbedding {R : ℝ} (hR : 0 < R)
    (σ : ℝ) {ν : ℂ} (hν : ν ≠ 0) :
    IsClosedEmbedding (horizontalOutgoingCollarInAmbient R σ ν hν) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    ((contMDiff_nativeExactTraceGraph (outgoingCollarDomain R) (contDiff_scaled R) σ ν
      (fun z hz => contDiffAt_horizontalOutgoingPrimitive hR σ z hz)).continuous.subtype_mk _)
    _ (horizontalOutgoingCollarInAmbient_isProperMap hR σ hν).isClosedMap
  intro z w he
  exact (nativeExactTraceGraph_isEmbedding (outgoingCollarDomain R) (contDiff_scaled R) σ hν
    (fun z hz => contDiffAt_horizontalOutgoingPrimitive hR σ z hz)).injective
    (congrArg Subtype.val he)

/-- Horizontal completion changes only the planar coordinate and preserves the
strict separation of the two outgoing graph bands. -/
theorem horizontalOutgoingGraph_signed_real_pos {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) {ν : ℂ} (hν : ν ≠ 0)
    (z : TraceBase) (hz : z.1 < R / 4) :
    0 < σ * (ν⁻¹ * (horizontalOutgoingGraph R σ ν z).2).re := by
  rw [horizontalOutgoingGraph_formula hR σ ν z hz]
  by_cases hq : z.1 < R / 32
  · rw [outgoingGraph_product R σ ν z hq]
    simp only [← mul_assoc, inv_mul_cancel₀ hν, one_mul, Complex.sub_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, zero_mul, one_mul, sub_zero, mul_zero]
    nlinarith [scaled_pos hR z.2]
  · rw [outgoingGraph_eq_original hR σ ν z (by linarith [le_of_not_gt hq])]
    have he : (ν⁻¹ * (complexFlattenedGraph R σ 1 ν z).2).re =
        σ * scaled R z.2 + (concreteFlattenedGraph R σ (R / 8) 1 z).2 (0, 1) := by
      simp only [complexFlattenedGraph, Function.comp_apply, graphAreaChart,
        ← mul_assoc, inv_mul_cancel₀ hν, one_mul, canonicalFlattenedGraph,
        Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero]
      rfl
    rw [he]
    have hb := concreteFlattenedGraph_stays_in_band hR σ hσ (R / 8)
      (by norm_num : (0 : ℝ) ≤ 1) (le_refl 1) z
      (abs_lt.mpr ⟨by linarith [le_of_not_gt hq], hz⟩)
    have hf := scaled_lower hR z.2
    rcases sq_eq_one_iff.mp hσ with hs | hs
    · rw [hs] at hb ⊢
      have := (abs_lt.mp hb).1
      nlinarith
    · rw [hs] at hb ⊢
      have := (abs_lt.mp hb).2
      nlinarith

theorem horizontalOutgoingCollars_disjoint {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) :
    Disjoint (Set.range (nativeHorizontalOutgoingCollar R 1 ν))
      (Set.range (nativeHorizontalOutgoingCollar R (-1) ν)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨p, rfl⟩ ⟨q, he⟩
  have hp := horizontalOutgoingGraph_signed_real_pos hR 1 (by norm_num) hν p p.property
  have hq := horizontalOutgoingGraph_signed_real_pos hR (-1) (by norm_num) hν q q.property
  have hr := congrArg (fun z : ℂ × ℂ => (ν⁻¹ * z.2).re) he
  change (ν⁻¹ * (horizontalOutgoingGraph R (-1) ν q).2).re =
    (ν⁻¹ * (horizontalOutgoingGraph R 1 ν p).2).re at hr
  rw [hr] at hq
  linarith

theorem horizontalOutgoingGraph_horizontal_end {R : ℝ} (hR : 0 < R)
    (σ : ℝ) {ν : ℂ} (hν : ν.re = -ν.im)
    (z : TraceBase) (hz : z.1 < -5 * R) :
    horizontalOutgoingGraph R σ ν z =
      ((⟨-ν.im * (2 * z.1 + 4 * R), -4 * R * ν.im⟩ : ℂ),
       ν * (((σ * scaled R z.2 : ℝ) : ℂ) - Complex.I * (z.2 : ℂ))) := by
  rw [horizontalOutgoingGraph_product hR σ 1 ν z (by linarith),
    horizontalPlanarArc_outgoing_coordinates hR 1 hν z.1 hz]

end JainFirst.Pairwise.GraphTrace
