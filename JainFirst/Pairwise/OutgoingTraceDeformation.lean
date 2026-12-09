module

public import JainFirst.Pairwise.CompletedTraceEnds
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Removing the complete outgoing collar by its retained coordinate

The homotopy changes only the planar coordinate. In particular it preserves
any restriction on the reduced coordinate, before or after circle lifting.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped unitInterval ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

open RoundedAbsoluteValue

set_option backward.isDefEq.respectTransparency false

/-- Contract the negative half-line to zero, fixing the nonnegative half-line. -/
def outgoingClamp (t : I) (q : ℝ) : ℝ := q - (t : ℝ) * min q 0

@[simp] theorem outgoingClamp_zero (q : ℝ) : outgoingClamp 0 q = q := by
  simp [outgoingClamp]

@[simp] theorem outgoingClamp_one (q : ℝ) : outgoingClamp 1 q = max q 0 := by
  by_cases hq : 0 ≤ q
  · simp [outgoingClamp, min_eq_right hq, max_eq_left hq]
  · have hq' := le_of_not_ge hq
    simp [outgoingClamp, min_eq_left hq', max_eq_right hq']

theorem outgoingClamp_of_nonneg (t : I) {q : ℝ} (hq : 0 ≤ q) :
    outgoingClamp t q = q := by simp [outgoingClamp, min_eq_right hq]

theorem outgoingClamp_nonpos (t : I) {q : ℝ} (hq : q ≤ 0) :
    outgoingClamp t q ≤ 0 := by
  simp only [outgoingClamp, min_eq_left hq]
  nlinarith [t.property.2]

theorem continuous_outgoingClamp : Continuous (fun p : I × ℝ => outgoingClamp p.1 p.2) := by
  unfold outgoingClamp
  fun_prop

/-- A global planar formula removes the outgoing collar without choosing a
source inverse or a longitude branch. -/
def outgoingPlanarContraction (R : ℝ) (ν : ℂ) (t : I) (z : ℂ) : ℂ :=
  z + horizontalPlanarArc R 1 ν (outgoingClamp t (ν⁻¹ * z).re) -
    horizontalPlanarArc R 1 ν (ν⁻¹ * z).re

theorem continuous_outgoingPlanarContraction {R : ℝ} (hR : 0 < R) (ν : ℂ) :
    Continuous (fun p : I × ℂ => outgoingPlanarContraction R ν p.1 p.2) := by
  have hγ := (contDiff_horizontalPlanarArc hR 1 ν).continuous
  unfold outgoingPlanarContraction
  exact (continuous_snd.add (hγ.comp (continuous_outgoingClamp.comp
    (continuous_fst.prodMk (by fun_prop))))).sub (hγ.comp (by fun_prop))

@[simp] theorem outgoingPlanarContraction_zero (R : ℝ) (ν z : ℂ) :
    outgoingPlanarContraction R ν 0 z = z := by
  simp [outgoingPlanarContraction]

theorem outgoingPlanarContraction_fixed (R : ℝ) (ν : ℂ) (t : I) (z : ℂ)
    (hz : 0 ≤ (ν⁻¹ * z).re) : outgoingPlanarContraction R ν t z = z := by
  rw [outgoingPlanarContraction, outgoingClamp_of_nonneg t hz]
  exact add_sub_cancel_right _ _

theorem outgoingPlanarContraction_base (R : ℝ) {ν : ℂ} (hν : ν ≠ 0)
    (t : I) (z : ℂ) :
    (ν⁻¹ * outgoingPlanarContraction R ν t z).re = outgoingClamp t (ν⁻¹ * z).re := by
  simp only [outgoingPlanarContraction, mul_sub, mul_add, Complex.add_re, Complex.sub_re,
    horizontalPlanarArc_base R 1 hν]
  ring

theorem outgoingPlanarContraction_arc (R : ℝ) {ν : ℂ} (hν : ν ≠ 0)
    (t : I) (q : ℝ) :
    outgoingPlanarContraction R ν t (horizontalPlanarArc R 1 ν q) =
      horizontalPlanarArc R 1 ν (outgoingClamp t q) := by
  simp [outgoingPlanarContraction, horizontalPlanarArc_base R 1 hν]

/-- The outgoing contraction leaves the reduced complex coordinate fixed. -/
def outgoingTraceContraction (R : ℝ) (ν : ℂ) (t : I) (z : ℂ × ℂ) : ℂ × ℂ :=
  (outgoingPlanarContraction R ν t z.1, z.2)

theorem continuous_outgoingTraceContraction {R : ℝ} (hR : 0 < R) (ν : ℂ) :
    Continuous (fun p : I × (ℂ × ℂ) => outgoingTraceContraction R ν p.1 p.2) :=
  ((continuous_outgoingPlanarContraction hR ν).comp
    (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd

@[simp] theorem outgoingTraceContraction_zero (R : ℝ) (ν : ℂ) (z : ℂ × ℂ) :
    outgoingTraceContraction R ν 0 z = z := by
  simp [outgoingTraceContraction]

@[simp] theorem outgoingTraceContraction_snd (R : ℝ) (ν : ℂ) (t : I) (z : ℂ × ℂ) :
    (outgoingTraceContraction R ν t z).2 = z.2 := rfl

/-- A seam point on either half of the source circle. -/
def outgoingSeamCircle (ε : ℝ) (hε : ε ^ 2 = 1) : Circle :=
  ⟨⟨0,ε⟩, mem_sphere_zero_iff_norm.mpr (by
    have hh : ‖(⟨0,ε⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      simpa [Complex.normSq_apply, pow_two] using hε
    nlinarith [norm_nonneg (⟨0,ε⟩ : ℂ)])⟩

private theorem outgoingSeamCircle_sign (ε τ : ℝ) (hε : ε ^ 2 = 1) :
    roundedHandleSign (τ,outgoingSeamCircle ε hε) = ε := by
  unfold roundedHandleSign outgoingSeamCircle
  rcases sq_eq_one_iff.mp hε with h | h <;> subst ε <;> norm_num

/-- At retained coordinate zero, the outgoing product belongs to the actual
incoming closed-semicircle trace. -/
theorem horizontalOutgoingGraph_zero_mem_incoming {R : ℝ} (hR : 0 < R)
    (ε : ℝ) (hε : ε ^ 2 = 1) (ν : ℂ) (t : ℝ) :
    horizontalOutgoingGraph R ε ν (0,t) ∈ range (horizontalIncomingTrace R ν) := by
  let p : roundedTraceSource := ⟨(ε * t, outgoingSeamCircle ε hε), by
    change 0 ≤ (0 : ℝ)
    exact le_rfl⟩
  have hb : roundedHandleBase R p = (0,t) := by
    dsimp [roundedHandleBase, p, outgoingSeamCircle]
    apply Prod.ext (by ring)
    nlinarith [congrArg (fun x : ℝ => x * t) hε]
  refine ⟨p, ?_⟩
  change horizontalIncomingHandle R ν p = _
  rw [horizontalIncomingHandle_unchanged hR ν p (by rw [hb]; dsimp; linarith),
    globalFlattenedHandle_product hR ν p (by rw [hb]; simp; positivity), hb,
    horizontalOutgoingGraph_unchanged hR ε ν (0,t) (by dsimp; linarith) (by dsimp; positivity),
    outgoingGraph_product R ε ν (0,t) (by dsimp; positivity)]
  rw [show roundedHandleSign p = ε from outgoingSeamCircle_sign ε (ε * t) hε]

/-- Both complete closed outgoing half-planes occur in the completed image,
including their seam at retained coordinate zero. -/
theorem horizontalOutgoingGraph_mem_completed {R : ℝ} (hR : 0 < R)
    (ε : ℝ) (hε : ε ^ 2 = 1) (ν : ℂ) (z : TraceBase) (hz : z.1 ≤ 0) :
    horizontalOutgoingGraph R ε ν z ∈ range (completedLocalTrace R ν) := by
  rcases lt_or_eq_of_le hz with hz | hz
  · obtain ⟨p,_,_,_,hp⟩ := completedLocalTrace_outgoing_preimage hR ε hε ν z hz
    exact ⟨p,hp⟩
  · rw [completedLocalTrace_range hR ν]
    apply Or.inl
    simpa only [← hz, Prod.eta] using horizontalOutgoingGraph_zero_mem_incoming hR ε hε ν z.2

/-- A point of the completed image is in its incoming half exactly when the
retained planar coordinate is nonnegative. -/
theorem completed_mem_incoming_iff {R : ℝ} (hR : 0 < R) {ν : ℂ} (hν : ν ≠ 0)
    {z : ℂ × ℂ} (hz : z ∈ range (completedLocalTrace R ν)) :
    z ∈ range (horizontalIncomingTrace R ν) ↔ 0 ≤ (ν⁻¹ * z.1).re := by
  constructor
  · rintro ⟨p,rfl⟩
    have hb := congrArg Prod.fst (handleAmbientBase_horizontalIncomingHandle R hν p)
    change (ν⁻¹ * (horizontalIncomingTrace R ν p).1).re =
      (roundedHandleBase R p).1 at hb
    rw [hb]
    exact mul_nonneg p.property (scaled_pos hR p.val.1).le
  · intro hq
    obtain ⟨p,rfl⟩ := hz
    have hb := congrArg Prod.fst (handleAmbientBase_completedHandle R hν p)
    change (ν⁻¹ * (completedLocalTrace R ν p).1).re =
      (stretchedHandleBase R p).1 at hb
    rw [hb] at hq
    have hr : 0 ≤ (p.val.2 : ℂ).re := by
      by_contra hn
      have hh := stretchedHandleBase_first_neg hR p ⟨p.property, lt_of_not_ge hn⟩
      linarith
    exact ⟨⟨p.val,hr⟩, (completedHandle_incoming R ν p hr).symm⟩

/-- The explicit outgoing contraction preserves the actual completed trace. -/
theorem outgoingTraceContraction_mem_completed {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) (t : I) {z : ℂ × ℂ}
    (hz : z ∈ range (completedLocalTrace R ν)) :
    outgoingTraceContraction R ν t z ∈ range (completedLocalTrace R ν) := by
  by_cases hq : 0 ≤ (ν⁻¹ * z.1).re
  · simpa only [outgoingTraceContraction, outgoingPlanarContraction_fixed R ν t z.1 hq,
      Prod.eta] using hz
  · rw [completedLocalTrace_range hR ν] at hz
    rcases hz with hz | hz
    · have hp := (completed_mem_incoming_iff hR hν (by
        rw [completedLocalTrace_range hR ν]; exact Or.inl hz)).mp hz
      exact False.elim (hq hp)
    · rcases hz with ⟨w,hw,rfl⟩ | ⟨w,hw,rfl⟩
      all_goals
        change w.1 < 0 at hw
        rw [horizontalOutgoingGraph_product hR _ 1 ν w (by linarith)]
        simp only [outgoingTraceContraction, outgoingPlanarContraction_arc R hν]
        rw [← horizontalOutgoingGraph_product hR _ 1 ν (outgoingClamp t w.1,w.2)
          (by have := outgoingClamp_nonpos t hw.le; dsimp; linarith)]
      · exact horizontalOutgoingGraph_mem_completed hR 1 (by norm_num) ν _
          (outgoingClamp_nonpos t hw.le)
      · exact horizontalOutgoingGraph_mem_completed hR (-1) (by norm_num) ν _
          (outgoingClamp_nonpos t hw.le)

theorem outgoingTraceContraction_one_mem_incoming {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) {z : ℂ × ℂ}
    (hz : z ∈ range (completedLocalTrace R ν)) :
    outgoingTraceContraction R ν 1 z ∈ range (horizontalIncomingTrace R ν) := by
  apply (completed_mem_incoming_iff hR hν (outgoingTraceContraction_mem_completed hR hν 1 hz)).mpr
  change 0 ≤ (ν⁻¹ * outgoingPlanarContraction R ν 1 z.1).re
  rw [outgoingPlanarContraction_base R hν, outgoingClamp_one]
  exact le_max_right _ _

end JainFirst.Pairwise.GraphTrace
