module

public import JainFirst.Pairwise.OutgoingTraceDeformation
public import JainFirst.Pairwise.IncomingTraceCoordinates

/-!
# Shortening both incoming product ends by one ambient formula

The two horizontal incoming branches have the same planar derivative.
Their end signs therefore need not be recovered to define the contraction.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped unitInterval ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

set_option backward.isDefEq.respectTransparency false

/-- Shorten the positive tail at the chosen section, fixing all smaller values. -/
def incomingClamp (Q : ℝ) (t : I) (q : ℝ) : ℝ := q - (t : ℝ) * max (q - Q) 0

@[simp] theorem incomingClamp_zero (Q q : ℝ) : incomingClamp Q 0 q = q := by
  simp [incomingClamp]

@[simp] theorem incomingClamp_one (Q q : ℝ) : incomingClamp Q 1 q = min q Q := by
  by_cases hq : q ≤ Q
  · simp [incomingClamp, max_eq_right (sub_nonpos.mpr hq), min_eq_left hq]
  · have hq' := le_of_not_ge hq
    simp [incomingClamp, max_eq_left (sub_nonneg.mpr hq'), min_eq_right hq']

theorem incomingClamp_of_le (Q : ℝ) (t : I) {q : ℝ} (hq : q ≤ Q) :
    incomingClamp Q t q = q := by
  simp [incomingClamp, max_eq_right (sub_nonpos.mpr hq)]

theorem incomingClamp_ge (Q : ℝ) (t : I) {q : ℝ} (hq : Q ≤ q) :
    Q ≤ incomingClamp Q t q := by
  simp only [incomingClamp, max_eq_left (sub_nonneg.mpr hq)]
  nlinarith [t.property.2]

theorem incomingClamp_nonneg {Q : ℝ} (hQ : 0 ≤ Q) (t : I) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ incomingClamp Q t q := by
  rcases le_total q Q with h | h
  · rw [incomingClamp_of_le Q t h]
    exact hq
  · exact hQ.trans (incomingClamp_ge Q t h)

theorem continuous_incomingClamp (Q : ℝ) :
    Continuous (fun p : I × ℝ => incomingClamp Q p.1 p.2) := by
  unfold incomingClamp
  fun_prop

/-- A single planar formula shortens both incoming branches simultaneously. -/
def incomingPlanarContraction (Q : ℝ) (ν : ℂ) (t : I) (z : ℂ) : ℂ :=
  z + ν * (1 + Complex.I) *
    ((incomingClamp Q t (ν⁻¹ * z).re - (ν⁻¹ * z).re : ℝ) : ℂ)

theorem continuous_incomingPlanarContraction (Q : ℝ) (ν : ℂ) :
    Continuous (fun p : I × ℂ => incomingPlanarContraction Q ν p.1 p.2) := by
  unfold incomingPlanarContraction incomingClamp
  fun_prop

@[simp] theorem incomingPlanarContraction_zero (Q : ℝ) (ν z : ℂ) :
    incomingPlanarContraction Q ν 0 z = z := by
  simp [incomingPlanarContraction]

theorem incomingPlanarContraction_fixed (Q : ℝ) (ν : ℂ) (t : I) (z : ℂ)
    (hz : (ν⁻¹ * z).re ≤ Q) : incomingPlanarContraction Q ν t z = z := by
  rw [incomingPlanarContraction, incomingClamp_of_le Q t hz]
  simp

theorem incomingPlanarContraction_base (Q : ℝ) {ν : ℂ} (hν : ν ≠ 0)
    (t : I) (z : ℂ) :
    (ν⁻¹ * incomingPlanarContraction Q ν t z).re = incomingClamp Q t (ν⁻¹ * z).re := by
  have hm (d : ℝ) : ν⁻¹ * (ν * (1 + Complex.I) * (d : ℂ)) =
      (1 + Complex.I) * (d : ℂ) := by
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hν, one_mul]
  rw [incomingPlanarContraction, mul_add, Complex.add_re, hm]
  simp

/-- On either genuine incoming product branch the ambient formula is exactly
the contraction of the retained coordinate. -/
theorem incomingPlanarContraction_arc {R : ℝ} (hR : 0 < R) (κ Q : ℝ)
    (hQ : 5 * R < Q) {ν : ℂ} (hν : ν ≠ 0) (t : I) (q : ℝ) (hq : Q ≤ q) :
    incomingPlanarContraction Q ν t (horizontalPlanarArc R κ ν q) =
      horizontalPlanarArc R κ ν (incomingClamp Q t q) := by
  rw [incomingPlanarContraction, horizontalPlanarArc_base R κ hν,
    horizontalPlanarArc, horizontalPlanarArc, horizontalPlanarHeight_incoming hR κ q
      (hQ.trans_le hq), horizontalPlanarHeight_incoming hR κ _
      (hQ.trans_le (incomingClamp_ge Q t hq))]
  push_cast
  ring

/-- The reduced complex coordinate is unchanged throughout the contraction. -/
def incomingTraceContraction (Q : ℝ) (ν : ℂ) (t : I) (z : ℂ × ℂ) : ℂ × ℂ :=
  (incomingPlanarContraction Q ν t z.1,z.2)

theorem continuous_incomingTraceContraction (Q : ℝ) (ν : ℂ) :
    Continuous (fun p : I × (ℂ × ℂ) => incomingTraceContraction Q ν p.1 p.2) :=
  ((continuous_incomingPlanarContraction Q ν).comp
    (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd

@[simp] theorem incomingTraceContraction_zero (Q : ℝ) (ν : ℂ) (z : ℂ × ℂ) :
    incomingTraceContraction Q ν 0 z = z := by
  simp [incomingTraceContraction]

@[simp] theorem incomingTraceContraction_snd (Q : ℝ) (ν : ℂ) (t : I) (z : ℂ × ℂ) :
    (incomingTraceContraction Q ν t z).2 = z.2 := rfl

/-- The complete incoming tails can be shortened inside the actual completed
trace, without an assumed product identification or ambient embedding. -/
theorem incomingTraceContraction_mem_completed {R : ℝ} (hR : 0 < R)
    (Q : ℝ) (hQ : 5 * R < Q) {ν : ℂ} (hdiag : ν.re = -ν.im) (hν : ν ≠ 0)
    (t : I) {z : ℂ × ℂ} (hz : z ∈ range (completedLocalTrace R ν)) :
    incomingTraceContraction Q ν t z ∈ range (completedLocalTrace R ν) := by
  by_cases hq : (ν⁻¹ * z.1).re ≤ Q
  · simpa only [incomingTraceContraction, incomingPlanarContraction_fixed Q ν t z.1 hq,
      Prod.eta] using hz
  · obtain ⟨p,rfl⟩ := hz
    have hb := congrArg Prod.fst (handleAmbientBase_completedHandle R hν p)
    change (ν⁻¹ * (completedLocalTrace R ν p).1).re =
      (stretchedHandleBase R p).1 at hb
    rw [hb] at hq
    have hp : Q ≤ (stretchedHandleBase R p).1 := (lt_of_not_ge hq).le
    let b : incomingEndDomain R := ⟨(incomingClamp Q t (stretchedHandleBase R p).1,
      (stretchedHandleBase R p).2), hQ.trans_le (incomingClamp_ge Q t hp)⟩
    refine ⟨incomingTraceCoordinates hR (roundedHandleEndSign p) (roundedHandleEndSign_sq p) b, ?_⟩
    rw [completedLocalTrace_incoming_coordinates hR _ _ hdiag,
      completedLocalTrace_incoming_horizontal hR hdiag p (hQ.trans_le hp)]
    change ((⟨-ν.im * (2 * incomingClamp Q t (stretchedHandleBase R p).1 -
      4 * R * (roundedHandleEndSign p + 1)), 4 * R * (roundedHandleEndSign p + 1) * ν.im⟩ : ℂ),
      _) = (incomingPlanarContraction Q ν t
        (⟨-ν.im * (2 * (stretchedHandleBase R p).1 - 4 * R * (roundedHandleEndSign p + 1)),
          4 * R * (roundedHandleEndSign p + 1) * ν.im⟩ : ℂ), _)
    refine Prod.ext ?_ rfl
    rw [← horizontalPlanarArc_incoming_coordinates hR _ hdiag _
      (hQ.trans_le (incomingClamp_ge Q t hp)),
      ← horizontalPlanarArc_incoming_coordinates hR _ hdiag _ (hQ.trans_le hp)]
    exact (incomingPlanarContraction_arc hR _ Q hQ hν t _ hp).symm

theorem incomingTraceContraction_one_base_le (Q : ℝ) {ν : ℂ} (hν : ν ≠ 0)
    (z : ℂ × ℂ) : (ν⁻¹ * (incomingTraceContraction Q ν 1 z).1).re ≤ Q := by
  change (ν⁻¹ * incomingPlanarContraction Q ν 1 z.1).re ≤ Q
  rw [incomingPlanarContraction_base Q hν, incomingClamp_one]
  exact min_le_right _ _

end JainFirst.Pairwise.GraphTrace
