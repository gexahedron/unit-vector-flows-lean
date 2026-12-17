module

public import JainFirst.Pairwise.HorizontalPlanarCaps
public import JainFirst.Pairwise.IncomingTraceCoordinates
import TauCeti.Geometry.Manifold.MFDeriv.Basic

/-!
# Exact local fibres at the two ends of the completed trace

The negative retained planar end has two disjoint rounded arcs on one
planar coordinate. The positive retained planar end has one real line and
one imaginary line on distinct planar coordinates.
-/

@[expose] public noncomputable section

open Set Topology TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open RoundedAbsoluteValue

set_option backward.isDefEq.respectTransparency false

local notation "ν" => horizontalTraceRotation
local notation "νi" => Complex.im horizontalTraceRotation

/-- One of the two rounded fibre arcs in the original surgery coordinates. -/
def horizontalHandleFibreArc (R σ t : ℝ) : ℂ :=
  ν * (((σ * scaled R t : ℝ) : ℂ) - Complex.I * (t : ℂ))

theorem contDiff_horizontalHandleFibreArc (R σ : ℝ) :
    ContDiff ℝ ∞ (horizontalHandleFibreArc R σ) := by
  unfold horizontalHandleFibreArc
  exact contDiff_const.mul
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_scaled R))).sub
      (contDiff_const.mul Complex.ofRealCLM.contDiff))

theorem horizontalHandleFibreArc_readback (R σ t : ℝ) :
    -(ν⁻¹ * horizontalHandleFibreArc R σ t).im = t := by
  simp [horizontalHandleFibreArc, horizontalTraceRotation_ne_zero]

/-- At each fixed negative planar coordinate, both arcs are smooth embeddings
with the actual retained fibre coordinate as inverse. -/
theorem horizontalHandleFibreArc_isSmoothEmbedding (R σ : ℝ) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (horizontalHandleFibreArc R σ) := by
  let read : ℂ → ℝ := fun z ↦ -(ν⁻¹ * z).im
  have hr : ContDiff ℝ ∞ read :=
    (Complex.imCLM.contDiff.comp (contDiff_const.mul contDiff_id)).neg
  have hs := (contDiff_horizontalHandleFibreArc R σ).contMDiff
  have hr' := hr.contMDiff
  have hleft : Function.LeftInverse read (horizontalHandleFibreArc R σ) :=
    horizontalHandleFibreArc_readback R σ
  refine ⟨hs.isImmersion_of_injective_mfderiv (by simp) (fun t ↦ ?_), ?_⟩
  · exact mfderiv_injective_of_leftInverse (hr'.mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp)) hleft
  · exact IsEmbedding.of_comp hs.continuous hr.continuous
      (f := horizontalHandleFibreArc R σ) (g := read) (by
        rw [hleft.comp_eq_id]
        exact IsEmbedding.id)

private theorem horizontalHandleFibreArc_signed_real (R σ t : ℝ) :
    (ν⁻¹ * horizontalHandleFibreArc R σ t).re = σ * scaled R t := by
  simp [horizontalHandleFibreArc, horizontalTraceRotation_ne_zero]

/-- The two rounded arcs occupy opposite open half-planes in the rotated fibre. -/
theorem horizontalHandleFibreArc_disjoint {R : ℝ} (hR : 0 < R) :
    Disjoint (range (horizontalHandleFibreArc R 1))
      (range (horizontalHandleFibreArc R (-1))) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨t, rfl⟩ ⟨u, he⟩
  have ht := congrArg (fun w : ℂ ↦ (ν⁻¹ * w).re) he
  simp only [horizontalHandleFibreArc_signed_real, one_mul, neg_one_mul] at ht
  linarith [scaled_pos hR t, scaled_pos hR u]

private theorem rotation_fibre_coordinates (a t : ℝ) :
    ν * ((a : ℂ) - Complex.I * (t : ℂ)) =
      (⟨νi * (t - a), νi * (t + a)⟩ : ℂ) := by
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
    rw [horizontalTraceRotation_re] <;> ring

private theorem rotation_fibre_real (t : ℝ) :
    ν * ((((-1 : ℝ) * t : ℝ) : ℂ) - Complex.I * (t : ℂ)) = (2 * νi * t : ℝ) := by
  rw [rotation_fibre_coordinates]
  apply Complex.ext
  · simp
    ring
  · simp

private theorem rotation_fibre_imaginary (t : ℝ) :
    ν * (((1 * t : ℝ) : ℂ) - Complex.I * (t : ℂ)) =
      Complex.I * (2 * νi * t : ℝ) := by
  rw [rotation_fibre_coordinates]
  apply Complex.ext
  · simp
  · simp
    ring

/-- At positive fibre time the positive branch is on the positive imaginary
ray and the negative branch is on the positive real ray. -/
theorem horizontalHandleFibreArc_positive_tails {R t : ℝ} (hR : 0 < R) (ht : R < t) :
    0 < 2 * νi * t ∧
      horizontalHandleFibreArc R 1 t = Complex.I * (2 * νi * t : ℝ) ∧
      horizontalHandleFibreArc R (-1) t = (2 * νi * t : ℝ) := by
  have ht0 : 0 < t := hR.trans ht
  have h := scaled_eq_abs_of_radius_le hR (t := t) (by rw [abs_of_pos ht0]; exact ht.le)
  rw [abs_of_pos ht0] at h
  refine ⟨mul_pos (mul_pos (by norm_num) horizontalTraceRotation_im_pos) ht0, ?_, ?_⟩
  · rw [horizontalHandleFibreArc, h, rotation_fibre_imaginary]
  · rw [horizontalHandleFibreArc, h, rotation_fibre_real]

/-- At negative fibre time the positive branch is on the negative real ray
and the negative branch is on the negative imaginary ray. -/
theorem horizontalHandleFibreArc_negative_tails {R t : ℝ} (hR : 0 < R) (ht : t < -R) :
    2 * νi * t < 0 ∧
      horizontalHandleFibreArc R 1 t = (2 * νi * t : ℝ) ∧
      horizontalHandleFibreArc R (-1) t = Complex.I * (2 * νi * t : ℝ) := by
  have ht0 : t < 0 := by linarith
  have h := scaled_eq_abs_of_radius_le hR (t := t) (by rw [abs_of_neg ht0]; linarith)
  rw [abs_of_neg ht0] at h
  refine ⟨mul_neg_of_pos_of_neg (mul_pos (by norm_num) horizontalTraceRotation_im_pos) ht0,
    ?_, ?_⟩
  · rw [horizontalHandleFibreArc, h, show (1 : ℝ) * (-t) = -1 * t by ring, rotation_fibre_real]
  · rw [horizontalHandleFibreArc, h, show (-1 : ℝ) * (-t) = 1 * t by ring,
      rotation_fibre_imaginary]

private theorem completedLocalTrace_retained_planar (R : ℝ) (p : completedTraceDomain) :
    (ν⁻¹ * (completedLocalTrace R ν p).1).re = (stretchedHandleBase R p).1 :=
  congrArg Prod.fst (handleAmbientBase_completedHandle R horizontalTraceRotation_ne_zero p.val)

/-- At every negative retained planar coordinate, the exact fibre is the two
rounded arcs on their common planar level. -/
theorem completedLocalTrace_mem_before {R q : ℝ} (hR : 0 < R)
    (z : ℂ × ℂ) (hqBase : (ν⁻¹ * z.1).re = q) (hq : q < -5 * R) :
    z ∈ range (completedLocalTrace R ν) ↔
      z.1 = horizontalPlanarArc R 1 ν q ∧
        ∃ σ t : ℝ, σ ^ 2 = 1 ∧ z.2 = horizontalHandleFibreArc R σ t := by
  constructor
  · rintro ⟨p, hp⟩
    have hbase := (completedLocalTrace_retained_planar R p).symm
    rw [hp, hqBase] at hbase
    have htail : (stretchedHandleBase R p).1 < -5 * R := by rwa [hbase]
    have he := hp.symm.trans
      (completedLocalTrace_outgoing_horizontal hR horizontalTraceRotation_re p htail)
    have hplanar := congrArg Prod.fst he
    rw [hbase] at hplanar
    exact ⟨hplanar.trans
        (horizontalPlanarArc_outgoing_coordinates hR 1 horizontalTraceRotation_re q hq).symm,
      roundedHandleSign p, (stretchedHandleBase R p).2, roundedHandleSign_sq p,
      congrArg Prod.snd he⟩
  · rintro ⟨hplanar, σ, t, hσ, ht⟩
    obtain ⟨p, _, _, _, hp⟩ :=
      completedLocalTrace_outgoing_preimage hR σ hσ ν (q, t) (by dsimp; linarith)
    refine ⟨p, hp.trans ?_⟩
    rw [horizontalOutgoingGraph_horizontal_end hR σ horizontalTraceRotation_re (q, t) hq]
    apply Prod.ext
    · exact (horizontalPlanarArc_outgoing_coordinates hR 1 horizontalTraceRotation_re q hq).symm.trans
        hplanar.symm
    · exact ht.symm

private theorem incomingTraceCoordinates_planar_axis {R q t : ℝ} (hR : 0 < R)
    (hq : 5 * R < q) (κ : ℝ) (hκ : κ ^ 2 = 1) :
    completedLocalTrace R ν (incomingTraceCoordinates hR κ hκ ⟨(q, t), hq⟩) =
      (horizontalPlanarArc R κ ν q, ν * (((κ * t : ℝ) : ℂ) - Complex.I * (t : ℂ))) := by
  rw [completedLocalTrace_incoming_coordinates hR κ hκ horizontalTraceRotation_re,
    horizontalPlanarArc_incoming_coordinates hR κ horizontalTraceRotation_re q hq]

/-- At every positive retained planar coordinate, the exact fibres are the
original real and imaginary axes on their respective planar levels. -/
theorem completedLocalTrace_mem_after {R q : ℝ} (hR : 0 < R)
    (z : ℂ × ℂ) (hqBase : (ν⁻¹ * z.1).re = q) (hq : 5 * R < q) :
    z ∈ range (completedLocalTrace R ν) ↔
      (z.1 = horizontalPlanarArc R (-1) ν q ∧ z.2.im = 0) ∨
        (z.1 = horizontalPlanarArc R 1 ν q ∧ z.2.re = 0) := by
  constructor
  · rintro ⟨p, hp⟩
    have hbase := (completedLocalTrace_retained_planar R p).symm
    rw [hp, hqBase] at hbase
    have htail : 5 * R < (stretchedHandleBase R p).1 := by rwa [hbase]
    have he := hp.symm.trans
      (completedLocalTrace_incoming_horizontal hR horizontalTraceRotation_re p htail)
    rw [hbase, ← horizontalPlanarArc_incoming_coordinates hR _ horizontalTraceRotation_re q hq] at he
    rcases sq_eq_one_iff.mp (roundedHandleEndSign_sq p) with hκ | hκ
    · rw [hκ, rotation_fibre_imaginary] at he
      exact Or.inr ⟨congrArg Prod.fst he, by rw [he]; simp⟩
    · rw [hκ, rotation_fibre_real] at he
      exact Or.inl ⟨congrArg Prod.fst he, by rw [he]; simp⟩
  · have hscale : 2 * νi ≠ 0 := mul_ne_zero (by norm_num) horizontalTraceRotation_im_pos.ne'
    rintro (⟨hplanar, hi⟩ | ⟨hplanar, hr⟩)
    · let t := z.2.re / (2 * νi)
      refine ⟨incomingTraceCoordinates hR (-1) (by norm_num) ⟨(q, t), hq⟩, ?_⟩
      rw [incomingTraceCoordinates_planar_axis hR hq (-1) (by norm_num), rotation_fibre_real]
      apply Prod.ext hplanar.symm
      apply Complex.ext
      · change 2 * νi * (z.2.re / (2 * νi)) = z.2.re
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hscale]
      · exact hi.symm
    · let t := z.2.im / (2 * νi)
      refine ⟨incomingTraceCoordinates hR 1 (by norm_num) ⟨(q, t), hq⟩, ?_⟩
      rw [incomingTraceCoordinates_planar_axis hR hq 1 (by norm_num), rotation_fibre_imaginary]
      apply Prod.ext hplanar.symm
      apply Complex.ext
      · simpa only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, one_mul, sub_zero] using hr.symm
      · simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, one_mul, zero_add]
        change 2 * νi * (z.2.im / (2 * νi)) = z.2.im
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hscale]

end JainFirst.Pairwise.GraphTrace
