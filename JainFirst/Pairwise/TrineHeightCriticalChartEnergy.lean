module

public import JainFirst.Pairwise.TrineHeightCriticalNeckSmallImage
public import JainFirst.StripCompactnessAreaMeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Actual area control in a source-dependent boundary chart

Uniform coercivity converts the half-annulus graph estimate to the actual
area density. The source-area term is retained. The constants are independent
of the two radii and their ratio.
-/

public noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Metric Real Set Topology TauCeti
open scoped ContDiff OnePoint InnerProductSpace

namespace JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- A fixed source-dependent equation has a modulus-independent middle-neck
estimate in its actual area, whenever that area controls coordinate energy. -/
theorem exists_sourceDependent_halfAnnulus_area_smallImage
    {J : ℂ × V → V →L[ℝ] V} {W : Set (ℂ × V)}
    {D : Set ℂ} {K : Set V} {L : Submodule ℝ V}
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W)
    (hD : IsCompact D) (hK : IsCompact K) (hDKW : D ×ˢ K ⊆ W)
    (hJsq : ∀ q ∈ D ×ˢ K, ∀ v, J q (J q v) = -v)
    (hJL : ∀ q ∈ W, q.1.im = 0 → q.2 ∈ L →
      ∀ v ∈ L, ∀ w ∈ L, ⟪v, J q w⟫_ℝ = 0)
    {Ω : SymplecticForm V} {c M c₀ : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hM : 1 ≤ M) (hc₀ : 0 < c₀)
    (htame : ∀ q ∈ D ×ˢ K, ∀ v, c * ‖v‖ ^ 2 ≤ Ω v (J q v))
    (hbound : ∀ q ∈ D ×ˢ K, ‖J q‖ ≤ M)
    (hLΩ : ∀ v ∈ L, ∀ w ∈ L, Ω v w = 0) :
    ∃ δ > 0, ∃ C > 0, ∀ ⦃u : ℂ → V⦄ ⦃e : ℂ → ℝ⦄
      ⦃O : Set ℂ⦄ ⦃z₀ : ℂ⦄ ⦃a b : ℝ⦄,
      0 < a → 0 < b → z₀.im = 0 → IsOpen O →
      {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} ⊆ O →
      ContDiffOn ℝ 3 u (boundaryHalfPlane ∩ O) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        fderivWithin ℝ u boundaryHalfPlane z I =
          J (z, u z) (fderivWithin ℝ u boundaryHalfPlane z 1)) →
      (∀ z ∈ O, z.im = 0 → u z ∈ L) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        z ∈ D ∧ u z ∈ K) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        c₀ * ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2 ≤ e z) →
      IntegrableOn e {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} →
      b ^ 2 + (∫ z in {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, e z) < δ →
      ∀ w₁ ∈ {z : ℂ | 0 ≤ z.im ∧ 2 * a ≤ ‖z - z₀‖ ∧ 3 * ‖z - z₀‖ ≤ 2 * b},
      ∀ w₂ ∈ {z : ℂ | 0 ≤ z.im ∧ 2 * a ≤ ‖z - z₀‖ ∧ 3 * ‖z - z₀‖ ≤ 2 * b},
        ‖u w₁ - u w₂‖ ≤ C * √(b ^ 2 + ∫ z in
          {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, e z) := by
  obtain ⟨δg, hδg, Cg, hCg, hneck⟩ :=
    exists_uniform_sourceDependent_halfAnnulus_smallImage (J := fun _ ↦ J) («ω» := Ω)
      hW (fun _ ↦ hJ) hD hK hDKW
      (fun q hq ↦ (hJ.contDiffAt (hW.mem_nhds (hDKW hq))).tendstoContDiffAt_const)
      (fun _ ↦ hJsq) (fun _ ↦ hJL) hc hc1 hM
  let q := 1 + π + c₀⁻¹
  have hq : 0 < q := by dsimp [q]; positivity
  refine ⟨δg / q, div_pos hδg hq, Cg * √q, mul_pos hCg (sqrt_pos.2 hq), ?_⟩
  intro u e O z₀ a b ha hb hz₀ hO hSO hu hCR huL huK hcoerce he hE w₁ hw₁ w₂ hw₂
  let S := {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}
  have hSc : IsClosed S :=
    (isClosed_le continuous_const continuous_im).inter
      ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
  have hSB : S ⊆ closedBall z₀ b := fun z hz ↦ by
    simpa only [mem_closedBall, dist_eq_norm] using hz.2.2
  have hSK : IsCompact S := (isCompact_closedBall z₀ b).of_isClosed_subset hSc hSB
  have hSS : S ⊆ boundaryHalfPlane ∩ O := fun z hz ↦ ⟨hz.1, hSO hz⟩
  have huniq : UniqueDiffOn ℝ (boundaryHalfPlane ∩ O) :=
    (uniqueDiffOn_setOfPred_le_im 0).inter hO
  have hDu : ContinuousOn (fderivWithin ℝ u boundaryHalfPlane) S :=
    ((hu.continuousOn_fderivWithin huniq (by norm_num)).mono hSS).congr
      fun z hz ↦ (fderivWithin_inter (hO.mem_nhds (hSO hz))).symm
  have hQi : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2) S :=
    ((hDu.clm_apply continuousOn_const).norm.pow 2).integrableOn_compact hSK
  have hSi : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) S :=
    continuousOn_const.integrableOn_compact hSK
  let Q := ∫ z in S, ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2
  let E := ∫ z in S, e z
  have hQ : 0 ≤ Q := setIntegral_nonneg hSc.measurableSet (fun _ _ ↦ sq_nonneg _)
  have hQE : c₀ * Q ≤ E := by
    rw [show Q = _ from rfl, ← integral_const_mul]
    exact setIntegral_mono_on (hQi.const_mul c₀) he hSc.measurableSet hcoerce
  have hEn : 0 ≤ E := (mul_nonneg hc₀.le hQ).trans hQE
  have hQE' : Q ≤ c₀⁻¹ * E := by
    rw [inv_mul_eq_div, le_div_iff₀ hc₀]
    simpa only [mul_comm] using hQE
  have harea : volume.real S ≤ π * b ^ 2 :=
    (measureReal_mono hSB (isCompact_closedBall _ _).measure_ne_top).trans_eq (by
      simp [Measure.real, Complex.volume_closedBall, ENNReal.toReal_ofReal hb.le, mul_comm])
  have hgraph : (∫ z in S, (1 + ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2)) ≤
      q * (b ^ 2 + E) := by
    rw [integral_add hSi hQi]
    simp only [setIntegral_const, smul_eq_mul, mul_one]
    change volume.real S + Q ≤ _
    calc
      _ ≤ π * b ^ 2 + c₀⁻¹ * E := add_le_add harea hQE'
      _ ≤ q * (b ^ 2 + E) := by dsimp [q]; nlinarith [sq_nonneg b, pi_pos, inv_pos.2 hc₀]
  have hsmall : (∫ z in S, (1 + ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2)) < δg :=
    hgraph.trans_lt (by simpa only [mul_comm, E] using (lt_div_iff₀ hq).1 hE)
  have h := hneck (p := ∞) ha hz₀ hO hSO hu hCR
    (fun z hz ↦ htame (z, u z) (huK z hz))
    (fun z hz ↦ hbound (z, u z) (huK z hz)) hLΩ huL huK hsmall w₁ hw₁ w₂ hw₂
  refine h.trans ?_
  calc
    Cg * √(∫ z in S, (1 + ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2)) ≤
        Cg * √(q * (b ^ 2 + E)) := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hgraph) hCg.le
    _ = (Cg * √q) * √(b ^ 2 + E) := by rw [sqrt_mul hq.le]; ring

end JainFirst.StripCompactness
