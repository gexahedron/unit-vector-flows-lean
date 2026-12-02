module

public import JainFirst.Pairwise.TrineScalarTailDecay
public import JainFirst.Pairwise.TrineSemilinearTailJets
import all JainFirst.Pairwise.TrineScalarTailDecay
import all JainFirst.Pairwise.TrineSemilinearTailJets

/-!
# Uniform all-order asymptotics of the prescribed scalar end equations

Only the original smooth equation, its literal traces, finite longitudinal
energy and uniform zero limit enter the structural data below. The local
nonlinear action theorem constructs exponential energy and value tails;
the fixed-principal elliptic theorem then constructs all pointwise jets.
The final positive rate precedes both critical signs and every solution.
-/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Pairwise

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "T" => Icc (0 : ℝ) 1
set_option quotPrecheck false in
local notation "S" => (univ : Set ℝ) ×ˢ T
local notation "RLine" => Native.StripAnalysis.scalarStripRealLine

/-- Structural data of an actual scalar positive end. In particular no
gradient decay, value-tail integrability or weighted membership is included. -/
structure ScalarPositiveTailData (F : ℂ → ℂ) (L₀ L₁ : Submodule ℝ ℂ)
    (u : ℝ × ℝ → ℂ) (a : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ u (Ici a ×ˢ T)
  lower : ∀ s ≥ a, u (s, 0) ∈ L₀
  upper : ∀ s ≥ a, u (s, 1) ∈ L₁
  zero_limit : ∀ r > (0 : ℝ), ∀ᶠ s in atTop, ∀ t ∈ T, ‖u (s, t)‖ ≤ r
  equation : ∀ z ∈ Ici a ×ˢ T,
    fderivWithin ℝ u S z (1, 0) + I * fderivWithin ℝ u S z (0, 1) + F (u z) = 0
  finiteEnergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u S z (1, 0)‖ ^ 2) (Ici a ×ˢ T)

/-- The literal full-strip within jets decay at the stated positive end rate. -/
def ScalarPositiveTailAsymptotics (u : ℝ × ℝ → ℂ) (rate : ℝ) : Prop :=
  ∀ k : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ s in atTop, ∀ t ∈ T,
    ‖iteratedFDerivWithin ℝ k u S (s, t)‖ ≤ C * Real.exp (-rate * s)

theorem ScalarPositiveTailAsymptotics.mono {u : ℝ × ℝ → ℂ} {rate rate' : ℝ}
    (h : ScalarPositiveTailAsymptotics u rate) (h' : rate' ≤ rate) :
    ScalarPositiveTailAsymptotics u rate' := by
  intro k
  obtain ⟨C, hC, hjet⟩ := h k
  refine ⟨C, hC, ?_⟩
  filter_upwards [hjet, eventually_ge_atTop (0 : ℝ)] with s hs hnon t ht
  exact (hs t ht).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right h' hnon])) hC)

private def scalarTailPrincipal : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ I

private theorem scalarTailPrincipal_square : scalarTailPrincipal * scalarTailPrincipal = -1 := by
  ext z
  change I * (I * z) = -z
  rw [← mul_assoc, I_mul_I, neg_one_mul]

private def scalarImaginaryReflection : ℂ ≃ₗᵢ[ℝ] ℂ :=
  Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ)

@[simp] private theorem scalarImaginaryReflection_apply (z : ℂ) :
    scalarImaginaryReflection z = -star z := rfl

private theorem scalarConjugation_involutive : Involutive Complex.conjLIE := by
  intro z
  simp

private theorem scalarImaginaryReflection_involutive : Involutive scalarImaginaryReflection := by
  intro z
  simp

private theorem scalarConjugation_principal (z : ℂ) :
    Complex.conjLIE (scalarTailPrincipal z) = -scalarTailPrincipal (Complex.conjLIE z) := by
  change star (I * z) = -(I * star z)
  simp

private theorem scalarImaginaryReflection_principal (z : ℂ) :
    scalarImaginaryReflection (scalarTailPrincipal z) =
      -scalarTailPrincipal (scalarImaginaryReflection z) := by
  change -star (I * z) = -(I * -star z)
  simp

private theorem scalarConjugation_fixed_of_real {z : ℂ} (hz : z ∈ RLine) :
    Complex.conjLIE z = z := by
  have hi := Native.StripAnalysis.mem_scalarStripRealLine.mp hz
  apply Complex.ext
  · rfl
  · change -z.im = z.im
    rw [hi, neg_zero]

private theorem scalarImaginaryReflection_fixed_of_imaginary {z : ℂ}
    (hz : z ∈ Submodule.span ℝ {I}) : scalarImaginaryReflection z = z := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  simp [Complex.real_smul]

/-- Away from its finite cut, the derivative of a tail is precisely the
derivative within the original full closed strip. -/
theorem fderivWithin_scalarTail_eq_fullStrip {u : ℝ × ℝ → ℂ} {a s t : ℝ}
    (hu : ContDiffOn ℝ 1 u (Ici a ×ˢ T)) (hs : a < s) (ht : t ∈ T) :
    fderivWithin ℝ u (Ici a ×ˢ T) (s, t) = fderivWithin ℝ u S (s, t) := by
  have hset : Ici a ×ˢ T = S ∩ Prod.fst ⁻¹' Ici a := by
    ext z
    exact ⟨fun hz ↦ ⟨⟨mem_univ _, hz.2⟩, hz.1⟩,
      fun hz ↦ ⟨hz.2, hz.1.2⟩⟩
  have hnear : Ici a ×ˢ T ∈ 𝓝[S] (s, t) := by
    rw [hset]
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (continuous_fst.continuousAt.preimage_mem_nhds (Ici_mem_nhds hs)))
  exact (fderivWithin_of_mem_nhdsWithin hnear
    ((uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one) (s, t) ⟨mem_univ _, ht⟩)
    (hu.differentiableOn one_ne_zero (s, t) ⟨hs.le, ht⟩)).symm

/-- A structural positive end may always move its cut beyond the original
one; the tail equation and finite longitudinal energy then use identical
derivatives to those in the full-strip data. -/
theorem ScalarPositiveTailData.cut {F : ℂ → ℂ} {L₀ L₁ : Submodule ℝ ℂ}
    {u : ℝ × ℝ → ℂ} {a : ℝ} (h : ScalarPositiveTailData F L₀ L₁ u a) :
    let b := a + 1
    (ContDiffOn ℝ ∞ u (Ici b ×ˢ T)) ∧
    (∀ s ≥ b, u (s, 0) ∈ L₀) ∧ (∀ s ≥ b, u (s, 1) ∈ L₁) ∧
    (∀ z ∈ Ici b ×ˢ T,
      fderivWithin ℝ u (Ici b ×ˢ T) z (1, 0) +
        I * fderivWithin ℝ u (Ici b ×ˢ T) z (0, 1) + F (u z) = 0) ∧
    IntegrableOn (scalarTailEnergyDensity u b) (Ici b ×ˢ T) := by
  let b := a + 1
  have hab : a < b := by dsimp [b]; linarith
  have hsub : Ici b ×ˢ T ⊆ Ici a ×ˢ T :=
    prod_mono (Ici_subset_Ici.mpr hab.le) subset_rfl
  have hD (z : ℝ × ℝ) (hz : z ∈ Ici b ×ˢ T) :
      fderivWithin ℝ u (Ici b ×ˢ T) z = fderivWithin ℝ u S z :=
    (fderivWithin_scalarTail_restrict hab.le (h.smooth.of_le (by simp)) hz).trans
      (fderivWithin_scalarTail_eq_fullStrip (h.smooth.of_le (by simp))
        (hab.trans_le hz.1) hz.2)
  refine ⟨h.smooth.mono hsub, fun s hs ↦ h.lower s (hab.le.trans hs),
    fun s hs ↦ h.upper s (hab.le.trans hs), ?_, ?_⟩
  · intro z hz
    rw [hD z hz]
    exact h.equation z (hsub hz)
  · apply (h.finiteEnergy.mono_set hsub).congr_fun ?_
      (measurableSet_Ici.prod measurableSet_Icc)
    intro z hz
    unfold scalarTailEnergyDensity
    rw [hD z hz]

private theorem scalarTail_allOrders_of_energy_valueDecay
    {F : ℂ → ℂ} {L₀ L₁ : Submodule ℝ ℂ} {u : ℝ × ℝ → ℂ}
    {a b δ B : ℝ} (h : ScalarPositiveTailData F L₀ L₁ u a)
    (hF : ContDiff ℝ ∞ F) (hF₀ : F 0 = 0) (hab : a ≤ b)
    (hδ : 0 < δ) (hB : 0 ≤ B) (hdecay : ScalarTailEnergyValueDecay u b δ B)
    (R₀ R₁ : ℂ ≃ₗᵢ[ℝ] ℂ) (hR₀ : Involutive R₀) (hR₁ : Involutive R₁)
    (hAR₀ : ∀ z, R₀ (scalarTailPrincipal z) = -scalarTailPrincipal (R₀ z))
    (hAR₁ : ∀ z, R₁ (scalarTailPrincipal z) = -scalarTailPrincipal (R₁ z))
    (htrace₀ : ∀ z ∈ L₀, R₀ z = z) (htrace₁ : ∀ z ∈ L₁, R₁ z = z) :
    ScalarPositiveTailAsymptotics u (δ / 2) := by
  let E₀ := ∫ z in Ici b ×ˢ T, scalarTailEnergyDensity u b z
  let E := (B * E₀) * Real.exp (2 * δ * b)
  have hE₀ : 0 ≤ E₀ := integral_nonneg fun z ↦ sq_nonneg _
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg hB hE₀) (Real.exp_pos _).le
  have hsub : Ici b ×ˢ T ⊆ Ici a ×ˢ T :=
    prod_mono (Ici_subset_Ici.mpr hab) subset_rfl
  have hL2 (s : ℝ) (hs : b ≤ s) :
      (∫ z in Ici s ×ˢ T, ‖u z‖ ^ 2) ≤ E * Real.exp (-(2 * δ) * s) := by
    calc
      _ ≤ (B * E₀) * Real.exp (-(2 * δ) * (s - b)) := (hdecay.2 s hs).2
      _ = E * Real.exp (-(2 * δ) * s) := by
        have hexp : Real.exp (-(2 * δ) * (s - b)) =
            Real.exp (2 * δ * b) * Real.exp (-(2 * δ) * s) := by
          rw [← Real.exp_add]
          congr 1
          ring
        dsimp only [E]
        rw [hexp]
        ring
  have hcr (s : ℝ) (hs : b ≤ s) (t : ℝ) (ht : t ∈ T) :
      fderivWithin ℝ u S (s, t) (1, 0) +
        scalarTailPrincipal (fderivWithin ℝ u S (s, t) (0, 1)) = -F (u (s, t)) := by
    exact eq_neg_of_add_eq_zero_left (h.equation (s, t) ⟨hab.trans hs, ht⟩)
  have hforcing₀ : (fun z ↦ -F z) 0 = 0 := by
    change -F 0 = 0
    rw [hF₀, neg_zero]
  have hjet := TrineTail.exists_semilinear_tail_allOrders_of_L2_tail
    scalarTailPrincipal scalarTailPrincipal_square R₀ R₁ hR₀ hR₁ hAR₀ hAR₁
    (fun z ↦ -F z) hF.neg hforcing₀ (h.smooth.mono hsub) hcr
    (fun s hs ↦ htrace₀ _ (h.lower s (hab.trans hs)))
    (fun s hs ↦ htrace₁ _ (h.upper s (hab.trans hs)))
    (M := 1) zero_le_one hE (mul_pos two_pos hδ) (h.zero_limit 1 zero_lt_one)
    hdecay.1 hL2
  simpa only [ScalarPositiveTailAsymptotics, show (2 * δ) / 4 = δ / 2 by ring] using hjet

/-- The normal equation has a positive all-order pointwise rate chosen
before every actual finite-energy scalar end with its literal traces. -/
theorem exists_scalarNormalEnd_positiveTail_asymptotics :
    ∃ γ > (0 : ℝ), ∀ (a : ℝ) (u : ℝ × ℝ → ℂ),
      ScalarPositiveTailData (fun _ ↦ 0) RLine (Submodule.span ℝ {I}) u a →
      ScalarPositiveTailAsymptotics u γ := by
  obtain ⟨δ, hδ, B, hB, henergy⟩ := exists_scalarNormalEnd_positiveTail_decay
  refine ⟨δ / 2, div_pos hδ two_pos, ?_⟩
  intro a u h
  obtain ⟨hsmooth, hlow, hupp, hpde, hei⟩ := h.cut
  have hpde' : ∀ z ∈ Ici (a + 1) ×ˢ T,
      fderivWithin ℝ u (Ici (a + 1) ×ˢ T) z (1, 0) +
        I * fderivWithin ℝ u (Ici (a + 1) ×ˢ T) z (0, 1) = 0 := by
    intro z hz
    simpa only [add_zero] using hpde z hz
  have hdecay := henergy (a + 1) u (hsmooth.of_le (by simp)) hlow hupp hpde' hei
  exact scalarTail_allOrders_of_energy_valueDecay h contDiff_const rfl
    (by linarith) hδ hB.le hdecay Complex.conjLIE scalarImaginaryReflection
    scalarConjugation_involutive scalarImaginaryReflection_involutive
    scalarConjugation_principal scalarImaginaryReflection_principal
    (fun z hz ↦ scalarConjugation_fixed_of_real hz)
    (fun z hz ↦ scalarImaginaryReflection_fixed_of_imaginary hz)

end JainFirst.Pairwise

namespace JainFirst.Pairwise.TrineAmbient

open JainFirst.Pairwise

local notation "RLine" => Native.StripAnalysis.scalarStripRealLine

/-- Actual tangent positive ends have all-order pointwise decay, with a
common rate for every solution at the selected critical sign. -/
theorem exists_trineScalarEnd_positiveTail_asymptotics {ε : ℝ}
    (hε : 0 < ε) (hπ : 2 * ε ≤ Real.pi) (input : Bool) :
    ∃ γ > (0 : ℝ), ∀ (a : ℝ) (u : ℝ × ℝ → ℂ),
      ScalarPositiveTailData (trineScalarEndForce ε (trineConstantAngle input))
        RLine RLine u a → ScalarPositiveTailAsymptotics u γ := by
  obtain ⟨δ, hδ, B, hB, henergy⟩ :=
    exists_trineScalarEnd_eventually_positiveTail_decay hε hπ input
  refine ⟨δ / 2, div_pos hδ two_pos, ?_⟩
  intro a u h
  obtain ⟨hsmooth, hlow, hupp, hpde, hei⟩ := h.cut
  obtain ⟨b, hb, hdecay⟩ := henergy (a + 1) u (hsmooth.of_le (by simp)) hlow hupp
    h.zero_limit hpde hei
  exact scalarTail_allOrders_of_energy_valueDecay h
    (contDiff_trineScalarEndForce ε (trineConstantAngle input))
    (trineScalarEndForce_zero (sin_trineConstantAngle input) ε)
    (by linarith) hδ hB.le hdecay Complex.conjLIE Complex.conjLIE
    scalarConjugation_involutive scalarConjugation_involutive
    scalarConjugation_principal scalarConjugation_principal
    (fun z hz ↦ scalarConjugation_fixed_of_real hz)
    (fun z hz ↦ scalarConjugation_fixed_of_real hz)

/-- One positive rate works simultaneously for the two actual tangent signs
and both real/imaginary normal blocks, before any end solution is chosen. -/
theorem exists_trineScalarEnd_uniform_positiveTail_asymptotics {ε : ℝ}
    (hε : 0 < ε) (hπ : 2 * ε ≤ Real.pi) :
    ∃ γ > (0 : ℝ),
      (∀ (input : Bool) (a : ℝ) (u : ℝ × ℝ → ℂ),
        ScalarPositiveTailData (trineScalarEndForce ε (trineConstantAngle input))
          RLine RLine u a → ScalarPositiveTailAsymptotics u γ) ∧
      (∀ (a : ℝ) (u : ℝ × ℝ → ℂ),
        ScalarPositiveTailData (fun _ ↦ 0) RLine (Submodule.span ℝ {I}) u a →
          ScalarPositiveTailAsymptotics u γ) := by
  obtain ⟨γ₀, hγ₀, h₀⟩ := exists_trineScalarEnd_positiveTail_asymptotics hε hπ false
  obtain ⟨γ₁, hγ₁, h₁⟩ := exists_trineScalarEnd_positiveTail_asymptotics hε hπ true
  obtain ⟨γN, hγN, hN⟩ := exists_scalarNormalEnd_positiveTail_asymptotics
  let γ := min γ₀ (min γ₁ γN)
  refine ⟨γ, lt_min hγ₀ (lt_min hγ₁ hγN), ?_, ?_⟩
  · intro input a u h
    cases input
    · exact (h₀ a u h).mono (min_le_left _ _)
    · exact (h₁ a u h).mono ((min_le_right _ _).trans (min_le_left _ _))
  · intro a u h
    exact (hN a u h).mono ((min_le_right _ _).trans (min_le_right _ _))

end JainFirst.Pairwise.TrineAmbient
