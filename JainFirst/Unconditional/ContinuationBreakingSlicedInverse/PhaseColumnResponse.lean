module

public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumn
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseQuantitativeWindow

/-!
# Normalized response of the actual completed physical columns

One compact physical test is normalized against the supplied original field.
Its actual directional, translation, patch and weight-gauge column has phase
response within a fixed constant times delta divided by the neck of one.
The estimate holds for either breaking sign and every exact comparison
alignment. Thus it remains uniform when the alignment and trace planes vary.

The final convergence statements evaluate these completed columns themselves;
they do not assume a phase-response estimate or its desired limit. The only
patch requirement is its exact physical plateau on the original test support.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Unconditional.ContinuationBreakingSlicedInverse

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The original compact signed physical observation density. -/
def phaseColumnDensity (K : InteriorPhaseTest E) (ξ : Point → E) (w : Point) : ℝ :=
  K.cutoff w * K.covector (ξ w)

theorem continuous_phaseColumnDensity (K : InteriorPhaseTest E) (ξ : Point → E)
    (hξ : ContDiffOn ℝ ∞ ξ openStrip) : Continuous (phaseColumnDensity K ξ) := by
  let g : Point → ℝ := fun w ↦ K.covector (ξ w)
  have hg : ContDiffOn ℝ ∞ g openStrip := K.covector.contDiff.comp_contDiffOn hξ
  exact (hg.contDiff_smul_of_tsupport_subset
    (isOpen_Ioo.preimage continuous_snd) K.smooth.contDiffOn K.interior).continuous

theorem hasCompactSupport_phaseColumnDensity (K : InteriorPhaseTest E) (ξ : Point → E) :
    HasCompactSupport (phaseColumnDensity K ξ) := K.compact.mul_right

/-- The original full-volume normalization is exactly the same one on
the physical open strip, because the fixed test has interior support. -/
theorem integral_phaseColumnDensity (K : InteriorPhaseTest E) (ξ : Point → E)
    (hOne : (∫ w, K.cutoff w * K.covector (ξ w)) = 1) :
    (∫ w, phaseColumnDensity K ξ w ∂ν) = 1 := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := openStrip) (fun w hw ↦ ?_)).trans hOne
  have hZero : K.cutoff w = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hw (K.interior h))
  simp [phaseColumnDensity, hZero]

/-- Integrating the actual scalar gauge discrepancy against the same
normalized signed density costs its fixed absolute mass. -/
theorem abs_phaseColumnWeightedMoment_sub_one_le
    (K : InteriorPhaseTest E) (ξ : Point → E)
    (hξ : ContDiffOn ℝ ∞ ξ openStrip)
    (hOne : (∫ w, K.cutoff w * K.covector (ξ w)) = 1)
    {g : Point → ℝ} (hg : Continuous g) {ε : ℝ}
    (hε : ∀ w ∈ tsupport K.cutoff, |g w - 1| ≤ ε) :
    |(∫ w, phaseColumnDensity K ξ w * g w ∂ν) - 1| ≤
      ε * ∫ w, |phaseColumnDensity K ξ w| ∂ν := by
  let d := phaseColumnDensity K ξ
  have hd := continuous_phaseColumnDensity K ξ hξ
  have hc := hasCompactSupport_phaseColumnDensity K ξ
  have hdi : Integrable d ν := hd.integrable_of_hasCompactSupport hc
  have hgi : Integrable (fun w ↦ d w * g w) ν :=
    (hd.mul hg).integrable_of_hasCompactSupport hc.mul_right
  have hdiff : Integrable (fun w ↦ d w * (g w - 1)) ν :=
    (hd.mul (hg.sub continuous_const)).integrable_of_hasCompactSupport hc.mul_right
  have hEq : (fun w ↦ d w * g w - d w) = (fun w ↦ d w * (g w - 1)) := by
    funext w
    ring
  change |(∫ w, d w * g w ∂ν) - 1| ≤ ε * ∫ w, |d w| ∂ν
  rw [← integral_phaseColumnDensity K ξ hOne, ← integral_sub hgi hdi, hEq,
    ← integral_const_mul]
  calc
    |∫ w, d w * (g w - 1) ∂ν| ≤ ∫ w, |d w * (g w - 1)| ∂ν := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := ν) (fun w ↦ d w * (g w - 1)))
    _ ≤ ∫ w, ε * |d w| ∂ν := by
      apply integral_mono_ae hdiff.abs (hdi.abs.const_mul ε)
      filter_upwards with w
      by_cases hw : w ∈ tsupport K.cutoff
      · rw [abs_mul, mul_comm ε]
        exact mul_le_mul_of_nonneg_left (hε w hw) (abs_nonneg _)
      · have hz : d w = 0 := by
          simp [d, phaseColumnDensity, image_eq_zero_of_notMem_tsupport hw]
        simp [hz]

variable {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

/-- Negative breaking: the original positive shift and negative
directional exponential give the exact normalized response, uniformly
in the alignment and actual target trace planes. -/
theorem negative_physicalPatchedColumn_phase_error
    (v : StripW1p δ P 4) (ξ : Point → E)
    (hValue : (fun z ↦ (v.val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • ξ z)
    (hξ : ContDiffOn ℝ ∞ ξ openStrip) (hδ : 0 ≤ δ) (K : InteriorPhaseTest E)
    (hOne : (∫ w, K.cutoff w * K.covector (ξ w)) = 1)
    {ℓ R : ℝ} (hℓ : 0 < ℓ) (hR : 2 * R ≤ ℓ)
    (hK : ∀ w ∈ tsupport K.cutoff, |w.1| ≤ R)
    (e : E ≃L[ℝ] E) (b : StripFibreMap (shiftedStripPlanes P ℓ) Q)
    (hPlateau : ∀ z : Point, z + (ℓ, 0) ∈ tsupport K.cutoff →
      b.toFun z = e.symm.toContinuousLinearMap) :
    |Real.exp (δ * ℓ) * K.sourceFunctional hδ ℓ e
      (physicalPatchedColumn v ℓ (-δ) (by rw [abs_neg, abs_of_nonneg hδ]) b) - 1| ≤
        (δ / ℓ) * ∫ w, |phaseColumnDensity K ξ w| ∂ν := by
  have hRead := scaled_phase_physicalPatchedColumn v ξ hValue hδ K ℓ (-δ)
    (by rw [abs_neg, abs_of_nonneg hδ]) e b hPlateau
  rw [abs_of_pos hℓ] at hRead
  rw [hRead]
  exact abs_phaseColumnWeightedMoment_sub_one_le K ξ hξ hOne
    (g := fun w : Point ↦ Real.exp
      (δ * ℓ - δ * Real.sqrt ((w.1 - ℓ) ^ 2 + 1) + -δ * w.1))
    (by fun_prop)
    (fun w hw ↦ left_diagonal_phase_factor_bound δ hδ hℓ hR (hK w hw))

/-- Positive breaking: the negative shift uses the opposite directional
exponential. The error has the identical constant and original weight. -/
theorem positive_physicalPatchedColumn_phase_error
    (v : StripW1p δ P 4) (ξ : Point → E)
    (hValue : (fun z ↦ (v.val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • ξ z)
    (hξ : ContDiffOn ℝ ∞ ξ openStrip) (hδ : 0 ≤ δ) (K : InteriorPhaseTest E)
    (hOne : (∫ w, K.cutoff w * K.covector (ξ w)) = 1)
    {ℓ R : ℝ} (hℓ : 0 < ℓ) (hR : 2 * R ≤ ℓ)
    (hK : ∀ w ∈ tsupport K.cutoff, |w.1| ≤ R)
    (e : E ≃L[ℝ] E) (b : StripFibreMap (shiftedStripPlanes P (-ℓ)) Q)
    (hPlateau : ∀ z : Point, z + (-ℓ, 0) ∈ tsupport K.cutoff →
      b.toFun z = e.symm.toContinuousLinearMap) :
    |Real.exp (δ * ℓ) * K.sourceFunctional hδ (-ℓ) e
      (physicalPatchedColumn v (-ℓ) δ (by rw [abs_of_nonneg hδ]) b) - 1| ≤
        (δ / ℓ) * ∫ w, |phaseColumnDensity K ξ w| ∂ν := by
  have hRead := scaled_phase_physicalPatchedColumn v ξ hValue hδ K (-ℓ) δ
    (by rw [abs_of_nonneg hδ]) e b hPlateau
  rw [abs_neg, abs_of_pos hℓ] at hRead
  rw [hRead]
  change |(∫ w, phaseColumnDensity K ξ w *
    Real.exp (δ * ℓ - δ * Real.sqrt ((w.1 - -ℓ) ^ 2 + 1) + δ * w.1) ∂ν) - 1| ≤ _
  simp only [sub_neg_eq_add]
  exact abs_phaseColumnWeightedMoment_sub_one_le K ξ hξ hOne
    (g := fun w : Point ↦ Real.exp
      (δ * ℓ - δ * Real.sqrt ((w.1 + ℓ) ^ 2 + 1) + δ * w.1))
    (by fun_prop)
    (fun w hw ↦ right_diagonal_phase_factor_bound δ hδ hℓ hR (hK w hw))

/-- A fixed compact physical test has one support radius before every
neck, comparison alignment and target trace space. -/
theorem exists_phaseColumn_support_radius (K : InteriorPhaseTest E) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ w ∈ tsupport K.cutoff, |w.1| ≤ R := by
  obtain ⟨M, hM⟩ := K.compact.bddAbove_image
    (continuous_abs.comp continuous_fst).continuousOn
  exact ⟨max M 0, le_max_right _ _, fun w hw ↦
    (hM ⟨w, hw, rfl⟩).trans (le_max_left _ _)⟩

/-- The actual negative completed-column response tends to one along
every diverging neck family. Alignments and target trace planes may vary
arbitrarily; only the real patches' eventual plateau identity is used. -/
theorem negative_physicalPatchedColumn_phase_tendsto_one
    (v : StripW1p δ P 4) (ξ : Point → E)
    (hValue : (fun z ↦ (v.val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • ξ z)
    (hξ : ContDiffOn ℝ ∞ ξ openStrip) (hδ : 0 ≤ δ) (K : InteriorPhaseTest E)
    (hOne : (∫ w, K.cutoff w * K.covector (ξ w)) = 1)
    {ι : Type} {l : Filter ι} (neck : ι → ℝ) (hNeck : Tendsto neck l atTop)
    (planes : ι → Bool → ℝ → Submodule ℝ E) (e : ι → E ≃L[ℝ] E)
    (b : ∀ i, StripFibreMap (shiftedStripPlanes P (neck i)) (planes i))
    (hPlateau : ∀ᶠ i in l, ∀ z : Point, z + (neck i, 0) ∈ tsupport K.cutoff →
      (b i).toFun z = (e i).symm.toContinuousLinearMap) :
    Tendsto (fun i ↦ Real.exp (δ * neck i) * K.sourceFunctional hδ (neck i) (e i)
      (physicalPatchedColumn v (neck i) (-δ)
        (by rw [abs_neg, abs_of_nonneg hδ]) (b i))) l (𝓝 1) := by
  obtain ⟨R, _, hR⟩ := exists_phaseColumn_support_radius K
  let mass : ℝ := ∫ w, |phaseColumnDensity K ξ w| ∂ν
  have hBound : ∀ᶠ i in l,
      |Real.exp (δ * neck i) * K.sourceFunctional hδ (neck i) (e i)
        (physicalPatchedColumn v (neck i) (-δ)
          (by rw [abs_neg, abs_of_nonneg hδ]) (b i)) - 1| ≤
        (δ / neck i) * mass := by
    filter_upwards [hNeck.eventually (eventually_gt_atTop 0),
      hNeck.eventually (eventually_ge_atTop (2 * R)), hPlateau] with i hi hRi hb
    exact negative_physicalPatchedColumn_phase_error v ξ hValue hξ hδ K hOne
      hi hRi hR (e i) (b i) hb
  have hSmall : Tendsto (fun i ↦ (δ / neck i) * mass) l (𝓝 0) := by
    simpa only [zero_mul] using
      ((tendsto_const_nhds.div_atTop hNeck :
        Tendsto (fun i ↦ δ / neck i) l (𝓝 0)).mul_const mass)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs] using
    squeeze_zero' (Eventually.of_forall (fun _ ↦ abs_nonneg _)) hBound hSmall

/-- The same convergence on the positive breaking end, with its exact
opposite translation and directional signs. -/
theorem positive_physicalPatchedColumn_phase_tendsto_one
    (v : StripW1p δ P 4) (ξ : Point → E)
    (hValue : (fun z ↦ (v.val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • ξ z)
    (hξ : ContDiffOn ℝ ∞ ξ openStrip) (hδ : 0 ≤ δ) (K : InteriorPhaseTest E)
    (hOne : (∫ w, K.cutoff w * K.covector (ξ w)) = 1)
    {ι : Type} {l : Filter ι} (neck : ι → ℝ) (hNeck : Tendsto neck l atTop)
    (planes : ι → Bool → ℝ → Submodule ℝ E) (e : ι → E ≃L[ℝ] E)
    (b : ∀ i, StripFibreMap (shiftedStripPlanes P (-neck i)) (planes i))
    (hPlateau : ∀ᶠ i in l, ∀ z : Point, z + (-neck i, 0) ∈ tsupport K.cutoff →
      (b i).toFun z = (e i).symm.toContinuousLinearMap) :
    Tendsto (fun i ↦ Real.exp (δ * neck i) * K.sourceFunctional hδ (-neck i) (e i)
      (physicalPatchedColumn v (-neck i) δ (by rw [abs_of_nonneg hδ]) (b i)))
      l (𝓝 1) := by
  obtain ⟨R, _, hR⟩ := exists_phaseColumn_support_radius K
  let mass : ℝ := ∫ w, |phaseColumnDensity K ξ w| ∂ν
  have hBound : ∀ᶠ i in l,
      |Real.exp (δ * neck i) * K.sourceFunctional hδ (-neck i) (e i)
        (physicalPatchedColumn v (-neck i) δ (by rw [abs_of_nonneg hδ]) (b i)) - 1| ≤
        (δ / neck i) * mass := by
    filter_upwards [hNeck.eventually (eventually_gt_atTop 0),
      hNeck.eventually (eventually_ge_atTop (2 * R)), hPlateau] with i hi hRi hb
    exact positive_physicalPatchedColumn_phase_error v ξ hValue hξ hδ K hOne
      hi hRi hR (e i) (b i) hb
  have hSmall : Tendsto (fun i ↦ (δ / neck i) * mass) l (𝓝 0) := by
    simpa only [zero_mul] using
      ((tendsto_const_nhds.div_atTop hNeck :
        Tendsto (fun i ↦ δ / neck i) l (𝓝 0)).mul_const mass)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs] using
    squeeze_zero' (Eventually.of_forall (fun _ ↦ abs_nonneg _)) hBound hSmall

end JainFirst.Unconditional.ContinuationBreakingSlicedInverse
