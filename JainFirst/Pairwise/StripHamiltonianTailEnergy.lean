module

public import JainFirst.StripEndscEnergy
import all JainFirst.StripEndscEnergy
import all JainFirst.StripEndEnergy
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Hamiltonian action and energy on an actual strip tail

The finite-cut identity keeps the Hamiltonian contribution in the action.
An action bound by the slice energy then forces the limiting action to vanish
and gives exponential tail energy. No asymptotic rate or weighted membership
is assumed. All coordinate derivatives are within the closed half-strip.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Interval Topology RealInnerProductSpace

namespace JainFirst

local notation "T" => Icc (0 : ℝ) 1

/-- A finite-cut action identity and a local action estimate determine the
infinite-cut energy and its exponential rate. The action estimate is a
coercive slice estimate, not an end-decay hypothesis. -/
theorem stripTailEnergy_eq_neg_action_and_le_exp
    {q A : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (hqc : ContinuousOn q (Ici a)) (hqi : IntegrableOn q (Ici a))
    (hwindow : ∀ s ≥ a, ∀ b ≥ s, (∫ r in Icc s b, q r) = A b - A s)
    (hbound : ∀ s ≥ a, |A s| ≤ (2 * δ)⁻¹ * q s) :
    ∀ s ≥ a, (∫ r in Ici s, q r) = -A s ∧
      (∫ r in Ici s, q r) ≤ (∫ r in Ici a, q r) *
        Real.exp (-(2 * δ) * (s - a)) := by
  have htail (s : ℝ) (hs : a ≤ s) : (∫ r in Ici s, q r) = -A s := by
    have hlim : Tendsto A atTop (𝓝 (A s + ∫ r in Ici s, q r)) := by
      refine ((tendsto_integral_Ico_integral_Ici s
        (hqi.mono_set (Ici_subset_Ici.mpr hs)) tendsto_id).const_add (A s)).congr' ?_
      filter_upwards [eventually_ge_atTop s] with b hb
      simp only [id_eq]
      rw [← integral_Icc_eq_integral_Ico, hwindow s hs b hb]
      ring
    have hz := eq_zero_of_limit_action_le_integrable
      (inv_pos.mpr (mul_pos two_pos hδ)) hqi hbound hlim
    linarith only [hz]
  have hdecay := stripTailEnergy_le_exp hδ hqc hqi (fun s hs ↦ by
    rw [htail s hs]
    exact (neg_le_abs _).trans (hbound s hs))
  exact fun s hs ↦ ⟨htail s hs, hdecay s hs⟩

/-- The length derivative of a scalar function on a closed half-strip
integrates to the difference of its two actual vertical cuts. -/
theorem integral_stripTail_fderivWithin_fst
    {f : ℝ × ℝ → ℝ} {a s b : ℝ} (has : a ≤ s) (hsb : s ≤ b)
    (hf : ContDiffOn ℝ 1 f (Ici a ×ˢ T)) :
    (∫ z in Icc s b ×ˢ T,
      fderivWithin ℝ f (Ici a ×ˢ T) z (1, 0)) =
      (∫ t in T, f (b, t)) - ∫ t in T, f (s, t) := by
  let Q := Ici a ×ˢ T
  let D := fderivWithin ℝ f Q
  have hsub : Icc (s, (0 : ℝ)) (b, 1) ⊆ Q := by
    intro z hz
    exact ⟨has.trans hz.1.1, hz.1.2, hz.2.2⟩
  have hDc : ContinuousOn D Q :=
    hf.continuousOn_fderivWithin ((uniqueDiffOn_Ici a).prod uniqueDiffOn_Icc_zero_one) le_rfl
  have hInt : IntegrableOn (fun z ↦ D z (1, 0) + (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 1))
      (Icc (s, (0 : ℝ)) (b, 1)) := by
    simpa only [zero_apply, add_zero] using
      ((hDc.clm_apply continuousOn_const).mono hsub).integrableOn_compact isCompact_Icc
  have hnhds (z : ℝ × ℝ) (hz : z ∈ Ioo s b ×ˢ Ioo (0 : ℝ) 1) : Q ∈ 𝓝 z :=
    prod_mem_nhds (Ici_mem_nhds (has.trans_lt hz.1.1)) (Icc_mem_nhds hz.2.1 hz.2.2)
  have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f (fun _ ↦ (0 : ℝ))
    D (fun _ ↦ (0 : (ℝ × ℝ) →L[ℝ] ℝ)) (s, 0) (b, 1) ⟨hsb, zero_le_one⟩
    (hf.continuousOn.mono hsub) continuousOn_const
    (fun z hz ↦ by
      change HasFDerivAt f (fderivWithin ℝ f Q z) z
      rw [fderivWithin_of_mem_nhds (hnhds z hz)]
      exact ((hf.contDiffAt (hnhds z hz)).differentiableAt one_ne_zero).hasFDerivAt)
    (fun z _ ↦ hasFDerivAt_const (0 : ℝ) z) hInt
  simpa only [D, ← Icc_prod_Icc, zero_apply, add_zero,
    intervalIntegral.integral_zero, sub_self, zero_add,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] using h

/-- A coercive bound on each actual slice gives the full square-integrable
value on every closed tail. The energy density is only required to be
nonnegative and integrable; no value-tail integrability is presumed. -/
theorem stripTail_valueSq_integrable_and_le_of_sliceBound
    {W : Type*} [NormedAddCommGroup W]
    {u : ℝ × ℝ → W} {e : ℝ × ℝ → ℝ} {a K : ℝ}
    (hu : ContinuousOn u (Ici a ×ˢ T)) (hK : 0 ≤ K)
    (hei : IntegrableOn e (Ici a ×ˢ T))
    (hen : ∀ z ∈ Ici a ×ˢ T, 0 ≤ e z)
    (hslice : ∀ s ≥ a, (∫ t in T, ‖u (s, t)‖ ^ 2) ≤ K * ∫ t in T, e (s, t)) :
    IntegrableOn (fun z ↦ ‖u z‖ ^ 2) (Ici a ×ˢ T) ∧
      ∀ s ≥ a, (∫ z in Ici s ×ˢ T, ‖u z‖ ^ 2) ≤ K * ∫ z in Ici s ×ˢ T, e z := by
  let f (z : ℝ × ℝ) : ℝ := ‖u z‖ ^ 2
  let q (s : ℝ) : ℝ := ∫ t in T, f (s, t)
  let qE (s : ℝ) : ℝ := ∫ t in T, e (s, t)
  have hfc : ContinuousOn f (Ici a ×ˢ T) := hu.norm.pow 2
  have hqc : ContinuousOn q (Ici a) := by
    have h := TauCeti.continuousOn_parametric_intervalIntegral_of_continuousOn
      (μ := volume) (f := fun s t ↦ f (s, t)) (a := 0) (b := 1)
      (by rwa [uIcc_of_le zero_le_one])
    exact h.congr fun s _ ↦ by
      simp only [q, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  have heProd := hei
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at heProd
  have hqEi : IntegrableOn qE (Ici a) := heProd.integral_prod_left
  have hqi : IntegrableOn q (Ici a) := by
    apply (hqEi.const_mul K).mono'
      (hqc.aestronglyMeasurable measurableSet_Ici)
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with s hs
    have hqn : 0 ≤ q s := integral_nonneg fun t ↦ sq_nonneg ‖u (s, t)‖
    have hqEn : 0 ≤ qE s :=
      setIntegral_nonneg measurableSet_Icc (fun t ht ↦ hen (s, t) ⟨hs, ht⟩)
    rw [Real.norm_of_nonneg hqn]
    calc
      q s ≤ max (K * qE s) 0 := (hslice s hs).trans (le_max_left _ _)
      _ = K * qE s := max_eq_left (mul_nonneg hK hqEn)
  have hfm : AEStronglyMeasurable f
      ((volume.restrict (Ici a)).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hfc.aestronglyMeasurable (measurableSet_Ici.prod measurableSet_Icc)
  have hfiProd : Integrable f ((volume.restrict (Ici a)).prod (volume.restrict T)) := by
    apply (integrable_prod_iff hfm).mpr
    constructor
    · filter_upwards [self_mem_ae_restrict measurableSet_Ici] with s hs
      exact (hfc.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht ↦ ⟨hs, ht⟩)).integrableOn_Icc
    · simpa only [IntegrableOn, f, q, Real.norm_eq_abs, abs_pow, abs_norm] using hqi
  have hfi : IntegrableOn f (Ici a ×ˢ T) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hfiProd
  refine ⟨hfi, fun s hs ↦ ?_⟩
  have hfF : (∫ z in Ici s ×ˢ T, f z) = ∫ r in Ici s, q r := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integral_prod _ (hfiProd.mono_measure
      (Measure.prod_mono (Measure.restrict_mono (Ici_subset_Ici.mpr hs) le_rfl) le_rfl))
  have heF : (∫ z in Ici s ×ˢ T, e z) = ∫ r in Ici s, qE r := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integral_prod _ (heProd.mono_measure
      (Measure.prod_mono (Measure.restrict_mono (Ici_subset_Ici.mpr hs) le_rfl) le_rfl))
  change (∫ z in Ici s ×ˢ T, f z) ≤ _
  rw [hfF, heF, ← integral_const_mul]
  exact setIntegral_mono_on (hqi.mono_set (Ici_subset_Ici.mpr hs))
    ((hqEi.mono_set (Ici_subset_Ici.mpr hs)).const_mul K) measurableSet_Ici
    (fun r hr ↦ hslice r (hs.trans hr))

/-- Exponential geometric tail energy and a coercive slice bound imply
exponential square-integrable values at the same energy rate. -/
theorem stripTail_valueSq_integrable_and_le_exp_of_sliceBound
    {W : Type*} [NormedAddCommGroup W]
    {u : ℝ × ℝ → W} {e : ℝ × ℝ → ℝ} {a K α : ℝ}
    (hu : ContinuousOn u (Ici a ×ˢ T)) (hK : 0 ≤ K)
    (hei : IntegrableOn e (Ici a ×ˢ T))
    (hen : ∀ z ∈ Ici a ×ˢ T, 0 ≤ e z)
    (hslice : ∀ s ≥ a, (∫ t in T, ‖u (s, t)‖ ^ 2) ≤ K * ∫ t in T, e (s, t))
    (hdecay : ∀ s ≥ a, (∫ z in Ici s ×ˢ T, e z) ≤
      (∫ z in Ici a ×ˢ T, e z) * Real.exp (-α * (s - a))) :
    IntegrableOn (fun z ↦ ‖u z‖ ^ 2) (Ici a ×ˢ T) ∧
      ∀ s ≥ a, (∫ z in Ici s ×ˢ T, ‖u z‖ ^ 2) ≤
        (K * ∫ z in Ici a ×ˢ T, e z) * Real.exp (-α * (s - a)) := by
  obtain ⟨hi, htail⟩ := stripTail_valueSq_integrable_and_le_of_sliceBound hu hK hei hen hslice
  refine ⟨hi, fun s hs ↦ (htail s hs).trans ?_⟩
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hdecay s hs) hK

section HamiltonianAction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The radial slice action, with the actual Hamiltonian term centered at
the limiting critical value. This sign agrees with native strip energy. -/
def stripHamiltonianSliceAction (σ : SymplecticForm V) (H : V → ℝ)
    (H₀ : ℝ) (v : ℝ → V) : ℝ :=
  stripSliceAction σ v + ∫ t in T, (H (v t) - H₀)

/-- The exact constant-coordinate Hamiltonian energy density on a closed tail. -/
def stripHamiltonianTailDensity (σ : SymplecticForm V) (H : V → ℝ)
    (u : ℝ × ℝ → V) (a : ℝ) (z : ℝ × ℝ) : ℝ :=
  let Q := Ici a ×ˢ T
  let D := fderivWithin ℝ u Q
  σ (D z (1, 0)) (D z (0, 1)) + fderivWithin ℝ (H ∘ u) Q z (1, 0)

/-- Smooth coordinate data make the exact Hamiltonian tail density continuous
up to both Lagrangian edges and the finite initial cut. -/
theorem continuousOn_stripHamiltonianTailDensity
    {σ : SymplecticForm V} {H : V → ℝ} {a : ℝ} {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u (Ici a ×ˢ T)) (hH : ContDiff ℝ 1 H) :
    ContinuousOn (stripHamiltonianTailDensity σ H u a) (Ici a ×ˢ T) := by
  let Q := Ici a ×ˢ T
  let D := fderivWithin ℝ u Q
  have hDc : ContinuousOn D Q :=
    (hu.fderivWithin ((uniqueDiffOn_Ici a).prod uniqueDiffOn_Icc_zero_one)
      (m := 1) (by norm_num)).continuousOn
  have hHu : ContDiffOn ℝ 1 (H ∘ u) Q :=
    hH.comp_contDiffOn (hu.of_le (by norm_num))
  have hHDc : ContinuousOn (fderivWithin ℝ (H ∘ u) Q) Q :=
    hHu.continuousOn_fderivWithin
      ((uniqueDiffOn_Ici a).prod uniqueDiffOn_Icc_zero_one) le_rfl
  let B := σ.toBilinForm.toContinuousBilinearMap
  exact (((continuousOn_const (c := B)).clm_apply
    (hDc.clm_apply continuousOn_const)).clm_apply
      (hDc.clm_apply continuousOn_const)).add (hHDc.clm_apply continuousOn_const)

/-- Stokes on finite cuts, retaining the Hamiltonian correction. Neither
exponential convergence nor a Sobolev realization enters this identity. -/
theorem integral_stripHamiltonianTailDensity_eq_action_sub
    {σ : SymplecticForm V} {H : V → ℝ} {H₀ a s b : ℝ}
    {u : ℝ × ℝ → V} {L₀ L₁ : Submodule ℝ V}
    (has : a ≤ s) (hsb : s ≤ b)
    (hu : ContDiffOn ℝ 2 u (Ici a ×ˢ T)) (hH : ContDiff ℝ 1 H)
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hu₀ : ∀ r ≥ a, u (r, 0) ∈ L₀) (hu₁ : ∀ r ≥ a, u (r, 1) ∈ L₁) :
    (∫ z in Icc s b ×ˢ T, stripHamiltonianTailDensity σ H u a z) =
      stripHamiltonianSliceAction σ H H₀ (fun t ↦ u (b, t)) -
        stripHamiltonianSliceAction σ H H₀ (fun t ↦ u (s, t)) := by
  let Q := Ici a ×ˢ T
  let D := fderivWithin ℝ u Q
  have hsub : Icc s b ×ˢ T ⊆ Q := fun z hz ↦ ⟨has.trans hz.1.1, hz.2⟩
  have hDc : ContinuousOn D Q :=
    (hu.fderivWithin ((uniqueDiffOn_Ici a).prod uniqueDiffOn_Icc_zero_one)
      (m := 1) (by norm_num)).continuousOn
  have harea : IntegrableOn (fun z ↦ σ (D z (1, 0)) (D z (0, 1)))
      (Icc s b ×ˢ T) := by
    let B := σ.toBilinForm.toContinuousBilinearMap
    exact (((continuousOn_const (c := B)).clm_apply
      (hDc.clm_apply continuousOn_const)).clm_apply
        (hDc.clm_apply continuousOn_const)).mono hsub
        |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hHu : ContDiffOn ℝ 1 (H ∘ u) Q :=
    hH.comp_contDiffOn (hu.of_le (by norm_num))
  have hHDc : ContinuousOn (fderivWithin ℝ (H ∘ u) Q) Q :=
    hHu.continuousOn_fderivWithin
      ((uniqueDiffOn_Ici a).prod uniqueDiffOn_Icc_zero_one) le_rfl
  have hHD : IntegrableOn (fun z ↦ fderivWithin ℝ (H ∘ u) Q z (1, 0))
      (Icc s b ×ˢ T) :=
    ((hHDc.clm_apply continuousOn_const).mono hsub).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hA := integral_stripEnd_window has hsb hu hL₀ hL₁ hu₀ hu₁
  have hHamiltonian := integral_stripTail_fderivWithin_fst has hsb hHu
  have hcuts (r : ℝ) (hr : a ≤ r) :
      (∫ t in T, H (u (r, t)) - H₀) = (∫ t in T, H (u (r, t))) - H₀ := by
    have hi : IntegrableOn (fun t ↦ H (u (r, t))) T :=
      (hHu.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht ↦ ⟨hr, ht⟩)).integrableOn_Icc
    rw [integral_sub hi (integrableOn_const (by simp))]
    simp
  change (∫ z in Icc s b ×ˢ T, σ (D z (1, 0)) (D z (0, 1)) +
    fderivWithin ℝ (H ∘ u) Q z (1, 0)) = _
  rw [integral_add harea hHD, hA, hHamiltonian,
    stripHamiltonianSliceAction, stripHamiltonianSliceAction,
    hcuts b (has.trans hsb), hcuts s has]
  simp only [Function.comp_apply]
  ring

/-- Any geometric density equal to the exact Hamiltonian tail density has
the same finite-cut action identity. -/
theorem integral_stripHamiltonianDensity_eq_action_sub
    {σ : SymplecticForm V} {H : V → ℝ} {H₀ a s b : ℝ}
    {u : ℝ × ℝ → V} {e : ℝ × ℝ → ℝ} {L₀ L₁ : Submodule ℝ V}
    (has : a ≤ s) (hsb : s ≤ b)
    (hu : ContDiffOn ℝ 2 u (Ici a ×ˢ T)) (hH : ContDiff ℝ 1 H)
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hu₀ : ∀ r ≥ a, u (r, 0) ∈ L₀) (hu₁ : ∀ r ≥ a, u (r, 1) ∈ L₁)
    (he : ∀ z ∈ Ici a ×ˢ T, e z = stripHamiltonianTailDensity σ H u a z) :
    (∫ z in Icc s b ×ˢ T, e z) =
      stripHamiltonianSliceAction σ H H₀ (fun t ↦ u (b, t)) -
        stripHamiltonianSliceAction σ H H₀ (fun t ↦ u (s, t)) := by
  rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
    (fun z hz ↦ he z ⟨has.trans hz.1.1, hz.2⟩)]
  exact integral_stripHamiltonianTailDensity_eq_action_sub has hsb hu hH hL₀ hL₁ hu₀ hu₁

/-- The full two-dimensional tail conclusion from the actual finite-cut
Hamiltonian action and its coercive slice bound. -/
theorem stripHamiltonian_energyTail_eq_action_and_le_exp
    {σ : SymplecticForm V} {H : V → ℝ} {H₀ a δ : ℝ}
    {u : ℝ × ℝ → V} {e : ℝ × ℝ → ℝ} {L₀ L₁ : Submodule ℝ V}
    (hδ : 0 < δ) (hu : ContDiffOn ℝ 2 u (Ici a ×ˢ T)) (hH : ContDiff ℝ 1 H)
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hu₀ : ∀ r ≥ a, u (r, 0) ∈ L₀) (hu₁ : ∀ r ≥ a, u (r, 1) ∈ L₁)
    (hei : IntegrableOn e (Ici a ×ˢ T))
    (he : ∀ z ∈ Ici a ×ˢ T, e z = stripHamiltonianTailDensity σ H u a z)
    (hbound : ∀ s ≥ a,
      |stripHamiltonianSliceAction σ H H₀ (fun t ↦ u (s, t))| ≤
        (2 * δ)⁻¹ * ∫ t in T, e (s, t)) :
    ∀ s ≥ a, (∫ z in Ici s ×ˢ T, e z) =
      -stripHamiltonianSliceAction σ H H₀ (fun t ↦ u (s, t)) ∧
      (∫ z in Ici s ×ˢ T, e z) ≤ (∫ z in Ici a ×ˢ T, e z) *
        Real.exp (-(2 * δ) * (s - a)) := by
  let q (s : ℝ) := ∫ t in T, e (s, t)
  let A (s : ℝ) := stripHamiltonianSliceAction σ H H₀ (fun t ↦ u (s, t))
  have hec : ContinuousOn e (Ici a ×ˢ T) :=
    (continuousOn_stripHamiltonianTailDensity hu hH).congr he
  have hqc : ContinuousOn q (Ici a) := by
    have h := TauCeti.continuousOn_parametric_intervalIntegral_of_continuousOn
      (μ := volume) (f := fun s t ↦ e (s, t)) (a := 0) (b := 1)
      (by rwa [uIcc_of_le zero_le_one])
    exact h.congr fun s _ ↦ by
      simp only [q, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hei
  have hqi : IntegrableOn q (Ici a) := hei.integral_prod_left
  have hF {U : Set ℝ} (hU : U ⊆ Ici a) :
      (∫ z in U ×ˢ T, e z) = ∫ s in U, q s := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integral_prod _ (hei.mono_measure
      (Measure.prod_mono (Measure.restrict_mono hU le_rfl) le_rfl))
  have hwindow (s : ℝ) (hs : a ≤ s) (b : ℝ) (hsb : s ≤ b) :
      (∫ r in Icc s b, q r) = A b - A s := by
    rw [← hF (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs))]
    exact integral_stripHamiltonianDensity_eq_action_sub hs hsb hu hH hL₀ hL₁ hu₀ hu₁ he
  have hdecay := stripTailEnergy_eq_neg_action_and_le_exp hδ hqc hqi hwindow hbound
  intro s hs
  rw [hF (Ici_subset_Ici.mpr hs), hF (Subset.rfl : Ici a ⊆ Ici a)]
  exact hdecay s hs

end HamiltonianAction

end JainFirst
