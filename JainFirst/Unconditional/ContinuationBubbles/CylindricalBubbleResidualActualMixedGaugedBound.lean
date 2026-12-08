module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleExtractionCore
public import JainFirst.Unconditional.ContinuationBubbles.CompactSelectedWindowsGradient
public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsCylindricalGradient
import all JainFirst.Unconditional.ContinuationBubbles.RescalingNormalization

/-! Local uniform density domination by the actual gauged graph. This
permits Hofer normalization on a prescribed shrinking original
cylindrical lens, with the original moving boundary straightening
rather than the identity gauge assumed by the compact specialization. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "SO" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,R2)

variable {E H M V W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "IG" => ModelWithCorners.prod IR I

/-- Shifting a real strip clock preserves the genuine closed-domain
derivative of an arbitrary smooth graph observation. This works at the
edge too, where replacing the derivative by a full one is invalid. -/
theorem real_strip_clock_shift_fderivWithin {g : ℂ → W}
    (hg : DifferentiableOn ℝ g complexStrip) (a : ℝ) {z : ℂ} (hz : z ∈ complexStrip) :
    fderivWithin ℝ (fun x : ℂ ↦ g (x+(a:ℂ))) complexStrip z =
      fderivWithin ℝ g complexStrip (z+(a:ℂ)) := by
  let t (x : ℂ) := x+(a:ℂ)
  have htS : MapsTo t complexStrip complexStrip := by
    intro x hx
    simpa only [t,StripCompactness.complexStrip,mem_ofPred_eq,Complex.add_im,Complex.ofReal_im,add_zero]
      using hx
  have ht : HasFDerivAt t (ContinuousLinearMap.id ℝ ℂ) z := (hasFDerivAt_id z).add_const _
  have h := (hg _ (htS hz)).hasFDerivWithinAt.comp z ht.hasFDerivWithinAt htS
  rw [ContinuousLinearMap.comp_id] at h
  exact h.fderivWithin (Extraction.uniqueDiffOn_complexStrip z hz)

/-- The original Hamiltonian density on one selected source window is
bounded by the derivative norm of the actual gauged graph there.
The physical ambient target readback is used only on the compact
selected locus, with its single uniform derivative bound. -/
theorem selected_gauged_original_density_le_gradient
    (hf : form.IsNondegenerate) (D' : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ) (s : ℕ → ℝ)
    {q : R2} {K : Set M} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ s n) closedStrip K)
    (hInput : SelectedBubbleGraphInput hf D' G u σ s (closedBall q 1) K)
    {e₀ : M → V} (he₀ : IsEmbedding e₀) (he₀' : IsImmersion I 𝓘(ℝ,V) ∞ e₀)
    {e : R2 × M → W} (he : ContMDiff IG 𝓘(ℝ,W) ∞ e) {F : W → V} (hF : ContDiff ℝ 1 F)
    (hRead : ∀ᶠ n in atTop, EqOn
      (F ∘ (e ∘ selectedWindowGaugedComplexGraph G u σ s n))
      ((e₀ ∘ selectedBubbleWindowMap u σ s n) ∘ L) (complexStrip ∩ L ⁻¹' ball q 1))
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x)) :
    ∃ C ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ z ∈ L ⁻¹' ball q 1,
      let grad := ‖fderivWithin ℝ (e ∘ selectedWindowGaugedComplexGraph G u σ s n) complexStrip z‖
      selectedShiftedBubbleDensity u σ s n z ≤ C * (grad * (grad+B)) := by
  obtain ⟨C,hC,B,hB,hOriginal⟩ :=
    exists_confined_original_density_le_gradient_of_clamp hf he₀ he₀' hK hClamp
      (lower := lower) (upper := upper) (input := input) (output := output)
  obtain ⟨H,hH⟩ := (hInput.graph_compact.image he.continuous).exists_bound_of_continuousOn
    (hF.continuous_fderiv (by simp)).continuousOn
  let L' := (LInv : R2 →L[ℝ] ℂ)
  let M' := max H 0 * ‖L'‖ + 1
  have hMP : 1 ≤ M' := le_add_of_nonneg_left (mul_nonneg (le_max_right _ _) (norm_nonneg _))
  refine ⟨C*M'^2,mul_nonneg hC.le (sq_nonneg _),B,hB,?_⟩
  filter_upwards [hRead] with n hn z hz
  let w := selectedWindowGaugedComplexGraph G u σ s n
  let v := selectedBubbleWindowMap u σ s n
  let grad := ‖fderivWithin ℝ (e ∘ w) complexStrip z‖
  change selectedShiftedBubbleDensity u σ s n z ≤ C*M'^2*(grad*(grad+B))
  by_cases hO : z ∈ SO
  · have hSO : IsOpen SO := isOpen_Ioo.preimage Complex.continuous_im
    have hzS : z ∈ complexStrip := Ioo_subset_Icc_self hO
    have hSN : complexStrip ∈ 𝓝 z := mem_of_superset (hSO.mem_nhds hO)
      (fun _ hz' ↦ Ioo_subset_Icc_self hz')
    have hWindow : complexStrip ∩ L ⁻¹' ball q 1 ∈ 𝓝 z :=
      inter_mem hSN ((isOpen_ball.preimage Complex.equivRealProdCLM.continuous).mem_nhds hz)
    have hNear : F ∘ (e ∘ w) =ᶠ[𝓝 z] (e₀ ∘ v) ∘ L := eventually_of_mem hWindow hn
    have hD : DifferentiableAt ℝ (e ∘ w) z :=
      (he.comp_contMDiffOn (hInput.graph_smooth n)).contDiffOn.contDiffAt hSN
        |>.differentiableAt (by simp)
    have hu := fderiv_comp z (hF.differentiable (by simp) _) hD
    have hHQ : ‖fderiv ℝ F (e (w z))‖ ≤ max H 0 :=
      (hH _ (mem_image_of_mem _ (hInput.graph_confined n ⟨hzS,ball_subset_closedBall hz⟩))).trans
        (le_max_left _ _)
    let X := ‖fderivWithin ℝ (e₀ ∘ v) closedStrip (L z)‖
    have hX₀ : X ≤ ‖fderivWithin ℝ ((e₀ ∘ v) ∘ L) complexStrip z‖ * ‖L'‖ :=
      native_derivative_le_of_complex_readback (fun _ _ ↦ rfl) hzS
    have hX : X ≤ M' * grad := by
      rw [fderivWithin_of_mem_nhds hSN,← hNear.fderiv_eq,hu,← fderivWithin_of_mem_nhds hSN] at hX₀
      refine hX₀.trans ((mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)).trans ?_)
      change ‖fderiv ℝ F (e (w z))‖ * grad * ‖L'‖ ≤ M' * grad
      calc
        _ ≤ max H 0 * grad * ‖L'‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHQ (norm_nonneg _)) (norm_nonneg _)
        _ ≤ _ := by dsimp [M']; nlinarith only [norm_nonneg (fderivWithin ℝ (e ∘ w) complexStrip z)]
    have hXb : X+B ≤ M'*(grad+B) := by
      calc
        X+B ≤ M'*grad+B := add_le_add hX le_rfl
        _ ≤ M'*grad+M'*B := add_le_add le_rfl
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hMP hB)
        _ = _ := by ring
    have ho' : L z + (s n,0) ∈ openStrip := by
      change (L z).2 + (0:ℝ) ∈ Ioo 0 1
      rwa [add_zero]
    have hK' : stripMap (u (σ n)).map (L z + (s n,0)) ∈ K := by
      rw [← selectedBubbleWindowMap_eq]
      exact hConf n (Ioo_subset_Icc_self hO)
    have hA := hOriginal (u (σ n)) (L z + (s n,0)) ho' hK'
    rw [← embedded_continuation_shifted_gradient_eq (he₀'.contMDiff.of_le (by simp)) (u (σ n)) (s n) hO] at hA
    rw [selectedShiftedBubbleDensity_at u σ s n hO]
    calc
      _ ≤ C*(X*(X+B)) := hA
      _ ≤ C*((M'*grad)*(M'*(grad+B))) := mul_le_mul_of_nonneg_left
        (mul_le_mul hX hXb (add_nonneg (norm_nonneg _) hB)
          (mul_nonneg (zero_le_one.trans hMP) (norm_nonneg _))) hC.le
      _ = _ := by ring
  · have hOff : z + (s n:ℂ) ∉ L ⁻¹' openStrip := by
      change z+(s n:ℂ) ∉ SO
      simpa only [mem_preimage,Complex.add_im,Complex.ofReal_im,add_zero] using hO
    simp only [selectedShiftedBubbleDensity,continuationBubbleComplexDensity,indicator_of_notMem hOff]
    positivity

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.real_strip_clock_shift_fderivWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.real_strip_clock_shift_fderivWithin

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selected_gauged_original_density_le_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selected_gauged_original_density_le_gradient
