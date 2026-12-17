module

public import JainFirst.Native.StripAnalysis.StripSmallWeightInverse

/-!
# Invertibility near a fixed strip weight

The actual strip operators at two weights are conjugate up to a bounded
correction whose norm is at most the weight difference. Invertibility is
therefore open at every base weight on the same boundary planes. Applying
this at both endpoints enlarges an entire closed invertible interval,
without decreasing its original weight bound.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

/-- Invertibility at an arbitrary base weight persists on a neighborhood
of that weight, for the same moving planes and the same full jet symbol. -/
theorem exists_stripJetOperator_invertible_weight_neighborhood
    (β : ℝ) (P : Bool → ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : Lp (V × V × V →L[ℝ] V) ∞ μ)
    (hA : ∀ᵐ z ∂μ, ∀ v : V, A z (0, v, 0) = v)
    (hInv : (stripJetOperator β P p A).IsInvertible) :
    ∃ r > (0 : ℝ), ∀ η : ℝ, |η - β| < r →
      (stripJetOperator η P p A).IsInvertible := by
  let : CompleteSpace (StripW1p β P p) := Submodule.topologicalClosure.completeSpace _
  let Dβ := stripJetOperator β P p A
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible
      (𝕜 := ℝ) (E := StripW1p β P p) (F := StripLp (E := V) p)) Dβ hInv
  refine ⟨r, hr, fun η hη ↦ ?_⟩
  let C := stripWeightCorrection β (η - β) P p
  have hpert : (Dβ - C).IsInvertible := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : Dβ - C - Dβ = -C := by abel
    rw [hsub, norm_neg]
    exact (norm_stripWeightCorrection_le β (η - β) P p).trans_lt hη
  obtain ⟨e, he⟩ := hpert
  let G := stripWeightGauge η β P p
  let T := stripWeightTargetGauge (V := V) (η - β) p
  let E := (G.trans e).trans T.symm
  refine ⟨E, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  apply T.injective
  have hg := DFunLike.congr_fun (stripJetOperator_weightGauge η β P p A hA) x
  have he' := DFunLike.congr_fun he (G x)
  change T (T.symm (e (G x))) = T (stripJetOperator η P p A x)
  rw [T.apply_symm_apply]
  change e (G x) = (Dβ - C) (G x) at he'
  exact he'.trans (by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using hg)

/-- If the same constant-principal strip operator is invertible at every
weight in the closed interval `[-δ, δ]`, it is invertible throughout a
strictly larger open interval, with the original planes and principal map. -/
theorem exists_stripConstantPrincipal_invertible_larger_interval
    (B : Bool → Submodule ℝ V) (J : V →L[ℝ] V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {δ : ℝ} (hδ : 0 ≤ δ)
    (hInv : ∀ η : ℝ, |η| ≤ δ →
      (stripConstantPrincipal J η (fun side _ ↦ B side) p).IsInvertible) :
    ∃ ε > δ, ∀ η : ℝ, |η| < ε →
      (stripConstantPrincipal J η (fun side _ ↦ B side) p).IsInvertible := by
  have hA : ∀ᵐ z ∂μ, ∀ v : V, constantStripJetSymbol J z (0, v, 0) = v := by
    filter_upwards [constantStripJetSymbol_ae J] with z hz
    intro v
    simpa only [map_zero, add_zero] using hz (0, v, 0)
  have hjet (η : ℝ) (hη : |η| ≤ δ) :
      (stripJetOperator η (fun side _ ↦ B side) p (constantStripJetSymbol J)).IsInvertible := by
    rw [stripJetOperator_constantStripJetSymbol]
    exact hInv η hη
  have hδabs : |δ| ≤ δ := (abs_of_nonneg hδ).le
  have hnegδabs : |-δ| ≤ δ := by simpa only [abs_neg] using hδabs
  obtain ⟨rPlus, hrPlus, hPlus⟩ := exists_stripJetOperator_invertible_weight_neighborhood
    δ (fun side _ ↦ B side) p (constantStripJetSymbol J) hA (hjet δ hδabs)
  obtain ⟨rMinus, hrMinus, hMinus⟩ := exists_stripJetOperator_invertible_weight_neighborhood
    (-δ) (fun side _ ↦ B side) p (constantStripJetSymbol J) hA (hjet (-δ) hnegδabs)
  let r := min rPlus rMinus
  have hr : 0 < r := lt_min hrPlus hrMinus
  refine ⟨δ + r, by linarith, fun η hη ↦ ?_⟩
  by_cases hclosed : |η| ≤ δ
  · exact hInv η hclosed
  have houtside : δ < |η| := lt_of_not_ge hclosed
  by_cases hnonneg : 0 ≤ η
  · have hdiff : 0 ≤ η - δ := by
      rw [abs_of_nonneg hnonneg] at houtside
      linarith
    have hnear : |η - δ| < rPlus := by
      rw [abs_of_nonneg hdiff]
      have hupper : η < δ + r := by
        simpa only [abs_of_nonneg hnonneg] using hη
      have hrle : r ≤ rPlus := min_le_left _ _
      linarith
    have hi := hPlus η hnear
    rwa [stripJetOperator_constantStripJetSymbol] at hi
  · have hneg : η < 0 := lt_of_not_ge hnonneg
    have hdiff : η - (-δ) ≤ 0 := by
      rw [abs_of_neg hneg] at houtside
      linarith
    have hnear : |η - (-δ)| < rMinus := by
      rw [abs_of_nonpos hdiff]
      have hupper : -η < δ + r := by
        simpa only [abs_of_neg hneg] using hη
      have hrle : r ≤ rMinus := min_le_right _ _
      linarith
    have hi := hMinus η hnear
    rwa [stripJetOperator_constantStripJetSymbol] at hi

end JainFirst.Native.StripAnalysis
