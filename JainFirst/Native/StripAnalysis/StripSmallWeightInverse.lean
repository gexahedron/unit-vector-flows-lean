module

public import JainFirst.Native.StripAnalysis.StripWeightOperatorTransport
public import JainFirst.Native.StripAnalysis.StationaryDirectionalStrip
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# A two-sided weight interval from an unweighted strip inverse

Smooth reweighting conjugates the actual weighted jet operator to its
unweighted operator minus a multiplication operator of norm at most the
absolute weight. Openness of invertibility therefore supplies a symmetric
interval of weights. The boundary planes and all three original jet slots
are retained; no positivity assumption on the new weight is used.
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

/-- Invertibility at zero weight yields actual inverses throughout some
symmetric interval, including negative weights, on the same moving planes. -/
theorem exists_stripJetOperator_invertible_small_weights
    (P : Bool → ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : Lp (V × V × V →L[ℝ] V) ∞ μ)
    (hA : ∀ᵐ z ∂μ, ∀ v : V, A z (0, v, 0) = v)
    (hInv : (stripJetOperator 0 P p A).IsInvertible) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, |δ| < ε →
      (stripJetOperator δ P p A).IsInvertible := by
  let : CompleteSpace (StripW1p 0 P p) := Submodule.topologicalClosure.completeSpace _
  let D₀ := stripJetOperator 0 P p A
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible
      (𝕜 := ℝ) (E := StripW1p 0 P p) (F := StripLp (E := V) p)) D₀ hInv
  refine ⟨ε, hε, fun δ hδ ↦ ?_⟩
  let C := stripWeightCorrection 0 δ P p
  have hpert : (D₀ - C).IsInvertible := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : D₀ - C - D₀ = -C := by abel
    rw [hsub, norm_neg]
    exact (norm_stripWeightCorrection_le 0 δ P p).trans_lt hδ
  obtain ⟨e, he⟩ := hpert
  let G := stripWeightGauge δ 0 P p
  let T := stripWeightTargetGauge (V := V) δ p
  let E := (G.trans e).trans T.symm
  refine ⟨E, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  apply T.injective
  have hg := DFunLike.congr_fun (stripJetOperator_weightGauge δ 0 P p A hA) x
  have he' := DFunLike.congr_fun he (G x)
  change T (T.symm (e (G x))) = T (stripJetOperator δ P p A x)
  rw [T.apply_symm_apply]
  change e (G x) = (D₀ - C) (G x) at he'
  exact he'.trans (by
    simpa only [sub_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe] using hg)

/-- A transverse constant-plane model needs only its actual unweighted
inverse to supply the symmetric weight interval used by relative index
comparison. No inverse at negative weight is an extra premise. -/
theorem exists_stripConstantPrincipal_invertible_small_weights
    (B : Bool → Submodule ℝ V) (J : V →L[ℝ] V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hInv : (stripConstantPrincipal J 0 (fun side _ ↦ B side) p).IsInvertible) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, |δ| < ε →
      (stripConstantPrincipal J δ (fun side _ ↦ B side) p).IsInvertible := by
  have hA : ∀ᵐ z ∂μ, ∀ v : V, constantStripJetSymbol J z (0, v, 0) = v := by
    filter_upwards [constantStripJetSymbol_ae J] with z hz
    intro v
    simpa only [map_zero, add_zero] using hz (0, v, 0)
  have hzero : (stripJetOperator 0 (fun side _ ↦ B side) p
      (constantStripJetSymbol J)).IsInvertible := by
    rw [stripJetOperator_constantStripJetSymbol]
    exact hInv
  obtain ⟨ε, hε, h⟩ := exists_stripJetOperator_invertible_small_weights
    (fun side _ ↦ B side) p (constantStripJetSymbol J) hA hzero
  refine ⟨ε, hε, fun δ hδ ↦ ?_⟩
  have hi := h δ hδ
  rwa [stripJetOperator_constantStripJetSymbol] at hi

end JainFirst.Native.StripAnalysis
