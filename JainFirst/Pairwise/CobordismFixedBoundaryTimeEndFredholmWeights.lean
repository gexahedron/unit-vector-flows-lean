module

public import JainFirst.Native.StripAnalysis.StripWeightOperatorTransport
import Mathlib.Analysis.Normed.Operator.Fredholm.Open

public import TauCeti.Analysis.Fredholm.SmallPerturbation
public import JainFirst.Native.StripAnalysis.StationaryDirectionalStrip

/-!
# From the unweighted native Fredholm operator to the small real weights

The exact spatial coefficient retains its longitudinal slot under a change
of weight. The actual reweighting is an isomorphism up to the displayed
small bounded zeroth-order operator, so one unweighted Fredholm construction
supplies the same integer at both signs of all sufficiently small weights.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ENNReal Topology

namespace JainFirst.Pairwise

open NativeInterface.V2
open Native.StripAnalysis
open Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (V × V × V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The actual weighted jet operator has the same verified Fredholm integer
throughout a two-sided neighbourhood of zero weight. -/
theorem exists_cobordismFixedBoundary_smallWeight_fredholm_of_unweighted
    (P : Planes) (A : Lp (Jet →L[ℝ] V) ∞ ν)
    (hA : ∀ᵐ z ∂ν, ∀ v : V, A z (0, v, 0) = v)
    (hD₀ : (stripJetOperator 0 P 4 A).IsFredholm) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, |δ| < ε →
      (stripJetOperator δ P 4 A).IsFredholm ∧ (stripJetOperator δ P 4 A).index = (stripJetOperator 0 P 4 A).index := by
  let D₀ := stripJetOperator 0 P 4 A
  let : CompleteSpace (StripW1p 0 P 4) := Submodule.topologicalClosure.completeSpace _
  have hBase : D₀.IsFredholm := hD₀
  obtain ⟨ε, hε, hball⟩ := hBase.exists_pos_isFredholm_and_index_eq_of_norm_sub_lt
  refine ⟨ε, hε, fun δ hδ ↦ ?_⟩
  let C := stripWeightCorrection 0 δ P 4
  let Eδ := D₀ - C
  let G := stripWeightGauge δ 0 P 4
  let T := stripWeightTargetGauge (V := V) δ 4
  let Dδ := stripJetOperator δ P 4 A
  have hPert : ‖Eδ - D₀‖ < ε := by
    have H : Eδ - D₀ = -C := by dsimp [Eδ]; abel
    rw [H, ContinuousLinearMap.opNorm_neg]
    exact (norm_stripWeightCorrection_le 0 δ P 4).trans_lt hδ
  obtain ⟨hF, hIdx⟩ : Eδ.IsFredholm ∧ Eδ.index = D₀.index := hball Eδ hPert
  have hGauge : Eδ.comp G.toContinuousLinearMap = T.toContinuousLinearMap.comp Dδ := by
    simpa only [Eδ, D₀, Dδ, C, G, T, sub_zero] using stripJetOperator_weightGauge δ 0 P 4 A hA
  have hFD : Dδ.IsFredholm := by
    apply (ContinuousLinearMap.isFredholm_equiv_comp (f' := T)).1
    rw [← hGauge]
    exact ContinuousLinearMap.isFredholm_comp_equiv.2 hF
  have hG₀ : G.toContinuousLinearMap.toLinearMap.index = 0 := LinearMap.index_of_bijective G.bijective
  have hT₀ : T.toContinuousLinearMap.toLinearMap.index = 0 := LinearMap.index_of_bijective T.bijective
  have hLeft := hF.index_comp G.isFredholm
  have hRight := T.isFredholm.index_comp hFD
  rw [hGauge, hRight, hT₀, hG₀, zero_add, add_zero] at hLeft
  have hIdx' : Eδ.toLinearMap.index = D₀.toLinearMap.index := by
    simpa only [ContinuousLinearMap.index_def] using hIdx
  have hEq : Dδ.toLinearMap.index = D₀.toLinearMap.index := hLeft.trans hIdx'
  exact ⟨hFD, by simpa only [ContinuousLinearMap.index_def] using hEq⟩

omit [CompleteSpace V] in
/-- The constant principal symbol still reads the actual moving domain, not
only the stationary reference-plane special case. -/
theorem cobordismFixedBoundary_stripJetOperator_constantPrincipal
    (δ : ℝ) (P : Planes) (J : V →L[ℝ] V) :
    stripJetOperator δ P 4 (constantStripJetSymbol J) = stripConstantPrincipal J δ P 4 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  filter_upwards [stripJetOperator_ae δ P 4 (constantStripJetSymbol J) x,
    stripConstantPrincipal_ae J δ P 4 x, constantStripJetSymbol_ae J] with z h₀ h₁ h₂
  rw [h₀, h₁, h₂]

/-- A verified unweighted comparison with a constant principal gives the
same integer comparison simultaneously on the actual native weighted
moving-plane domain and on its constant-principal readout. -/
theorem exists_cobordismFixedBoundary_smallWeight_index_eq_constant
    (P : Planes) (M : Lp (Jet →L[ℝ] V) ∞ ν) (J : V →L[ℝ] V)
    (hM : ∀ᵐ z ∂ν, ∀ v : V, M z (0,v,0) = v)
    (hF : (stripJetOperator 0 P 4 M).IsFredholm)
    (hJ : (stripConstantPrincipal J 0 P 4).IsFredholm)
    (hI : (stripJetOperator 0 P 4 M).index = (stripConstantPrincipal J 0 P 4).index) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, |δ| < ε →
      (stripJetOperator δ P 4 M).IsFredholm ∧ (stripConstantPrincipal J δ P 4).IsFredholm ∧
      (stripJetOperator δ P 4 M).index = (stripConstantPrincipal J δ P 4).index := by
  let R := constantStripJetSymbol J
  have hR : ∀ᵐ z ∂ν, ∀ v : V, R z (0,v,0) = v :=
    (constantStripJetSymbol_ae J).mono (fun z hz v ↦ by simp [R, hz])
  have hE (δ : ℝ) : stripJetOperator δ P 4 R = stripConstantPrincipal J δ P 4 :=
    cobordismFixedBoundary_stripJetOperator_constantPrincipal δ P J
  have hR₀ : (stripJetOperator 0 P 4 R).IsFredholm := by rw [hE]; exact hJ
  obtain ⟨ε₀, hε₀, w₀⟩ := exists_cobordismFixedBoundary_smallWeight_fredholm_of_unweighted P M hM hF
  obtain ⟨ε₁, hε₁, w₁⟩ := exists_cobordismFixedBoundary_smallWeight_fredholm_of_unweighted P R hR hR₀
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun δ hδ ↦ ?_⟩
  obtain ⟨hFδ, hIδ⟩ := w₀ δ (hδ.trans_le (min_le_left _ _))
  obtain ⟨hFJ, hIJ⟩ := w₁ δ (hδ.trans_le (min_le_right _ _))
  rw [hE] at hFJ
  rw [hE, hE] at hIJ
  exact ⟨hFδ, hFJ, hIδ.trans (hI.trans hIJ.symm)⟩

end JainFirst.Pairwise
