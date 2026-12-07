module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryPhaseCorrection
public import JainFirst.Pairwise.TrineSpatialGluingGaugeJetOperators
public import JainFirst.Native.StripAnalysis.JetOperatorCore
import all Mathlib.Analysis.Normed.Operator.Prod
public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyContinuous

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Continuity of the actual combined residual derivative AND the
original two physical phase rows after source transport. A locally
invertible augmented operator avoids selecting a right inverse afresh
when the neck parameter varies. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices PhaseObservations
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4100000

local instance forwardAugmentedFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => ((volume.restrict openStrip : Measure Point))

section Augmented

variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- At the reference length, the exact original inverse on the phase
kernel plus the original independent phase rows give one inverse for
the augmented operator. This is the operator whose inverse persists
by norm continuity (no parameter-dependent arbitrary choice of a
right inverse is needed). -/
theorem cylindrical_augmented_isInvertible_of_phaseRightInverse
    (D : X →L[ℝ] Y) (Λ : X →L[ℝ] Z) (Sq : Y →L[ℝ] X)
    (hSq : D.comp Sq = ContinuousLinearMap.id ℝ Y)
    (hRange : Sq.range = Λ.ker) (hPhase : Surjective Λ) :
    (D.prod Λ).IsInvertible := by
  have hD (y : Y) : D (Sq y) = y := by
    exact DFunLike.congr_fun hSq y
  have hΛ (y : Y) : Λ (Sq y) = 0 := by
    have hm : Sq y ∈ Sq.range := ⟨y,rfl⟩
    rw [hRange] at hm
    exact hm
  have hInj : Injective (D.prod Λ) := by
    intro x y he
    have h₀ : D x = D y := congrArg Prod.fst he
    have h₁ : Λ x = Λ y := congrArg Prod.snd he
    have hX : x-y ∈ Sq.range := by
      rw [hRange]
      change Λ (x-y) = 0
      rw [map_sub,h₁,sub_self]
    obtain ⟨r,hr⟩ := hX
    change Sq r = x - y at hr
    have hDr : D (Sq r) = D (x - y) := congrArg D hr
    have hr0 : r = 0 := by
      rw [hD r, map_sub, h₀, sub_self] at hDr
      exact hDr
    rw [hr0, map_zero] at hr
    exact sub_eq_zero.mp hr.symm
  have hSur : Surjective (D.prod Λ) := by
    intro z
    obtain ⟨x,hx⟩ := hPhase z.2
    refine ⟨Sq z.1 + (x-Sq (D x)),Prod.ext ?_ ?_⟩
    · change D (Sq z.1 + (x-Sq (D x))) = z.1
      rw [map_add,map_sub,hD,hD,sub_self,add_zero]
    · change Λ (Sq z.1 + (x-Sq (D x))) = z.2
      rw [map_add,map_sub,hΛ,hΛ,hx,sub_zero,zero_add]
  exact ⟨ContinuousLinearEquiv.ofBijective (D.prod Λ) (LinearMap.ker_eq_bot.mpr hInj)
    (LinearMap.range_eq_top.mpr hSur),rfl⟩

end Augmented

section Continuity

variable {E α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace α]
  {P : α → Bool → ℝ → Submodule ℝ E} {a₀ : α} {δ : ℝ}

local notation "Jet" => (E × E × E)
local notation "Raw" => (Lp Jet 4 ν)
local notation "Target" => (StripLp (E := E) 4)
local notation "Symbol" => (Lp (Jet →L[ℝ] E) ∞ ν)
local notation "Source" => (StripW1p δ (P a₀) 4)

/-- Gauge-translated actual jet operator and exact original physical
phase rows vary in norm on the same fixed base source. The raw jet
factorization retains both differentiation slots, not merely the
unweighted value map. Only continuity of the actual coefficient
symbol remains as a hypothesis about the PDE coefficients. -/
theorem cylindrical_forward_continuous_transportedAugmented
    (G : ContinuousWeightedSourceGaugeFamily P a₀) (hδ : 0 ≤ δ)
    (length : G.neighborhood → ℝ) (hLength : Continuous length)
    (M₀ : G.neighborhood → Symbol) (hSymbol : Continuous M₀)
    (KL KR : InteriorPhaseTest E) (eL eR : E ≃L[ℝ] E) :
    Continuous (fun p : G.neighborhood ↦
      ((stripJetOperator δ (P p.val) 4 (M₀ p)).prod
        (cylindricalPhysicalPhase (planes := P p.val) KL KR hδ (length p) eL eR)).comp
        ((G.gauge p).sourceEquiv δ hδ 4).toContinuousLinearMap :
          G.neighborhood → Source →L[ℝ] Target × Point) := by
  let C₀ (p : G.neighborhood) : Raw →L[ℝ] Raw :=
    gaugeJetAmbientOperator (G.forwardField p) (G.longitudinalField p) (G.transverseField p) 4
  let inc := (StripW1p δ (P a₀) 4).subtypeL
  let reader (p : G.neighborhood) : Source →L[ℝ] Raw := (C₀ p).comp inc
  have hC₀ : Continuous C₀ := continuous_gaugeJetAmbientOperator
    G.forwardField G.longitudinalField G.transverseField G.continuous_forward
    G.continuous_longitudinal G.continuous_transverse 4
  have hReader : Continuous reader := hC₀.clm_comp continuous_const
  have hRead (p : G.neighborhood) :
      (StripW1p δ (P p.val) 4).subtypeL.comp ((G.gauge p).sourceEquiv δ hδ 4).toContinuousLinearMap =
        reader p :=
    WeightedSourceGauge.sourceEquiv_ambient (G.gauge p)
      (G.forwardField p) (G.longitudinalField p) (G.transverseField p)
      (G.forward_apply p) (G.longitudinal_apply p) (G.transverse_apply p) δ hδ 4
  let M (p : G.neighborhood) : Raw →L[ℝ] Target := Lp.operatorMultiplication 4 (M₀ p)
  have hM : Continuous M := (Lp.operatorMultiplication 4).continuous.comp hSymbol
  let s (p : G.neighborhood) := Real.exp (δ*|length p|)
  have hs : Continuous s := Real.continuous_exp.comp (continuous_const.mul hLength.abs)
  let phaseL (p : G.neighborhood) : Raw →L[ℝ] ℝ := s p • KL.ambientFunctional δ hδ (length p) eL
  let phaseR (p : G.neighborhood) : Raw →L[ℝ] ℝ := s p • KR.ambientFunctional δ hδ (-length p) eR
  have hPL : Continuous phaseL := hs.smul ((KL.continuous_ambientFunctional δ hδ eL).comp hLength)
  have hPR : Continuous phaseR := hs.smul ((KR.continuous_ambientFunctional δ hδ eR).comp hLength.neg)
  have hP : Continuous (fun p ↦ (phaseL p).prod (phaseR p)) := (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (hPL.prodMk hPR)
  have hCont : Continuous (fun p ↦ ((M p).prod ((phaseL p).prod (phaseR p))).comp (reader p)) :=
    ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (hM.prodMk hP)).clm_comp hReader
  apply hCont.congr
  intro p
  apply ContinuousLinearMap.ext
  intro x
  have h := DFunLike.congr_fun (hRead p) x
  change (((M p) ((reader p) x)),(phaseL p ((reader p) x),phaseR p ((reader p) x))) = _
  rw [← h]
  rfl

end Continuity

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_augmented_isInvertible_of_phaseRightInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_augmented_isInvertible_of_phaseRightInverse

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_forward_continuous_transportedAugmented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_forward_continuous_transportedAugmented
