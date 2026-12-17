module

public import JainFirst.Unconditional.MovingEndInverse.Center
public import JainFirst.Unconditional.MovingEndInverse.Recenter
public import JainFirst.Unconditional.CompactCompositionInverse.Slope
import all JainFirst.Unconditional.CompactCompositionInverse.Slope
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse
import all JainFirst.Native.BlockF2WeightGauge

/-! Weight comparison after centring the patch half-way between the two components. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 240000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

local notation "Jet" => (V × V × V)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => Lp (Jet →L[ℝ] V) ∞ ν
local notation "Endo" => (V →L[ℝ] V)


open JainFirst.Unconditional.MovingEndInverse


open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Y" => StripLp (E := V) 4
local notation "W[" δ "," P "]" => StripW1p δ P 4

variable {P Q : Bool → ℝ → Submodule ℝ V} {δ : ℝ}

open JainFirst.Floer.V4

def MatchesJet (i : Fin 3) (c : ℝ → ℝ) (S : ℝ → Symbol) (N : Symbol)
    (B : ℝ → Point → Endo) : Prop :=
  ∀ᶠ R in atTop, ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch R i → ∀ j : Jet,
    S R (z+(c R,0)) (stripFibreJetField (B R) (z+(c R,0)) j) =
      B R (z+(c R,0)) (N (z+((![R,0,-R] : Fin 3 → ℝ) i,0)) j)

def WeightComparison (δ : ℝ) (i : Fin 3) (c : ℝ → ℝ) (S : ℝ → Symbol) (N : Symbol)
    (B : ℝ → Point → Endo) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch R i →
    ‖(stripSmoothWeightSpliceSymbol (centeredSymbol (S R) δ (c R)) 0 z).comp
      (stripFibreJetField (fun w ↦ B R (w+(c R,0))) z) -
      (B R (z+(c R,0))).comp (N (z+((![R,0,-R] : Fin 3 → ℝ) i,0)))‖ ≤ ε

theorem member_weight_comparison (i : Fin 3) (c : ℝ → ℝ) (S : ℝ → Symbol) (N : Symbol)
    (B : ℝ → Point → Endo) (hc : ∀ R, c R = (![R,0,-R] : Fin 3 → ℝ) i)
    (hCov : MatchesJet i c S N B) :
    WeightComparison δ i c S (stripSmoothWeightSpliceSymbol N δ) B := by
  intro ε hε
  filter_upwards [hCov] with R hR
  have hp := (measurePreserving_nativeStripShift (c R)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [nativeStripTranslateLp_ae ∞ (c R) (stripSmoothWeightSpliceSymbol (S R) δ),
    hp.eventually (stripSmoothWeightSpliceSymbol_ae (S R) δ),
    hp.eventually (stripSmoothWeightSpliceSymbol_ae N δ),hR] with z ht ha hn hh hz
  rw [smoothSplice_zero,centeredSymbol,ht,shift_fibre_jet,← hc R]
  have he : (stripSmoothWeightSpliceSymbol (S R) δ (z+(c R,0))).comp
      (stripFibreJetField (B R) (z+(c R,0))) =
      (B R (z+(c R,0))).comp (stripSmoothWeightSpliceSymbol N δ (z+(c R,0))) := by
    apply ContinuousLinearMap.ext
    intro j
    have H := hh hz j
    rw [← hc R] at H
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,ha,hn,H,
      stripFibreJetField_apply,map_sub,map_smul]
  rw [he,sub_self,norm_zero]
  exact hε.le

theorem autonomous_weight_comparison (hδ : 0 ≤ δ)
    (i : Fin 3) (c : ℝ → ℝ) (S : ℝ → Symbol) (N : Symbol)
    (B : ℝ → Point → Endo) (a : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ᶠ R : ℝ in atTop, ∀ z ∈ spatialSpliceFramePatch R i ∩ Floer.openStrip,
      R/16 ≤ |(z+(c R,0)).1| ∧ a = (if 0 ≤ (z+(c R,0)).1 then δ else -δ) ∧
        ‖B R (z+(c R,0))‖ ≤ C)
    (hCov : MatchesJet i c S N B) :
    WeightComparison δ i c S (stripDirectionalSymbol N a) B := by
  intro ε hε
  let η := ε/(C+1)
  have he : 0 < η := by dsimp [η]; positivity
  filter_upwards [hB,hCov,eventually_ge_atTop (16 * (δ / η + 1)),eventually_gt_atTop 0]
    with R hb hh hr hr'
  let r := (![R,0,-R] : Fin 3 → ℝ) i
  have hn := (measurePreserving_nativeStripShift r).quasiMeasurePreserving.tendsto_ae.eventually
    (stripDirectionalSymbol_ae N a)
  have hp := (measurePreserving_nativeStripShift (c R)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [nativeStripTranslateLp_ae ∞ (c R) (stripSmoothWeightSpliceSymbol (S R) δ),
    hp.eventually (stripSmoothWeightSpliceSymbol_ae (S R) δ),hn,hh,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z ht hs hz hq ho hpatch
  obtain ⟨hl,ha,hbc⟩ := hb z ⟨hpatch,ho⟩
  have hnz : (z+(c R,0)).1 ≠ 0 := abs_pos.mp ((by positivity : 0 < R/16).trans_le hl)
  rw [smoothSplice_zero,centeredSymbol,ht,shift_fibre_jet]
  refine (variable_exterior_weight _ (B R) _ (S R (z+(c R,0))) _ (N (z+(r,0))) hδ hnz
    (hq hpatch) hs (fun j ↦ ?_)).trans ?_
  · rw [← ha]
    exact hz j
  · have hc' : ‖B R (z+(c R,0))‖ ≤ C + 1 := hbc.trans (le_add_of_nonneg_right zero_le_one)
    refine (mul_le_mul (far_weight_le hδ he hr hl) hc' (norm_nonneg _) he.le).trans_eq ?_
    exact div_mul_cancel₀ ε (by positivity : C + 1 ≠ 0)

end JainFirst.Native.StripAnalysis
