module
public import JainFirst.Unconditional.CompactEndInverse.Recovery

public import JainFirst.Unconditional.MovingEndInverse.Signed
public import JainFirst.Unconditional.MovingEndInverse.Parameter
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse
import all JainFirst.Native.BlockF2WeightGauge

/-! Physical slice recovery on the three cut components. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Native.Slice.Block

set_option autoImplicit false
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

open JainFirst.StripGluing

theorem compact_end_recoveries (side : Bool) {H : ℝ} (hH : 0 ≤ H) (ξ χ : Point → V) (hδ : 0 ≤ δ) (K : InteriorPhaseTest V)
    (X : Fin 3 → Planes) (D : ∀ i, W[0,X i] →L[ℝ] Y) (col : Fin 3 → ℝ →L[ℝ] Y)
    (hcol : ∀ i, i ≠ outerIndex (!side) → col i = 0)
    (hv : VectorRecovery side hδ K ξ χ (D (outerIndex side)))
    (hs : (D 1).IsInvertible)
    (hw : ((D (outerIndex (!side))).coprod (col (outerIndex (!side)))).IsInvertible)
    :
    ∃ B : Fin 3 → ℝ, (∀ i, 0 ≤ B i) ∧ ∀ᶠ R : ℝ in atTop,
    ∀ (Q : Planes)
      (b : ∀ i, StripFibreMap (shiftedStripPlanes (X i) (breakingOffsets side R i)) Q)
      (d : ∀ i, StripFibreMap Q (shiftedStripPlanes (X i) (breakingOffsets side R i)))
      (f : Fin 3 → Point → Endo),
      (∀ i, (b i).toFun = fun z ↦ threeStripSourceWeight R i
        (z.1 + -breakingCenter side R) • f i (z+(-breakingCenter side R,0))) →
      (∀ᵐ z ∂ν, ∀ w : V, ∑ i, (b i).toFun z ((d i).toFun z w) = w) →
      (∀ z : Point, z + (breakingShift side (2*R),0) ∈ tsupport K.cutoff →
        f (outerIndex side) (z+(-breakingCenter side R,0)) (ξ (z+(breakingShift side (2*R),0))) = χ (z+(breakingShift side (2*R),0))) →
      ‖(b (outerIndex side)).sourceMap 0 4‖ ≤ H →
      ∀ i, LocalRecovery (D i) (col i) (parameterCut (outerIndex (!side)) i)
        (pulledPhase (stripWeightGauge δ 0 Q 4)
          (K.sourceFunctional hδ (breakingShift side (2*R)) (ContinuousLinearEquiv.refl ℝ V)))
        (nativeFibrePatch 4 (breakingOffsets side R i) (b i))
        (nativeFibreSourceCut 4 (breakingOffsets side R i) (d i)) (B i) := by
  obtain ⟨uv,hu,h⟩ := hv H hH
  obtain ⟨g,hg⟩ := hs
  obtain ⟨l,hl⟩ := hw
  obtain ⟨r,_,hr⟩ := exists_phaseColumn_support_radius K
  have hne : outerIndex side ≠ outerIndex (!side) := by cases side <;> decide
  have hn : (1 : Fin 3) ≠ outerIndex side := by cases side <;> decide
  have hm : (1 : Fin 3) ≠ outerIndex (!side) := by cases side <;> decide
  let B (i : Fin 3) := if i = outerIndex side then uv
    else if i = 1 then ‖g.symm.toContinuousLinearMap‖ else ‖l.symm.toContinuousLinearMap‖
  refine ⟨B,fun i ↦ by unfold B; split_ifs <;> positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0,eventually_ge_atTop (2*r)] with R hR hpos hlarge
  intro Q b d f hfun hp hplate hbd
  let a := breakingOffsets side R
  let φ := pulledPhase (stripWeightGauge δ 0 Q 4) (K.sourceFunctional hδ (breakingShift side (2*R)) (ContinuousLinearEquiv.refl ℝ V))
  let put := fun i ↦ nativeFibrePatch 4 (a i) (b i)
  let cut := fun i ↦ nativeFibreSourceCut 4 (a i) (d i)
  have hnear (z : Point) (hz : z + (breakingShift side (2*R),0) ∈ tsupport K.cutoff) :
      |z.1 + -breakingCenter side R + breakingShift side R| ≤ R/2 :=
    ordinary_window side ((hr _ hz).trans (by linarith))
  have hz (i) (hi : i ≠ outerIndex side) (u) : φ (put i u) = 0 := by
    refine inserted_phase_zero hδ K _ _ (ContinuousLinearEquiv.refl ℝ V) (b i) ?_ u
    intro z ht
    simp only [hfun,((outer_plateau hpos side (hnear z ht)).1 i hi).1,zero_smul]
  intro i
  by_cases hi : i = outerIndex side
  · subst i
    have hcut : (∑ i, (put i).comp (cut i)) = ContinuousLinearMap.id ℝ W[0,Q] := by
      simp only [put,cut,nativeFibrePatch_comp_sourceCut]
      exact stripFibrePartition_source d b 4 0 le_rfl hp
    simp only [hcol _ hne,parameterCut,hne,ite_false,show B (outerIndex side) = uv by simp [B]]
    refine hR Q _ (b _) (cut _) (by simp [breakingOffsets]) hbd ?_
      (pullback_on_sole_patch φ cut put hcut _ hz)
    intro z ht
    simp only [hfun,(outer_plateau hpos side (hnear z ht)).2.1,one_smul]
    exact hplate z ht
  by_cases h1 : i = 1
  · subst i
    simp only [hcol _ hm,parameterCut,hm,ite_false]
    exact local_stationary _ g hg φ (put 1) (cut 1) (hz 1 hn) (by simp [B,hn])
  have hi' : i = outerIndex (!side) := by
    cases side <;> fin_cases i <;> norm_num [outerIndex] at *
  subst i
  exact local_member _ _ _ l hl φ (put _) (cut _) (hz _ hne.symm) (by simp [B,hne.symm,Ne.symm hm])

end JainFirst.Native.StripAnalysis
