module
public import JainFirst.Unconditional.CompactEndInverse.Three

public import JainFirst.Unconditional.MovingEndInverse.Three
public import JainFirst.Unconditional.MovingEndInverse.Cutoffs
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse
import all JainFirst.Native.BlockF2WeightGauge

/-! The actual compact test and the length column give a sliced joint isomorphism. -/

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

/-- The parameter R in the families is the half-distance. The actual
autonomous component is at a signed distance of 2R from the member. -/
theorem compact_end_joint [FiniteDimensional ℝ V] (ξ χ : Point → V) (side : Bool) (hδ : 0 ≤ δ)
    (Q : ℝ → Planes) (S : ℝ → Symbol)
    (hS : ∀ R, ∀ᵐ z ∂ν, ∀ w : V, S R z (0,w,0) = w)
    (column : ℝ → ℝ →L[ℝ] Y) (K : InteriorPhaseTest V)
    (X : Fin 3 → Planes) (A : Fin 3 → Symbol) (col : Fin 3 → ℝ →L[ℝ] Y)
    (C : ∀ i, SplicePatch 0 (fun R ↦ shiftedStripPlanes (Q R) (breakingCenter side R))
      (fun R ↦ centeredSymbol (S R) δ (breakingCenter side R)) (X i) (A i) i)
    (hA : ∀ i, ∀ᵐ z ∂ν, ∀ w : V, A i z (0,w,0) = w)
    (hcol : ∀ i, i ≠ outerIndex (!side) → col i = 0)
    (hv : VectorRecovery side hδ K ξ χ
      (stripJetOperator 0 (X (outerIndex side)) 4 (A (outerIndex side))))
    (hs : (stripJetOperator 0 (X 1) 4 (A 1)).IsInvertible)
    (hw : ((stripJetOperator 0 (X (outerIndex (!side))) 4 (A (outerIndex (!side)))).coprod
      (col (outerIndex (!side)))).IsInvertible)
    (hplate : ∀ᶠ R in atTop, ∀ z : Point, z + (breakingShift side (2*R),0) ∈ tsupport K.cutoff →
      (C (outerIndex side)).toWhole R (z+(-breakingCenter side R,0)) (ξ (z+(breakingShift side (2*R),0))) = χ (z+(breakingShift side (2*R),0)))
    (hparam : ∀ᶠ R in atTop,
      let p := (stripWeightTargetGauge (V := V) δ 4).toContinuousLinearMap.comp (column R)
      (∀ t, ∀ᵐ z ∂ν, R/2 < |z.1| → p t z = 0) ∧
      (∀ t, ∀ᵐ z ∂ν, (C (outerIndex (!side))).fromWhole R (z+(-breakingCenter side R,0))
        (p t z) = col (outerIndex (!side)) t z)) :
    ∃ B > (0 : ℝ), ∀ᶠ R in atTop,
      HasPhysicalJointInverse (K.sourceFunctional hδ (breakingShift side (2*R)) (ContinuousLinearEquiv.refl ℝ V))
        ((stripJetOperator δ (Q R) 4 (S R)).coprod (column R)) B := by
  let c := breakingCenter side
  let a := breakingOffsets side
  let D (i : Fin 3) := stripJetOperator 0 (X i) 4 (A i)
  obtain ⟨B₀,B₁,hB,_,hcut⟩ :=
    shifted_splice_cutoffs δ Q S hS c a (breakingOffsets_sum side) X A C hA
  obtain ⟨u,hu,hU⟩ := compact_end_recoveries side hB ξ χ hδ K X D col hcol hv hs hw
  let H := max 1 (max B₀ B₁)
  have hH : 1 ≤ H := le_max_left _ _
  have hn := zero_le_one.trans hH
  let phase (R : ℝ) : W[δ,Q R] →L[ℝ] ℝ := K.sourceFunctional hδ (breakingShift side (2*R)) (ContinuousLinearEquiv.refl ℝ V)
  refine nativeJointInverse 4 δ X Q S hS phase column (C := ∑ i, u i * H) hH
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu i) hn) ?_
  intro ε hε
  filter_upwards [hcut ε hε,hU,hplate,hparam,eventually_gt_atTop 0]
    with R hc hr ht hp hpos
  obtain ⟨b,d,hb,hd,hpart,hbd,hf,hrev⟩ := hc
  let p := (stripWeightTargetGauge (V := V) δ 4).toContinuousLinearMap.comp (column R)
  let j := outerIndex (!side)
  have hj : a R j = 0 := by cases side <;> norm_num [j,a,breakingOffsets,outerIndex]
  have hread := member_column side hpos X (a R) hj d (fun i ↦ (C i).fromWhole R) hd
    p col hcol hp.1 hp.2
  have hwrite := merge_columns j p col (fun i ↦ nativeFibreCut 4 (a R i) (d i))
    (fun i ↦ nativeFibreMerge 4 (a R i) (b i)) (by
      simp only [nativeFibreMerge_comp_cut]
      exact stripFibrePartition_target d b 4 hpart) hcol hread
  refine splice_recoveries 4 X (Q R) (a R) _ A _ p j col hn hε.le b d hpart ?_ hf hrev
    hwrite hread u ?_
  · intro i
    exact ⟨(hbd i).1.trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hbd i).2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · exact hr (Q R) b d (fun i ↦ (C i).toWhole R) hb hpart ht (hbd _).1

end JainFirst.Native.StripAnalysis
