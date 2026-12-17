module
public import JainFirst.Unconditional.CompactEndInverse.Joint
public import JainFirst.Unconditional.MovingEndInverse.Triplet

public import JainFirst.Unconditional.MovingEndInverse.EndInverse
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse
import all JainFirst.Native.BlockF2WeightGauge

/-! Keep both frame readings of the same translation vector across the three patches. -/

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

theorem compact_end_patches [FiniteDimensional ℝ V] (ξ χ : Point → V) (side : Bool) (hδ : 0 ≤ δ)
    (Q : ℝ → Planes) (S : ℝ → Symbol)
    (hS : ∀ R, ∀ᵐ z ∂ν, ∀ w : V, S R z (0,w,0) = w)
    (column : ℝ → ℝ →L[ℝ] Y) (K : InteriorPhaseTest V)
    (v : EndPatch V Q S side δ (outerIndex side))
    (s : EndPatch V Q S side δ 1)
    (w : EndPatch V Q S side δ (outerIndex (!side))) (m : ℝ →L[ℝ] Y)
    (hv : VectorRecovery side hδ K ξ χ (stripJetOperator 0 v.X 4 v.A))
    (hs : (stripJetOperator 0 s.X 4 s.A).IsInvertible)
    (hw : ((stripJetOperator 0 w.X 4 w.A).coprod m).IsInvertible)
    (hplate : ∀ᶠ R in atTop, ∀ z : Point, z + (breakingShift side (2*R),0) ∈ tsupport K.cutoff →
      v.patch.toWhole R (z+(-breakingCenter side R,0)) (ξ (z+(breakingShift side (2*R),0))) = χ (z+(breakingShift side (2*R),0)))
    (hparam : ∀ᶠ R in atTop,
      let p := (stripWeightTargetGauge (V := V) δ 4).toContinuousLinearMap.comp (column R)
      (∀ t, ∀ᵐ z ∂ν, R/2 < |z.1| → p t z = 0) ∧
      (∀ t, ∀ᵐ z ∂ν, w.patch.fromWhole R (z+(-breakingCenter side R,0))
        (p t z) = m t z)) :
    ∃ B > (0 : ℝ), ∀ᶠ R in atTop,
      HasPhysicalJointInverse (K.sourceFunctional hδ (breakingShift side (2*R)) (ContinuousLinearEquiv.refl ℝ V))
        ((stripJetOperator δ (Q R) 4 (S R)).coprod (column R)) B := by
  obtain ⟨t,htv,hts,htw⟩ := choose_ends side (EndPatch V Q S side δ) v s w
  subst v
  subst s
  subst w
  let col (i : Fin 3) := if i = outerIndex (!side) then m else 0
  refine compact_end_joint ξ χ side hδ Q S hS column K (fun i ↦ (t i).X)
    (fun i ↦ (t i).A) col (fun i ↦ (t i).patch) (fun i ↦ (t i).ds)
    (fun i hi ↦ by simp [col,hi]) ?_ ?_ ?_ ?_ ?_
  · exact hv
  · exact hs
  · simpa only [col,ite_true] using hw
  · exact hplate
  · simpa only [col,ite_true] using hparam

end JainFirst.Native.StripAnalysis
