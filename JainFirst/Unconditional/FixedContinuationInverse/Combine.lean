module
public import JainFirst.Unconditional.FixedContinuationInverse.Uniform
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

open JainFirst.Unconditional.FixedContinuationInverse

theorem fixed_end_patches [FiniteDimensional ℝ V] (ξ χ : Point → V) (side : Bool) (hδ : 0 ≤ δ)
    (Q : ℝ → Planes) (S : ℝ → Symbol)
    (hS : ∀ R, ∀ᵐ z ∂ν, ∀ w : V, S R z (0,w,0) = w)
    (e : ℝ → V ≃ₗᵢ[ℝ] V) (K : InteriorPhaseTest V)
    (v : EndPatch V Q S side δ (outerIndex side))
    (s : EndPatch V Q S side δ 1)
    (w : EndPatch V Q S side δ (outerIndex (!side)))
    (hv : AlignedRecovery side hδ K ξ χ (stripJetOperator 0 v.X 4 v.A))
    (hs : (stripJetOperator 0 s.X 4 s.A).IsInvertible)
    (hw : (stripJetOperator 0 w.X 4 w.A).IsInvertible)
    (hplate : ∀ᶠ R in atTop, ∀ z : Point, z + (breakingShift side (2*R),0) ∈ tsupport K.cutoff →
      e R (v.patch.toWhole R (z+(-breakingCenter side R,0)) (ξ (z+(breakingShift side (2*R),0)))) = χ (z+(breakingShift side (2*R),0))) :
    ∃ B > (0 : ℝ), ∀ᶠ R in atTop,
      HasFixedInverse (K.sourceFunctional hδ (breakingShift side (2*R)) (e R).toContinuousLinearEquiv)
        (stripJetOperator δ (Q R) 4 (S R)) B := by
  obtain ⟨t,htv,hts,htw⟩ := choose_ends side (EndPatch V Q S side δ) v s w
  subst v
  subst s
  subst w
  exact fixed_end_inverse ξ χ side hδ Q S hS K e (fun i ↦ (t i).X)
    (fun i ↦ (t i).A) (fun i ↦ (t i).patch) (fun i ↦ (t i).ds)
    hv hs hw hplate

end JainFirst.Native.StripAnalysis
