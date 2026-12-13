module

public import JainFirst.Unconditional.MovingEndInverse.EndInverse
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse
import all JainFirst.Native.BlockF2WeightGauge

/-! Combine the three localized inverse results without changing their order, test or parameter column. -/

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

/-- Only the length column on the member side may be nonzero. -/
structure EndPatch (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (Q : ℝ → Bool → ℝ → Submodule ℝ V)
    (S : ℝ → Lp ((V × V × V) →L[ℝ] V) ∞ ν) (side : Bool) (δ : ℝ) (i : Fin 3) where
  X : Bool → ℝ → Submodule ℝ V
  A : Lp ((V × V × V) →L[ℝ] V) ∞ ν
  ds : ∀ᵐ z ∂ν, ∀ w : V, A z (0,w,0) = w
  patch : SplicePatch 0 (fun R ↦ shiftedStripPlanes (Q R) (breakingCenter side R))
      (fun R ↦ centeredSymbol (S R) δ (breakingCenter side R)) X A i

theorem choose_ends (side : Bool) (T : Fin 3 → Type)
    (v : T (outerIndex side)) (s : T 1) (w : T (outerIndex (!side))) :
    ∃ t : ∀ i, T i, t (outerIndex side) = v ∧ t 1 = s ∧ t (outerIndex (!side)) = w := by
  have hn : outerIndex side ≠ outerIndex (!side) := by cases side <;> decide
  have hm : (1 : Fin 3) ≠ outerIndex (!side) := by cases side <;> decide
  have hv : (1 : Fin 3) ≠ outerIndex side := by cases side <;> decide
  have hall (i : Fin 3) (hi : i ≠ outerIndex side) (hj : i ≠ 1) :
      outerIndex (!side) = i := by
    cases side <;> fin_cases i <;> norm_num [outerIndex] at *
  let t (i : Fin 3) : T i :=
    if hi : i = outerIndex side then hi.symm ▸ v
    else if hj : i = 1 then hj.symm ▸ s
    else (hall i hi hj) ▸ w
  exact ⟨t,by simp [t],by simp [t,hv],by simp [t,Ne.symm hn,Ne.symm hm]⟩

theorem combine_end_patches [FiniteDimensional ℝ V] (side : Bool) (hδ : 0 ≤ δ)
    (Q : ℝ → Planes) (S : ℝ → Symbol)
    (hS : ∀ R, ∀ᵐ z ∂ν, ∀ w : V, S R z (0,w,0) = w)
    (column : ℝ → ℝ →L[ℝ] Y) (K : InteriorPhaseTest V) (e : ℝ → PhaseFrame V)
    (v : EndPatch V Q S side δ (outerIndex side))
    (s : EndPatch V Q S side δ 1)
    (w : EndPatch V Q S side δ (outerIndex (!side))) (m : ℝ →L[ℝ] Y)
    (hv : SignedRecovery side hδ K (stripJetOperator 0 v.X 4 v.A))
    (hs : (stripJetOperator 0 s.X 4 s.A).IsInvertible)
    (hw : ((stripJetOperator 0 w.X 4 w.A).coprod m).IsInvertible)
    (hplate : ∀ᶠ R in atTop, ∀ z : Point, z + (breakingShift side (2*R),0) ∈ tsupport K.cutoff →
      ∀ a, (e R).read z (v.patch.toWhole R (z+(-breakingCenter side R,0)) a) = a)
    (hparam : ∀ᶠ R in atTop,
      let p := (stripWeightTargetGauge (V := V) δ 4).toContinuousLinearMap.comp (column R)
      (∀ t, ∀ᵐ z ∂ν, R/2 < |z.1| → p t z = 0) ∧
      (∀ t, ∀ᵐ z ∂ν, w.patch.fromWhole R (z+(-breakingCenter side R,0))
        (p t z) = m t z)) :
    ∃ B > (0 : ℝ), ∀ᶠ R in atTop,
      HasPhysicalJointInverse ((e R).test K hδ (breakingShift side (2*R)))
        ((stripJetOperator δ (Q R) 4 (S R)).coprod (column R)) B := by
  obtain ⟨t,htv,hts,htw⟩ := choose_ends side (EndPatch V Q S side δ) v s w
  subst v
  subst s
  subst w
  let col (i : Fin 3) := if i = outerIndex (!side) then m else 0
  refine end_joint_inverse side hδ Q S hS column K e (fun i ↦ (t i).X)
    (fun i ↦ (t i).A) col (fun i ↦ (t i).patch) (fun i ↦ (t i).ds)
    (fun i hi ↦ by simp [col,hi]) ?_ ?_ ?_ ?_ ?_
  · exact hv
  · exact hs
  · simpa only [col,ite_true] using hw
  · exact hplate
  · simpa only [col,ite_true] using hparam

end JainFirst.Native.StripAnalysis
