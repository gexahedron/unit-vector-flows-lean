module

public import JainFirst.Pairwise.CobordismFixedBoundaryFramedEndWeights
public import JainFirst.Pairwise.CobordismFixedBoundaryMeasuredWeightFredholm
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndSplice
public import JainFirst.Native.StripAnalysis.StripDirectionalParametrix
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeEndFrame
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeEndReference
import all JainFirst.Pairwise.CobordismFixedBoundaryMeasuredWeightFredholm
import all JainFirst.Native.StripAnalysis.FibreDefect
import all JainFirst.Native.StripAnalysis.VariablePrincipalFredholm
import all JainFirst.Native.BlockF2TwoTailCover
import all JainFirst.Native.BlockF2WeightGauge
import all JainFirst.Native.BlockF2FibreTransport

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-!
Both signed physical inverses give one literal timed model in the actual frame of the same end.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Module Set TauCeti
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis Native.Slice.Block

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "Point" => (ℝ × ℝ)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "Jet" V:max => (V × V × V)
local notation "Symbol" V:max => (Jet V →L[ℝ] V)
local notation "PlaneField" V:max => (Bool → ℝ → Submodule ℝ V)
local instance directionalFramedPayloadFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section PhysicalExterior

local notation "Square" => (ChordInterval × ChordInterval)
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => (stripTransportMidpoint)
local notation "tail" b:max => (ite (b = true) (atTop : Filter ℝ) atBot)

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u}
  {form : SmoothTwoForm I M} {A : StripData form}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix} {δ : ℝ}


local notation "ExteriorJet" => (E × E × E)
local notation "Symbol" => (ExteriorJet →L[ℝ] E)

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The selected end frame transports the same signed physical symbol at both
weights. The two transported symbols agree because their literal timed
readouts agree almost everywhere. -/
theorem signedPhysicalEndWeights_in_same_frame
    (F : CobordismFixedBoundaryAmbientFrame i u) (d : Bool) (p : N₀) (q : N₁)
    (N : Lp (ExteriorJet →L[ℝ] E) ∞ ν) (a : ℝ)
    (hN : ∀ᵐ z ∂ν, ∀ v : ExteriorJet, N z v = v.2.1 +
      (cobordismFixedBoundary_physicalEndpointComplex A (u (side d,mid)) z.2).toLinearMap.toContinuousLinearMap v.2.2)
    (hSigned : ∀ η : ℝ, |η| ≤ |a| →
      let P := cobordismFixedBoundary_physicalEndpointPlanes (I₀ := I₀) (I₁ := I₁) (I := I) j₀ j₁ p q
      (stripJetOperator η P 4 N).IsInvertible ∧
        (stripConstantPrincipal
          (cobordismFixedBoundary_physicalEndpointComplex A (u (side d,mid)) 0).toLinearMap.toContinuousLinearMap
          η P 4).IsInvertible) :
    let Q := cobordismFixedBoundary_framedEndpointPlanes (I₀ := I₀) (I₁ := I₁) F d j₀ j₁ p q
    let J (t : ℝ) := (cobordismFixedBoundary_timeEndComplex A F d t).toLinearMap.toContinuousLinearMap
    ∃ B : Lp (ExteriorJet →L[ℝ] E) ∞ ν,
      (∀ᵐ z ∂ν, ∀ v : ExteriorJet, B z v = v.2.1 + J z.2 v.2.2) ∧
      (stripJetOperator |a| Q 4 B).IsInvertible ∧
      (stripJetOperator (-|a|) Q 4 B).IsInvertible ∧
      (stripConstantPrincipal (J 0) |a| Q 4).IsInvertible ∧
      (stripConstantPrincipal (J 0) (-|a|) Q 4).IsInvertible := by
  obtain ⟨hpT,hpC⟩ := hSigned |a| (by rw [abs_abs])
  obtain ⟨hmT,hmC⟩ := hSigned (-|a|) (by rw [abs_neg,abs_abs])
  obtain ⟨M,hM,hpT',hpC'⟩ :=
    cobordismFixedBoundary_framedEndpointWeights_of_physical
      (A := A) (j₀ := j₀) (j₁ := j₁) F d p q N |a| hN hpT hpC
  obtain ⟨M',hM',hmT',hmC'⟩ :=
    cobordismFixedBoundary_framedEndpointWeights_of_physical
      (A := A) (j₀ := j₀) (j₁ := j₁) F d p q N (-|a|) hN hmT hmC
  have heq : M' = M := by
    apply Lp.ext
    filter_upwards [hM',hM] with z hz' hz
    exact ContinuousLinearMap.ext fun v ↦ (hz' v).trans (hz v).symm
  rw [heq] at hmT'
  exact ⟨M,hM,hpT',hmT',hpC',hmC'⟩

end PhysicalExterior

end JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds

/-- info: 'JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds.signedPhysicalEndWeights_in_same_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds.signedPhysicalEndWeights_in_same_frame
