module

public import JainFirst.Unconditional.FixedContinuationEnergy.Bound
public import JainFirst.Unconditional.FixedContinuationEnergy.Pair
public import JainFirst.Unconditional.ContinuationActualIndex.CompactActualStates
public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame
import all JainFirst.SquareThomWinding
import all JainFirst.Floer.StripClassCore

/-! Every solution is indexed and the bound holds for every witness
of the actual state index. The comparison fixes the complete chords,
including their paths. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationEnergy

open Floer Floer.V4 Analysis NativeInterface.V2 ContinuationData ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip

open Bundle JainFirst.Pairwise
open scoped TauCeti.ComplexManifold

variable {D : Type} [Fintype D]
local notation "Target" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "ωD" => sphereProductForm D
local notation "hωD" => sphereProductForm_isSymplectic D
local notation "Det" => squaredDeterminantCore (sphereProductComplexTangentCore D)

open ContinuationActualIndex.CompactEndGauge ContinuationNativeClassLocalConstancy

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Λ" => HilbertParameters
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  {D₀ : ContinuationData (sphereProductForm D)} {Pminus Pplus : StripData (sphereProductForm D)}
  {O K L₀ L₁ : Set (D → UnitSphere)}
  (low high : BraneData (sphereProductModel D) (D → UnitSphere))
  (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
  (δ : ℝ) (a : HilbertParameters)
  (input : HamiltonianChord Pplus L₀ L₁) (output : HamiltonianChord Pminus L₀ L₁)

local notation "Sol" => ContinuationStrip (family.data a)
  (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val
local notation "indexOf" => AtIndex (Z := Z) (family := family) (a := a)
  (L₀ := L₀) (L₁ := L₁) (input := input.val) (output := output.val) low high δ

def CompactBound : Prop :=
  (∀ u : Sol, ∃ k, indexOf u k) ∧
  ∀ k : ℤ, ∃ C : ℝ, ∀ u : Sol, indexOf u k → u.energy ≤ C

theorem compact_bound [SimplyConnectedSpace (D → UnitSphere)]
    (h₀ : low.support = L₀) (h₁ : high.support = L₁)
    (hLow : low.Valid (hωD).isNondegenerate) (hHigh : high.Valid (hωD).isNondegenerate)
    (l : Calibrated low) (r : Calibrated high)
    (hi : ∀ u : Sol, IndexedAt (Z := Z) family δ (fun _ ↦ L₀) (fun _ ↦ L₁)
      (fun _ ↦ low) (fun _ ↦ high) input.val output.val (a,u.map))
    (hj : ∀ u : Sol, ContinuationStripFullEndJets u δ) :
    CompactBound (Z := Z) low high family δ a input output := by
  subst L₀
  subst L₁
  refine ⟨fun u ↦ state_index (Z := Z) low high u (hi u), fun k ↦ ?_⟩
  obtain ⟨A,hA,h⟩ := pair_calibration low high (input.val chordStart) hLow hHigh l r
  refine bounded_of_zero_difference (a := false) (b := true) (D := family.data a)
    (input := input.val) (output := output.val) (δ := δ)
    (cobordismFixedBoundary_sphereProductInclusion D) (hωD).isNondegenerate hA
    input.property.2.2.1 output.property.2.2.1 (family.cylindricalEnds a)
    Pminus.hamiltonian.contMDiff.continuous Pplus.hamiltonian.contMDiff.continuous
    _ (fun u _ ↦ hj u) ?_
  intro u v hu hv
  cases isEmpty_or_nonempty D with
  | inl he =>
    have huv : u.map = v.map := ContinuousMap.ext (fun _ ↦ funext fun d ↦ isEmptyElim d)
    have hh : u = v := by cases u; cases v; congr
    subst v
    rw [sub_self,map_zero]
  | inr hn =>
    have he := state_index_difference low high hLow hHigh u v u.atLower u.atUpper
      v.atLower v.atUpper hu hv
    let c := closedSignedSquareDifference (X := TopCat.of Target)
      (stripLabels low.support high.support) false true u.map v.map u.atLower u.atUpper
      v.atLower v.atUpper (fun t ↦ (u.atOutput t).trans (v.atOutput t).symm)
      (fun t ↦ (u.atInput t).trans (v.atInput t).symm)
    change A c.val = 0
    rw [h, ← he,sub_self,Int.cast_zero,mul_zero]

end JainFirst.Unconditional.FixedContinuationEnergy
