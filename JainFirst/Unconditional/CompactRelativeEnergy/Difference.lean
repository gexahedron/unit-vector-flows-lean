module

public import JainFirst.Unconditional.FixedContinuationEnergy.CorrectedDifference
import all JainFirst.Floer.ContinuationEnds

/-! Compare the corrected energies on two different continuation
equations that have the same two endpoint Hamiltonians. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactRelativeEnergy

open JainFirst.Unconditional.FixedContinuationEnergy

open Floer Floer.V4 Analysis NativeInterface.V2 ContinuationData ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D D' : ContinuationData form}
  {O : Type} {L : O → Set M} {a b : O} {input output : C(ChordInterval, M)}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

variable {A : PolygonClass (TopCat.of M) L →ₗ[ℤ] ℝ}

theorem varying_difference
    (ι : SmoothEmbedding I 𝓘(ℝ, V) ∞ M V)
    (hω : form.IsNondegenerate) (hA : ReadsArea L form A)
    (u : ContinuationStrip D (fun _ ↦ L a) (fun _ ↦ L b) input output)
    (v : ContinuationStrip D' (fun _ ↦ L a) (fun _ ↦ L b) input output)
    (hi : ContMDiffOn 𝓘(ℝ) I ∞ (input ∘ chordParameter) Width)
    (ho : ContMDiffOn 𝓘(ℝ) I ∞ (output ∘ chordParameter) Width)
    {δ : ℝ} (hu : ContinuationStripFullEndJets u δ) (hv : ContinuationStripFullEndJets v δ)
    {R R' : ℝ} {Hm Hp : ℝ → M → ℝ} (hends : D.CylindricalEnds R Hm Hp)
    (hends' : D'.CylindricalEnds R' Hm Hp)
    (hHm : Continuous (uncurry Hm)) (hHp : Continuous (uncurry Hp)) :
    A (signedSquareClass L a b u.map u.atLower u.atUpper -
        signedSquareClass L a b v.map v.atLower v.atUpper) =
      u.energy + curvatureTerm D u.map - (v.energy + curvatureTerm D' v.map) := by
  rw [← class_sub L a b u.map v.map u.atLower u.atUpper v.atLower v.atUpper
    (fun t ↦ (u.atOutput t).trans (v.atOutput t).symm)
    (fun t ↦ (u.atInput t).trans (v.atInput t).symm), map_sub,
    reparam_energy ι hω hA u hi ho hu hends hHm hHp,
    reparam_energy ι hω hA v hi ho hv hends' hHm hHp]
  ring

end JainFirst.Unconditional.CompactRelativeEnergy
