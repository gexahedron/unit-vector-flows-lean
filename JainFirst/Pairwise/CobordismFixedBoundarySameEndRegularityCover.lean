module

public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientJetRegularityCover
public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientDifferenceDecay
import all JainFirst.Native.StripAnalysis.AmbientWeightedTopology

/-! The common end jets provide the ambient weighted topology without
requiring an external anchor, separately in each ordered end stratum. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped Manifold ContDiff ENNReal

namespace JainFirst.Pairwise

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local instance sameEndRegularityFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance sameEndRegularityFiniteFour : Fact ((4 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

variable {M A Λ E H : Type} [MetricSpace M] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup Λ] [CompleteSpace Λ] [SecondCountableTopology Λ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- Every solution in an ordered end stratum has the same end readout
rate. One actual map in that stratum then supplies a common anchor
for the ambient-jet Baire argument; an empty stratum imposes no constraint. -/
theorem exists_cobordismFixedBoundary_denseRegularParameters_of_sameEndCover
    {X : Type} (param : X → Λ) (m : X → C(Square, M)) (Regular : X → Prop)
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i) {δ rate : ℝ} (hδ : 0 ≤ δ) (hRate : δ < rate)
    (ends : Bool → M)
    (hSmooth : ∀ x, ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (m x)) closedStrip)
    (hEnd : ∀ x out, CobordismFixedBoundaryEndReadoutJets I (stripMap (m x))
      (ends out) out rate)
    (hLocal : ∀ x : X, ∃ (r η rW : ℝ) (Bad : Set Λ), 0 < r ∧ 0 < η ∧ 0 < rW ∧
      IsClosed Bad ∧ IsNowhereDense Bad ∧ ∀ y : X,
        ‖param y - param x‖ < r → param y ∉ Bad →
        let b : Point → A := fun z ↦ i (stripMap (m y) z) - i (stripMap (m x) z)
        (∀ z ∈ closedStrip, ‖b z‖ ≤ η) →
        ∀ hb : MemLp (stripJet δ b) 4 μ, ‖hb.toLp (stripJet δ b)‖ < rW → Regular y) :
    ∃ Good : Set Λ, Dense Good ∧ IsGδ Good ∧ ∀ x, param x ∈ Good → Regular x := by
  classical
  by_cases h : Nonempty X
  · obtain ⟨x₀⟩ := h
    let background := i ∘ stripMap (m x₀)
    have hSmooth' (x : X) :
        ContDiffOn ℝ 1 (fun z ↦ i (stripMap (m x) z) - background z) closedStrip :=
      (((hi.comp_contMDiffOn (hSmooth x)).contDiffOn).sub
        ((hi.comp_contMDiffOn (hSmooth x₀)).contDiffOn)).of_le (by simp)
    have hMem (x : X) : MemLp (ambientStripJet i background δ (m x)) 4 μ :=
      memLp_cobordismFixedBoundary_sameEndAmbientDifference i hi
        (stripMap (m x₀)) (stripMap (m x)) (hSmooth x₀) (hSmooth x)
        ends hRate (hEnd x₀) (hEnd x) 4
    exact exists_cobordismFixedBoundary_denseRegularParameters_of_ambientJetCover
      param m Regular i background δ hδ hSmooth' hMem hLocal
  · exact ⟨univ,dense_univ,isOpen_univ.isGδ,fun x _ ↦ (h ⟨x⟩).elim⟩

end JainFirst.Pairwise
