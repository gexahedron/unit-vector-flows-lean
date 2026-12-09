module

public import JainFirst.Pairwise.NativeTrineRegionalFamilyJets
public import JainFirst.Analysis.AtTopFamilyUniform

/-!
# Uniform all-order convergence over regional zeros

For every decaying common norm envelope, each fixed compact chart window
and derivative order has one neck threshold valid for all regional zeros.
Consequently the same physical jets converge along every cofinal filter.
No selection continuity, old inverse bound or rate for the derivatives is
assumed or asserted.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => ℝ × ℝ
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) P Fibre ∞
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "Regional" ℓ:max => TrineRegionalZeroData L R ψ B I ℓ

/-- One compact-window threshold controls every supplied regional zero
under the common norm envelope, at every fixed derivative order. -/
theorem TrineHeightGluingInverseFamily.eventually_regionalZero_shifted_jets
    (hδ : 0 < δ) {bound : ℝ → ℝ} (hBound : Tendsto bound atTop (𝓝 0)) :
    (∀ x (S : Set Point), IsCompact S →
      S ⊆ Floer.closedStrip ∩ (stripMap L.representative.map) ⁻¹'
        (extChartAt I₃ x).source → ∀ k (ε : ℝ), 0 < ε →
      ∀ᶠ ℓ : ℝ in atTop, ∀ C : Regional ℓ, ‖C.correction‖ ≤ bound ℓ → ∀ z ∈ S,
        dist (iteratedFDerivWithin ℝ k
          (fun w : Point ↦ extChartAt I₃ x (stripMap C.physicalMap (w.1 - ℓ, w.2)))
          Floer.closedStrip z)
          (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ stripMap L.representative.map)
            Floer.closedStrip z) < ε) ∧
    (∀ x (S : Set Point), IsCompact S →
      S ⊆ Floer.closedStrip ∩ (stripMap R.representative.map) ⁻¹'
        (extChartAt I₃ x).source → ∀ k (ε : ℝ), 0 < ε →
      ∀ᶠ ℓ : ℝ in atTop, ∀ C : Regional ℓ, ‖C.correction‖ ≤ bound ℓ → ∀ z ∈ S,
        dist (iteratedFDerivWithin ℝ k
          (fun w : Point ↦ extChartAt I₃ x (stripMap C.physicalMap (w.1 + ℓ, w.2)))
          Floer.closedStrip z)
          (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ stripMap R.representative.map)
            Floer.closedStrip z) < ε) := by
  let A (ℓ : ℝ) := {C : Regional ℓ // ‖C.correction‖ ≤ bound ℓ}
  constructor
  · intro x S hS hSub k ε hε
    have hUniform : ∀ᶠ ℓ : ℝ in atTop, ∀ a : A ℓ, ∀ z ∈ S,
        dist (iteratedFDerivWithin ℝ k
          (fun w : Point ↦ extChartAt I₃ x (stripMap a.val.physicalMap (w.1 - ℓ, w.2)))
          Floer.closedStrip z)
          (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ stripMap L.representative.map)
            Floer.closedStrip z) < ε := by
      apply eventually_forall_atTop_of_sequences
      intro length hLength a
      have h := (I.tendstoUniformlyOn_shifted_regionalZero_jets hδ hBound length hLength
        (fun n ↦ (a n).val) (fun n ↦ (a n).property)).1 x S hS hSub k
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with n hn z hz
      rw [dist_comm]
      exact hn z hz
    exact hUniform.mono fun ℓ hℓ C hNorm ↦ hℓ ⟨C, hNorm⟩
  · intro x S hS hSub k ε hε
    have hUniform : ∀ᶠ ℓ : ℝ in atTop, ∀ a : A ℓ, ∀ z ∈ S,
        dist (iteratedFDerivWithin ℝ k
          (fun w : Point ↦ extChartAt I₃ x (stripMap a.val.physicalMap (w.1 + ℓ, w.2)))
          Floer.closedStrip z)
          (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ stripMap R.representative.map)
            Floer.closedStrip z) < ε := by
      apply eventually_forall_atTop_of_sequences
      intro length hLength a
      have h := (I.tendstoUniformlyOn_shifted_regionalZero_jets hδ hBound length hLength
        (fun n ↦ (a n).val) (fun n ↦ (a n).property)).2 x S hS hSub k
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with n hn z hz
      rw [dist_comm]
      exact hn z hz
    exact hUniform.mono fun ℓ hℓ C hNorm ↦ hℓ ⟨C, hNorm⟩

/-- The original physical jets converge along any cofinal indexing
filter, including a continuous neck ray, for the supplied family. -/
theorem TrineHeightGluingInverseFamily.tendstoUniformlyOn_shifted_regionalZero_jets_filter
    (hδ : 0 < δ) {bound : ℝ → ℝ} (hBound : Tendsto bound atTop (𝓝 0))
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (C : ∀ i, Regional (length i)) (hNorm : ∀ i, ‖(C i).correction‖ ≤ bound (length i)) :
    (∀ x (S : Set Point), IsCompact S →
      S ⊆ Floer.closedStrip ∩ (stripMap L.representative.map) ⁻¹'
        (extChartAt I₃ x).source → ∀ k,
      TendstoUniformlyOn
        (fun i ↦ iteratedFDerivWithin ℝ k
          (fun z : Point ↦ extChartAt I₃ x (stripMap (C i).physicalMap (z.1 - length i, z.2)))
          Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ stripMap L.representative.map)
          Floer.closedStrip) p S) ∧
    (∀ x (S : Set Point), IsCompact S →
      S ⊆ Floer.closedStrip ∩ (stripMap R.representative.map) ⁻¹'
        (extChartAt I₃ x).source → ∀ k,
      TendstoUniformlyOn
        (fun i ↦ iteratedFDerivWithin ℝ k
          (fun z : Point ↦ extChartAt I₃ x (stripMap (C i).physicalMap (z.1 + length i, z.2)))
          Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ stripMap R.representative.map)
          Floer.closedStrip) p S) := by
  have hUniform := I.eventually_regionalZero_shifted_jets hδ hBound
  constructor
  · intro x S hS hSub k
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [hLength.eventually (hUniform.1 x S hS hSub k ε hε)] with i hi z hz
    rw [dist_comm]
    exact hi (C i) (hNorm i) z hz
  · intro x S hS hSub k
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [hLength.eventually (hUniform.2 x S hS hSub k ε hε)] with i hi z hz
    rw [dist_comm]
    exact hi (C i) (hNorm i) z hz

end JainFirst.Pairwise.TrineAmbient
