module

public import JainFirst.Pairwise.TrineGluingCompactConvergence
public import JainFirst.Analysis.AtTopFamilyUniform

/-!
# Uniform compact-window jets over all actual correction choices

For each fixed derivative order, target chart and compact closed-strip
window, one neck threshold controls every correction packet and every
exact native recovery. No continuous choice of packets or recoveries is
assumed. This follows by ruling out a cofinal sequence of counterexamples
using the original-sequence convergence theorem.

These are compact-window estimates. They do not assert uniform control
on the full infinite strip, an exponential derivative rate, existence of
native recoveries, or a collar parametrization.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => ℝ × ℝ
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "Correction" rate:max K:max ρ:max ℓ:max =>
  TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ

/-- Every exact native recovery satisfies one uniform eventual jet estimate,
with the threshold independent of the correction choices. The two component
representatives, original datum, weight and inverse family are retained. -/
theorem TrineHeightGluingInverseFamily.eventually_shifted_recovered_jets
    (hδ : 0 ≤ δ) {rate K ρ : ℝ} (hRate : 0 < rate) :
    (∀ x (S : Set Point), IsCompact S →
      S ⊆ Floer.closedStrip ∩ (stripMap L.representative.map) ⁻¹'
        (extChartAt I₃ x).source → ∀ k (ε : ℝ), 0 < ε →
      ∀ᶠ ℓ : ℝ in atTop, ∀ C : Correction rate K ρ ℓ,
        ∀ g : Strip D input output, g.map = C.physicalMap → ∀ z ∈ S,
          dist (iteratedFDerivWithin ℝ k
            (fun w : Point ↦ extChartAt I₃ x (stripMap g.map (w.1 - ℓ,w.2)))
            Floer.closedStrip z)
            (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ stripMap L.representative.map)
              Floer.closedStrip z) < ε) ∧
    (∀ x (S : Set Point), IsCompact S →
      S ⊆ Floer.closedStrip ∩ (stripMap R.representative.map) ⁻¹'
        (extChartAt I₃ x).source → ∀ k (ε : ℝ), 0 < ε →
      ∀ᶠ ℓ : ℝ in atTop, ∀ C : Correction rate K ρ ℓ,
        ∀ g : Strip D input output, g.map = C.physicalMap → ∀ z ∈ S,
          dist (iteratedFDerivWithin ℝ k
            (fun w : Point ↦ extChartAt I₃ x (stripMap g.map (w.1 + ℓ,w.2)))
            Floer.closedStrip z)
            (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ stripMap R.representative.map)
              Floer.closedStrip z) < ε) := by
  let A (ℓ : ℝ) := Σ C : Correction rate K ρ ℓ,
    {g : Strip D input output // g.map = C.physicalMap}
  constructor
  · intro x S hS hSub k ε hε
    have hUniform : ∀ᶠ ℓ : ℝ in atTop, ∀ a : A ℓ, ∀ z ∈ S,
        dist (iteratedFDerivWithin ℝ k
          (fun w : Point ↦ extChartAt I₃ x (stripMap a.2.val.map (w.1 - ℓ,w.2)))
          Floer.closedStrip z)
          (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ stripMap L.representative.map)
            Floer.closedStrip z) < ε := by
      apply eventually_forall_atTop_of_sequences
      intro length hLength a
      have h := (I.tendstoUniformlyOn_shifted_recovered_jets hδ hRate length hLength
        (fun n ↦ (a n).1) (fun n ↦ (a n).2.val) (fun n ↦ (a n).2.property)).1
          x S hS hSub k
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with n hn z hz
      rw [dist_comm]
      exact hn z hz
    exact hUniform.mono fun ℓ hℓ C g hg ↦ hℓ ⟨C, g, hg⟩
  · intro x S hS hSub k ε hε
    have hUniform : ∀ᶠ ℓ : ℝ in atTop, ∀ a : A ℓ, ∀ z ∈ S,
        dist (iteratedFDerivWithin ℝ k
          (fun w : Point ↦ extChartAt I₃ x (stripMap a.2.val.map (w.1 + ℓ,w.2)))
          Floer.closedStrip z)
          (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ stripMap R.representative.map)
            Floer.closedStrip z) < ε := by
      apply eventually_forall_atTop_of_sequences
      intro length hLength a
      have h := (I.tendstoUniformlyOn_shifted_recovered_jets hδ hRate length hLength
        (fun n ↦ (a n).1) (fun n ↦ (a n).2.val) (fun n ↦ (a n).2.property)).2
          x S hS hSub k
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with n hn z hz
      rw [dist_comm]
      exact hn z hz
    exact hUniform.mono fun ℓ hℓ C g hg ↦ hℓ ⟨C, g, hg⟩

/-- The uniform estimate applies to every cofinal indexing filter, including
the continuous neck parameter, without a continuous selection hypothesis. -/
theorem TrineHeightGluingInverseFamily.tendstoUniformlyOn_shifted_recovered_jets_filter
    (hδ : 0 ≤ δ) {rate K ρ : ℝ} (hRate : 0 < rate)
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (C : ∀ i, Correction rate K ρ (length i))
    (g : ι → Strip D input output) (hg : ∀ i, (g i).map = (C i).physicalMap) :
    (∀ x (S : Set Point), IsCompact S →
      S ⊆ Floer.closedStrip ∩ (stripMap L.representative.map) ⁻¹'
        (extChartAt I₃ x).source → ∀ k,
      TendstoUniformlyOn
        (fun i ↦ iteratedFDerivWithin ℝ k
          (fun z : Point ↦ extChartAt I₃ x (stripMap (g i).map (z.1 - length i,z.2)))
          Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ stripMap L.representative.map)
          Floer.closedStrip) p S) ∧
    (∀ x (S : Set Point), IsCompact S →
      S ⊆ Floer.closedStrip ∩ (stripMap R.representative.map) ⁻¹'
        (extChartAt I₃ x).source → ∀ k,
      TendstoUniformlyOn
        (fun i ↦ iteratedFDerivWithin ℝ k
          (fun z : Point ↦ extChartAt I₃ x (stripMap (g i).map (z.1 + length i,z.2)))
          Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ stripMap R.representative.map)
          Floer.closedStrip) p S) := by
  have hUniform := I.eventually_shifted_recovered_jets hδ (K := K) (ρ := ρ) hRate
  constructor
  · intro x S hS hSub k
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [hLength.eventually (hUniform.1 x S hS hSub k ε hε)] with i hi z hz
    rw [dist_comm]
    exact hi (C i) (g i) (hg i) z hz
  · intro x S hS hSub k
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [hLength.eventually (hUniform.2 x S hS hSub k ε hε)] with i hi z hz
    rw [dist_comm]
    exact hi (C i) (g i) (hg i) z hz

end JainFirst.Pairwise.TrineAmbient
