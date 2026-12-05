module

public import JainFirst.Pairwise.NativeTrineCorrectionRecovery
public import JainFirst.Pairwise.TrineGluingCompactUniform
public import JainFirst.Pairwise.TrineGluingCompactBroken

/-!
# Physical jet and broken convergence of the actual corrections

The new native constructor discharges the recovery hypotheses of compact
elliptic convergence. The resulting estimates concern the literal retained
physical maps, uniformly over all packets at each neck. Along every cofinal
filter they converge with all spatial derivatives on compact closed-strip
windows, including both boundaries. For sequences the constructed native
strips satisfy the existing strip-level broken convergence relation.

This does not assert neck-parameter differentiability or a gluing collar.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => ℝ × ℝ
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) TrineProduct Fibre ∞
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}

/-- All physical spatial jets converge uniformly over every retained
correction choice. Native recovery is a construction in the proof. -/
theorem TrineHeightGluingInverseFamily.eventually_shifted_correction_jets
    (I : TrineHeightGluingInverseFamily L R ψ B)
    (hδ : 0 < δ) {rate K ρ : ℝ} (hRate : 0 < rate) :
    (∀ x (S : Set Point), IsCompact S →
      S ⊆ Floer.closedStrip ∩ (stripMap L.representative.map) ⁻¹'
        (extChartAt I₃ x).source → ∀ k (ε : ℝ), 0 < ε →
      ∀ᶠ ℓ : ℝ in atTop,
        ∀ C : TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ, ∀ z ∈ S,
          dist (iteratedFDerivWithin ℝ k
            (fun w : Point ↦ extChartAt I₃ x (stripMap C.physicalMap (w.1 - ℓ,w.2)))
            Floer.closedStrip z)
            (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ stripMap L.representative.map)
              Floer.closedStrip z) < ε) ∧
    (∀ x (S : Set Point), IsCompact S →
      S ⊆ Floer.closedStrip ∩ (stripMap R.representative.map) ⁻¹'
        (extChartAt I₃ x).source → ∀ k (ε : ℝ), 0 < ε →
      ∀ᶠ ℓ : ℝ in atTop,
        ∀ C : TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ, ∀ z ∈ S,
          dist (iteratedFDerivWithin ℝ k
            (fun w : Point ↦ extChartAt I₃ x (stripMap C.physicalMap (w.1 + ℓ,w.2)))
            Floer.closedStrip z)
            (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ stripMap R.representative.map)
              Floer.closedStrip z) < ε) := by
  obtain ⟨hLeft, hRight⟩ := I.eventually_shifted_recovered_jets hδ.le
    (K := K) (ρ := ρ) hRate
  constructor
  · intro x S hS hSub k ε hε
    filter_upwards [hLeft x S hS hSub k ε hε] with ℓ hℓ C
    exact hℓ C (C.nativeStrip hδ) rfl
  · intro x S hS hSub k ε hε
    filter_upwards [hRight x S hS hSub k ε hε] with ℓ hℓ C
    exact hℓ C (C.nativeStrip hδ) rfl

/-- The same literal physical corrections converge with every spatial
jet on compact closed-strip windows along any cofinal indexing filter. -/
theorem TrineHeightGluingInverseFamily.tendstoUniformlyOn_shifted_correction_jets_filter
    (I : TrineHeightGluingInverseFamily L R ψ B)
    (hδ : 0 < δ) {rate K ρ : ℝ} (hRate : 0 < rate)
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (C : ∀ i, TrineHeightGluingCorrectionData L R ψ B I rate K ρ (length i)) :
    (∀ x (S : Set Point), IsCompact S →
      S ⊆ Floer.closedStrip ∩ (stripMap L.representative.map) ⁻¹'
        (extChartAt I₃ x).source → ∀ k,
      TendstoUniformlyOn
        (fun i ↦ iteratedFDerivWithin ℝ k
          (fun z : Point ↦ extChartAt I₃ x (stripMap (C i).physicalMap (z.1 - length i,z.2)))
          Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ stripMap L.representative.map)
          Floer.closedStrip) p S) ∧
    (∀ x (S : Set Point), IsCompact S →
      S ⊆ Floer.closedStrip ∩ (stripMap R.representative.map) ⁻¹'
        (extChartAt I₃ x).source → ∀ k,
      TendstoUniformlyOn
        (fun i ↦ iteratedFDerivWithin ℝ k
          (fun z : Point ↦ extChartAt I₃ x (stripMap (C i).physicalMap (z.1 + length i,z.2)))
          Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ stripMap R.representative.map)
          Floer.closedStrip) p S) := by
  exact I.tendstoUniformlyOn_shifted_recovered_jets_filter hδ.le hRate length hLength C
    (fun i ↦ (C i).nativeStrip hδ) (fun _ ↦ rfl)

/-- Native strips actually recovered from the retained corrections
converge to the original two-strip breaking, with its exact energy clause. -/
theorem TrineHeightIsolatedPairSplice.stripBrokenConverges_nativeCorrections
    (S : TrineHeightIsolatedPairSplice L R)
    (I : TrineHeightGluingInverseFamily L R S.chart S.planes)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t y, D.hamiltonian (t, y) = firstSphereHeightHamiltonian ε y)
    (hδ : 0 < δ) {rate K ρ : ℝ} (hRate : 0 < rate)
    (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop)
    (C : ∀ n, TrineHeightGluingCorrectionData L R S.chart S.planes I rate K ρ (length n)) :
    Unconditional.Gluing.StripBrokenConverges D
      (fun n ↦ (C n).nativeStrip hδ) L.representative R.representative :=
  S.stripBrokenConverges_exact_recoveries I ε hε hπ hH hδ.le hRate length hLength C
    (fun n ↦ (C n).nativeStrip hδ) (fun _ ↦ rfl)

end JainFirst.Pairwise.TrineAmbient
