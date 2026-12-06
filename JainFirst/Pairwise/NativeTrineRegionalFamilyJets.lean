module

public import JainFirst.Pairwise.NativeTrineRegionalFamilyValues
public import JainFirst.Pairwise.NativeTrineRegionalZeroRecovery
public import JainFirst.Pairwise.TrineGluingCompactConvergence
import all JainFirst.StripCompactnessRescaling

/-!
# All physical chart jets of the supplied regional-zero recoveries

The native strips are constructed from their original regional zeros.
Uniform physical convergence gives locally uniform convergence of their
two prescribed translates. The fixed-equation closed-strip elliptic
bootstrap then supplies every physical derivative along the whole sequence.
The norm envelope is arbitrary and need only tend to zero.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis StripCompactness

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

private theorem regionalZero_locallyUniformOn_of_compact
    {ι : Type*} {p : Filter ι} {f : ι → Point → P} {v : Point → P}
    (h : ∀ S : Set Point, IsCompact S → S ⊆ Floer.closedStrip →
      TendstoUniformlyOn f v p S) :
    TendstoLocallyUniformlyOn f v p Floer.closedStrip := by
  apply Metric.tendstoLocallyUniformlyOn_iff.2
  intro ε hε z hz
  let S := Floer.closedStrip ∩ closedBall z 1
  have hClosed : IsClosed Floer.closedStrip := isClosed_Icc.preimage continuous_snd
  have hCompact : IsCompact S := (isCompact_closedBall z 1).of_isClosed_subset
    (hClosed.inter isClosed_closedBall) inter_subset_right
  have hS : S ∈ 𝓝[Floer.closedStrip] z :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (closedBall_mem_nhds z zero_lt_one))
  exact ⟨S, hS, (Metric.tendstoUniformlyOn_iff.1 (h S hCompact inter_subset_left)) ε hε⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "Regional" ℓ:max => TrineRegionalZeroData L R ψ B I ℓ

/-- The literal native strips of an arbitrary small regional-zero
sequence have the original two limits, with the original full maps. -/
theorem TrineHeightGluingInverseFamily.tendstoLocallyUniformlyOn_shifted_regionalZero_strips
    (hδ : 0 < δ) {bound : ℝ → ℝ} (hBound : Tendsto bound atTop (𝓝 0))
    (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop)
    (C : ∀ n, Regional (length n)) (hNorm : ∀ n, ‖(C n).correction‖ ≤ bound (length n)) :
    TendstoLocallyUniformlyOn
      (fun n ↦ (((C n).nativeStrip hδ).longitudinalShift (-(length n))).complexMap)
      L.representative.complexMap atTop complexStrip ∧
    TendstoLocallyUniformlyOn
      (fun n ↦ (((C n).nativeStrip hδ).longitudinalShift (length n)).complexMap)
      R.representative.complexMap atTop complexStrip := by
  have hLeft : TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap (C n).physicalMap (z - (length n, 0)))
      (stripMap L.representative.map) atTop Floer.closedStrip := by
    apply regionalZero_locallyUniformOn_of_compact
    intro S hS hSub
    exact (I.tendstoUniformlyOn_compact_shifted_regionalZero_maps
      hδ.le hBound length hLength C hNorm hS hSub).1
  have hRight : TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap (C n).physicalMap (z + (length n, 0)))
      (stripMap R.representative.map) atTop Floer.closedStrip := by
    apply regionalZero_locallyUniformOn_of_compact
    intro S hS hSub
    exact (I.tendstoUniformlyOn_compact_shifted_regionalZero_maps
      hδ.le hBound length hLength C hNorm hS hSub).2
  let e := Complex.equivRealProdCLM
  have hMaps : MapsTo e complexStrip Floer.closedStrip := fun _ hz ↦ hz
  constructor
  · have hc := hLeft.comp e hMaps e.continuous.continuousOn
    change TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap (C n).physicalMap (e z - (length n, 0)))
      L.representative.complexMap atTop complexStrip at hc
    apply hc.congr
    intro n z _hz
    rw [Strip.complexMap, Function.comp_apply, Strip.longitudinalShift_map,
      stripMap_compactStripShift, TrineRegionalZeroData.nativeStrip_map]
    ext <;> simp [e, sub_eq_add_neg]
  · have hc := hRight.comp e hMaps e.continuous.continuousOn
    change TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap (C n).physicalMap (e z + (length n, 0)))
      R.representative.complexMap atTop complexStrip at hc
    apply hc.congr
    intro n z _hz
    rw [Strip.complexMap, Function.comp_apply, Strip.longitudinalShift_map,
      stripMap_compactStripShift, TrineRegionalZeroData.nativeStrip_map]
    ext <;> simp [e]

/-- All physical chart derivatives converge on compact closed-strip
windows for the same sequence of zeros, without a new recovery or a
subsequence. This concerns spatial derivatives, not neck derivatives. -/
theorem TrineHeightGluingInverseFamily.tendstoUniformlyOn_shifted_regionalZero_jets
    (hδ : 0 < δ) {bound : ℝ → ℝ} (hBound : Tendsto bound atTop (𝓝 0))
    (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop)
    (C : ∀ n, Regional (length n)) (hNorm : ∀ n, ‖(C n).correction‖ ≤ bound (length n)) :
    (∀ x (S : Set Point), IsCompact S →
      S ⊆ Floer.closedStrip ∩ (stripMap L.representative.map) ⁻¹'
        (extChartAt I₃ x).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k
          (fun z : Point ↦ extChartAt I₃ x (stripMap (C n).physicalMap (z.1 - length n, z.2)))
          Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ stripMap L.representative.map)
          Floer.closedStrip) atTop S) ∧
    (∀ x (S : Set Point), IsCompact S →
      S ⊆ Floer.closedStrip ∩ (stripMap R.representative.map) ⁻¹'
        (extChartAt I₃ x).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k
          (fun z : Point ↦ extChartAt I₃ x (stripMap (C n).physicalMap (z.1 + length n, z.2)))
          Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ stripMap R.representative.map)
          Floer.closedStrip) atTop S) := by
  obtain ⟨hLeft, hRight⟩ :=
    I.tendstoLocallyUniformlyOn_shifted_regionalZero_strips hδ hBound length hLength C hNorm
  have hL := (trineGluingCompact_smooth_convergence
    (fun n ↦ ((C n).nativeStrip hδ).longitudinalShift (-(length n))) L.representative hLeft).2
  have hR := (trineGluingCompact_smooth_convergence
    (fun n ↦ ((C n).nativeStrip hδ).longitudinalShift (length n)) R.representative hRight).2
  constructor
  · intro x S hS hSub k
    simpa only [Function.comp_def, Strip.longitudinalShift_map,
      stripMap_compactStripShift, TrineRegionalZeroData.nativeStrip_map, sub_eq_add_neg]
      using hL x S hS hSub k
  · intro x S hS hSub k
    simpa only [Function.comp_def, Strip.longitudinalShift_map,
      stripMap_compactStripShift, TrineRegionalZeroData.nativeStrip_map]
      using hR x S hS hSub k

end JainFirst.Pairwise.TrineAmbient
