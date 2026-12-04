module

public import JainFirst.Pairwise.TrineHeightGluingConvergence
public import JainFirst.Pairwise.TrineGluingCompactSmooth
import all JainFirst.StripCompactnessRescaling

/-!
# Original-strip value convergence of exact gluing recoveries

The closed-window estimates of the actual completed physical maps give
locally uniform convergence of the two prescribed translated native
strip sequences. The recovery equality is literal on the full compact
square; the original datum, representatives, ends and weight are retained.
No subsequence or choice coherent in neck length is needed.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "time" b => (ite (b = true) (1 : ℝ) 0)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
  (ψ : Chart) (B : Bool → Submodule ℝ Fibre)
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "Correction" rate:max K:max ρ:max ℓ:max => TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ


private theorem gluingCompact_locallyUniformOn_of_compact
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

variable {L R ψ B}

/-- Every sequence of exact native recoveries of the retained packets
converges on both translated closed strips to the original component
maps. The two prescribed shifts and the complete original strip maps
are used literally. -/
theorem TrineHeightGluingInverseFamily.tendstoLocallyUniformlyOn_shifted_recovered_strips
    (hδ : 0 ≤ δ) {rate K ρ : ℝ} (hRate : 0 < rate)
    (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop)
    (C : ∀ n, Correction rate K ρ (length n))
    (g : ℕ → Strip D input output) (hg : ∀ n, (g n).map = (C n).physicalMap) :
    TendstoLocallyUniformlyOn
      (fun n ↦ ((g n).longitudinalShift (-(length n))).complexMap)
      L.representative.complexMap atTop complexStrip ∧
    TendstoLocallyUniformlyOn
      (fun n ↦ ((g n).longitudinalShift (length n)).complexMap)
      R.representative.complexMap atTop complexStrip := by
  have hLeft : TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap (C n).physicalMap (z - (length n,0)))
      (stripMap L.representative.map) atTop Floer.closedStrip := by
    apply gluingCompact_locallyUniformOn_of_compact
    intro S hS hSub
    exact (I.tendstoUniformlyOn_compact_shifted_physicalMaps hδ hRate length hLength C hS hSub).1
  have hRight : TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap (C n).physicalMap (z + (length n,0)))
      (stripMap R.representative.map) atTop Floer.closedStrip := by
    apply gluingCompact_locallyUniformOn_of_compact
    intro S hS hSub
    exact (I.tendstoUniformlyOn_compact_shifted_physicalMaps hδ hRate length hLength C hS hSub).2
  let e := Complex.equivRealProdCLM
  have hMaps : MapsTo e complexStrip Floer.closedStrip := fun _ hz ↦ hz
  constructor
  · have hc := hLeft.comp e hMaps e.continuous.continuousOn
    change TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap (C n).physicalMap (e z - (length n,0)))
      L.representative.complexMap atTop complexStrip at hc
    apply hc.congr
    intro n z _hz
    rw [Strip.complexMap, Function.comp_apply, Strip.longitudinalShift_map,
      stripMap_compactStripShift, hg n]
    ext <;> simp [e, sub_eq_add_neg]
  · have hc := hRight.comp e hMaps e.continuous.continuousOn
    change TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap (C n).physicalMap (e z + (length n,0)))
      R.representative.complexMap atTop complexStrip at hc
    apply hc.congr
    intro n z _hz
    rw [Strip.complexMap, Function.comp_apply, Strip.longitudinalShift_map,
      stripMap_compactStripShift, hg n]
    ext <;> simp [e]

end JainFirst.Pairwise.TrineAmbient
