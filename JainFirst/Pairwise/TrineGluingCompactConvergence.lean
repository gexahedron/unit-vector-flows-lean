module

public import JainFirst.Pairwise.TrineGluingCompactNativeValues
public import JainFirst.Floer.NativeStripC0Gradient

/-!
# Every physical derivative of the retained native gluing maps

Locally uniform convergence of fixed-equation native strips excludes
interior and boundary derivative blow-up. The resulting compact gradient
bounds feed the closed-strip elliptic bootstrap, so all physical chart
jets converge on the original sequence. Applying this to any exact native
recoveries of the retained correction packets proves both prescribed
component limits, without passing to a subsequence or selecting new maps.

The recovery strips remain explicit inputs: this module proves their
convergence and does not construct recovery, quotient coverage or collars.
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

local instance : IsManifold (trineArcBrane false).model ∞ (trineArcBrane false).carrier :=
  trineArcBrane_isManifold false
local instance : IsManifold (trineArcBrane true).model ∞ (trineArcBrane true).carrier :=
  trineArcBrane_isManifold true
local instance : (trineArcBrane false).model.Boundaryless := trineArcBrane_boundaryless false
local instance : (trineArcBrane true).model.Boundaryless := trineArcBrane_boundaryless true
local instance : CompactSpace (trineArcBrane false).carrier := trineArcBrane_compactSpace false
local instance : CompactSpace (trineArcBrane true).carrier := trineArcBrane_compactSpace true

/-- For the original trine datum, closed-strip value convergence already
implies convergence of every physical chart jet. Compact gradient bounds
are derived from the native equation and fixed compact Lagrangian traces. -/
theorem trineGluingCompact_smooth_convergence
    {D : StripData trineProductForm}
    {input output input' output' : HamiltonianChord D globalTrine globalEquators}
    (u : ℕ → Strip D input output) (v : Strip D input' output')
    (hPhysical : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap)
      v.complexMap atTop complexStrip) :
    TendstoLocallyUniformlyOn (fun n ↦ stripMap (u n).map) (stripMap v.map)
      atTop Floer.closedStrip ∧
      ∀ x (K : Set Point), IsCompact K →
        K ⊆ Floer.closedStrip ∩ (stripMap v.map) ⁻¹' (extChartAt I₃ x).source → ∀ k,
        TendstoUniformlyOn
          (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ stripMap (u n).map)
            Floer.closedStrip)
          (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ stripMap v.map) Floer.closedStrip)
          atTop K := by
  let w (n : ℕ) := chordFlowStraightenedStrip isSymplectic_trineProductForm (u n)
  let w₀ := chordFlowStraightenedStrip isSymplectic_trineProductForm v
  have hL₀ : globalTrine = range (trineArcBrane false).embedding :=
    (trineArcBrane_support false).symm
  have hL₁ : chordFlow D 0 1 ⁻¹' globalEquators =
      range (chordFlow D 1 0 ∘ (trineArcBrane true).embedding) := by
    have hSupport : range (trineArcBrane true).embedding = globalEquators :=
      trineArcBrane_support true
    rw [chordFlowReverse_range D isSymplectic_trineProductForm, hSupport]
  have hValue := trineGluingCompact_straightened_convergence u v hPhysical
  have hGradient := nativeStrip_compact_gradient_bound_of_locallyUniformly
    isSymplectic_trineProductForm (Isometry.of_dist_eq trineSpatialInclusion_dist)
    (contMDiff_trineSpatialInclusion.isImmersion_of_injective_mfderiv
      (by simp) trineSpatialInclusion_derivative_injective)
    (trineArcBrane_lagrangian false)
    (chordFlowReverse_lagrangianEmbedding D isSymplectic_trineProductForm
      (trineArcBrane_lagrangian true) 1) hL₀ hL₁
    w (fun _ _ ↦ rfl) w₀.complexMap w₀.complexMap_smooth.continuousOn hValue
  exact trineGluingCompact_smooth_convergence_of_gradient u v hPhysical hGradient

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
  (ψ : Chart) (B : Bool → Submodule ℝ Fibre)
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "Correction" rate:max K:max ρ:max ℓ:max => TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ



variable {L R ψ B}

/-- Every physical derivative of every sequence of exact native gluing
recoveries converges on closed-strip chart windows after the two original
translations. All correction choices and full native maps stay fixed. -/
theorem TrineHeightGluingInverseFamily.tendstoUniformlyOn_shifted_recovered_jets
    (hδ : 0 ≤ δ) {rate K ρ : ℝ} (hRate : 0 < rate)
    (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop)
    (C : ∀ n, Correction rate K ρ (length n))
    (g : ℕ → Strip D input output) (hg : ∀ n, (g n).map = (C n).physicalMap) :
    (∀ x (S : Set Point), IsCompact S →
      S ⊆ Floer.closedStrip ∩ (stripMap L.representative.map) ⁻¹'
        (extChartAt I₃ x).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k
          (fun z : Point ↦ extChartAt I₃ x (stripMap (g n).map (z.1 - length n,z.2)))
          Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ stripMap L.representative.map)
          Floer.closedStrip) atTop S) ∧
    (∀ x (S : Set Point), IsCompact S →
      S ⊆ Floer.closedStrip ∩ (stripMap R.representative.map) ⁻¹'
        (extChartAt I₃ x).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k
          (fun z : Point ↦ extChartAt I₃ x (stripMap (g n).map (z.1 + length n,z.2)))
          Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ stripMap R.representative.map)
          Floer.closedStrip) atTop S) := by
  obtain ⟨hLeft, hRight⟩ := I.tendstoLocallyUniformlyOn_shifted_recovered_strips
    hδ hRate length hLength C g hg
  have hL := (trineGluingCompact_smooth_convergence
    (fun n ↦ (g n).longitudinalShift (-(length n))) L.representative hLeft).2
  have hR := (trineGluingCompact_smooth_convergence
    (fun n ↦ (g n).longitudinalShift (length n)) R.representative hRight).2
  constructor
  · intro x S hS hSub k
    simpa only [Function.comp_def, Strip.longitudinalShift_map,
      stripMap_compactStripShift, sub_eq_add_neg] using hL x S hS hSub k
  · intro x S hS hSub k
    simpa only [Function.comp_def, Strip.longitudinalShift_map,
      stripMap_compactStripShift] using hR x S hS hSub k

end JainFirst.Pairwise.TrineAmbient
