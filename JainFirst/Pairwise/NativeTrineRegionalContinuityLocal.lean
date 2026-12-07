module

public import JainFirst.Pairwise.NativeTrineRegionalContinuityFamily

/-!
# Physical continuity from the actual local coordinate neighborhoods

A coherent-zero producer may establish continuous fixed-source coordinates
only on a smaller open neighborhood of each base neck.  Those neighborhoods
are sufficient for continuity of the same original full-square physical maps.
Only the parameter domain is restricted: source gauges, packets, offsets,
corrections and the original source weight remain unchanged.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) P Fibre ∞
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  {I : TrineHeightGluingInverseFamily L R ψ B}

/-- Continuity of the supplied corrections on some actual open neighborhood
of every base neck, inside its SAME original source-gauge neighborhood,
gives continuity of the SAME full compactified physical maps on the ray.
No continuity on the entire gauge neighborhood is assumed. -/
theorem TrineHeightGluingSplicedSourceData.continuous_regionalZero_physicalMap_on_ray_of_local_coordinates
    (S : TrineHeightGluingSplicedSourceData I) (hδ : 0 ≤ δ)
    {N : ℝ} (hN : S.neck ≤ N)
    (C : ∀ a : Ici N, TrineRegionalZeroData L R ψ B I (a : ℝ))
    (hCoordinates : ∀ a : Ici N, ∃ U : Set (Ici N),
      ∃ hU : U ⊆ S.regionalSourceNeighborhood hN a,
        IsOpen U ∧ a ∈ U ∧
          Continuous (fun b : U ↦
            S.regionalSourceCoordinates hδ hN C a ⟨b.val, hU b.property⟩)) :
    Continuous (fun a : Ici N ↦ (C a).physicalMap) := by
  apply continuous_iff_continuousAt.2
  intro a
  obtain ⟨U, hU, hOpen, ha, hLocalCoordinates⟩ := hCoordinates a
  let includeU : U → S.regionalSourceNeighborhood hN a :=
    fun b ↦ ⟨b.val, hU b.property⟩
  have hInclude : Continuous includeU := continuous_subtype_val.subtype_mk _
  let parameter : U → (S.gauges (S.regionalRayInclusion hN a)).neighborhood :=
    S.regionalSourceParameter hN a ∘ includeU
  have hParameter : Continuous parameter :=
    (S.continuous_regionalSourceParameter hN a).comp hInclude
  have hLocal : Continuous (fun b : U ↦ (C b.val).physicalMap) :=
    S.continuous_regionalZero_physicalMap hδ (S.regionalRayInclusion hN a)
      (C a).tube_data parameter hParameter (fun b ↦ C b.val) hLocalCoordinates
  have hOn : ContinuousOn (fun b : Ici N ↦ (C b).physicalMap) U :=
    continuousOn_iff_continuous_domRestrict.2 hLocal
  exact hOn.continuousAt (hOpen.mem_nhds ha)

end JainFirst.Pairwise.TrineAmbient
