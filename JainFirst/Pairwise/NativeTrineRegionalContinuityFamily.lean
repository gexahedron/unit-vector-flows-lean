module

public import JainFirst.Pairwise.NativeTrineRegionalContinuity
public import JainFirst.Native.StripShiftQuotientTopology

/-!
# Continuity on a later ray of the same original regional-zero family

The original source gauges restrict to each neighborhood in any later neck
ray. A supplied family whose coordinates are continuous in those SAME fixed
sources has continuous literal physical maps on the full compactified square.
At each base neck the fixed value reader is taken from that very family's
original packet. No new zero, packet selection, source gauge or radius is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) P Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  {I : TrineHeightGluingInverseFamily L R ψ B}

local notation "Planes" => chordSplicedPlanes D hσ ψ L.component.tube R.component.tube
  I.left_alignment I.right_alignment B

/-- Restriction to a later ray changes only the allowed necks. -/
def TrineHeightGluingSplicedSourceData.regionalRayInclusion
    (S : TrineHeightGluingSplicedSourceData I) {N : ℝ} (hN : S.neck ≤ N) :
    Ici N → Ici S.neck :=
  fun a ↦ ⟨a.val, hN.trans a.property⟩

theorem TrineHeightGluingSplicedSourceData.continuous_regionalRayInclusion
    (S : TrineHeightGluingSplicedSourceData I) {N : ℝ} (hN : S.neck ≤ N) :
    Continuous (S.regionalRayInclusion hN) :=
  continuous_subtype_val.subtype_mk _

/-- The literal original gauge neighborhood pulled back to the later ray. -/
def TrineHeightGluingSplicedSourceData.regionalSourceNeighborhood
    (S : TrineHeightGluingSplicedSourceData I) {N : ℝ} (hN : S.neck ≤ N)
    (a : Ici N) : Set (Ici N) :=
  S.regionalRayInclusion hN ⁻¹' (S.gauges (S.regionalRayInclusion hN a)).neighborhood

theorem TrineHeightGluingSplicedSourceData.isOpen_regionalSourceNeighborhood
    (S : TrineHeightGluingSplicedSourceData I) {N : ℝ} (hN : S.neck ≤ N)
    (a : Ici N) : IsOpen (S.regionalSourceNeighborhood hN a) :=
  (S.gauges (S.regionalRayInclusion hN a)).isOpen_neighborhood.preimage
    (S.continuous_regionalRayInclusion hN)

theorem TrineHeightGluingSplicedSourceData.mem_regionalSourceNeighborhood
    (S : TrineHeightGluingSplicedSourceData I) {N : ℝ} (hN : S.neck ≤ N)
    (a : Ici N) : a ∈ S.regionalSourceNeighborhood hN a :=
  (S.gauges (S.regionalRayInclusion hN a)).base_mem

/-- Read the same neck in its original gauge neighborhood, retaining the
original source identification rather than choosing a new one on the ray. -/
def TrineHeightGluingSplicedSourceData.regionalSourceParameter
    (S : TrineHeightGluingSplicedSourceData I) {N : ℝ} (hN : S.neck ≤ N)
    (a : Ici N) :
    (S.regionalSourceNeighborhood hN a) →
      (S.gauges (S.regionalRayInclusion hN a)).neighborhood :=
  fun b ↦ ⟨S.regionalRayInclusion hN b.val, b.property⟩

theorem TrineHeightGluingSplicedSourceData.continuous_regionalSourceParameter
    (S : TrineHeightGluingSplicedSourceData I) {N : ℝ} (hN : S.neck ≤ N)
    (a : Ici N) : Continuous (S.regionalSourceParameter hN a) :=
  ((S.continuous_regionalRayInclusion hN).comp continuous_subtype_val).subtype_mk _

/-- The actual correction of the supplied original zero, read by the inverse
of the SAME original source equivalence at the given base neck. -/
def TrineHeightGluingSplicedSourceData.regionalSourceCoordinates
    (S : TrineHeightGluingSplicedSourceData I) (hδ : 0 ≤ δ)
    {N : ℝ} (hN : S.neck ≤ N)
    (C : ∀ a : Ici N, TrineRegionalZeroData L R ψ B I (a : ℝ))
    (a : Ici N) :
    (S.regionalSourceNeighborhood hN a) → StripW1p δ (Planes (a : ℝ)) 4 :=
  fun b ↦ (S.sourceEquiv hδ (S.regionalRayInclusion hN a)
    (S.regionalSourceParameter hN a b)).symm (C b.val).correction

/-- Local continuity of the original fixed-source coordinates gives continuity
of the supplied family's literal physical maps on the entire later neck ray.
The base packet in the readout proof is the SAME packet of `C a`. -/
theorem TrineHeightGluingSplicedSourceData.continuous_regionalZero_physicalMap_on_ray
    (S : TrineHeightGluingSplicedSourceData I) (hδ : 0 ≤ δ)
    {N : ℝ} (hN : S.neck ≤ N)
    (C : ∀ a : Ici N, TrineRegionalZeroData L R ψ B I (a : ℝ))
    (hCoordinates : ∀ a : Ici N, Continuous (S.regionalSourceCoordinates hδ hN C a)) :
    Continuous (fun a : Ici N ↦ (C a).physicalMap) := by
  apply continuous_iff_continuousAt.2
  intro a
  have hLocal : Continuous (fun b : S.regionalSourceNeighborhood hN a ↦
      (C b.val).physicalMap) :=
    S.continuous_regionalZero_physicalMap hδ (S.regionalRayInclusion hN a)
      (C a).tube_data (S.regionalSourceParameter hN a)
      (S.continuous_regionalSourceParameter hN a) (fun b ↦ C b.val) (hCoordinates a)
  have hOn : ContinuousOn (fun b : Ici N ↦ (C b).physicalMap)
      (S.regionalSourceNeighborhood hN a) :=
    continuousOn_iff_continuous_domRestrict.2 hLocal
  exact hOn.continuousAt ((S.isOpen_regionalSourceNeighborhood hN a).mem_nhds
    (S.mem_regionalSourceNeighborhood hN a))

/-- The native recoveries of those exact supplied zeros have the same
continuous compactified maps, original full ends and positive weight. -/
theorem TrineHeightGluingSplicedSourceData.continuous_regionalZero_nativeStrip_map_on_ray
    (S : TrineHeightGluingSplicedSourceData I) (hδ : 0 < δ)
    {N : ℝ} (hN : S.neck ≤ N)
    (C : ∀ a : Ici N, TrineRegionalZeroData L R ψ B I (a : ℝ))
    (hCoordinates : ∀ a : Ici N, Continuous (S.regionalSourceCoordinates hδ.le hN C a)) :
    Continuous (fun a : Ici N ↦ ((C a).nativeStrip hδ).map) :=
  S.continuous_regionalZero_physicalMap_on_ray hδ.le hN C hCoordinates

/-- Any supplied native recoveries with these same literal maps inherit the
same continuity, with no equality between independently selected corrections. -/
theorem TrineHeightGluingSplicedSourceData.continuous_regionalZero_recovery_map_on_ray
    (S : TrineHeightGluingSplicedSourceData I) (hδ : 0 ≤ δ)
    {N : ℝ} (hN : S.neck ≤ N)
    (C : ∀ a : Ici N, TrineRegionalZeroData L R ψ B I (a : ℝ))
    (hCoordinates : ∀ a : Ici N, Continuous (S.regionalSourceCoordinates hδ hN C a))
    (g : Ici N → Strip D input output)
    (hg : ∀ a : Ici N, (g a).map = (C a).physicalMap) :
    Continuous (fun a : Ici N ↦ (g a).map) :=
  (S.continuous_regionalZero_physicalMap_on_ray hδ hN C hCoordinates).congr
    (fun a ↦ (hg a).symm)

/-- The topology of the original native strip is induced by its entire
compactified map, so the SAME supplied native recovery is continuous. -/
theorem TrineHeightGluingSplicedSourceData.continuous_regionalZero_recovery_on_ray
    (S : TrineHeightGluingSplicedSourceData I) (hδ : 0 ≤ δ)
    {N : ℝ} (hN : S.neck ≤ N)
    (C : ∀ a : Ici N, TrineRegionalZeroData L R ψ B I (a : ℝ))
    (hCoordinates : ∀ a : Ici N, Continuous (S.regionalSourceCoordinates hδ hN C a))
    (g : Ici N → Strip D input output)
    (hg : ∀ a : Ici N, (g a).map = (C a).physicalMap) :
    Continuous g := by
  apply continuous_induced_rng.2
  exact S.continuous_regionalZero_recovery_map_on_ray hδ hN C hCoordinates g hg

/-- The SAME supplied nonstationary recoveries give a continuous family in
the original native translation quotient. The datum, full ends, maps and
nonstationarity witnesses are retained; no slice or quotient chart is needed. -/
theorem TrineHeightGluingSplicedSourceData.continuous_regionalZero_quotient_on_ray
    (S : TrineHeightGluingSplicedSourceData I) (hδ : 0 ≤ δ)
    {N : ℝ} (hN : S.neck ≤ N)
    (C : ∀ a : Ici N, TrineRegionalZeroData L R ψ B I (a : ℝ))
    (hCoordinates : ∀ a : Ici N, Continuous (S.regionalSourceCoordinates hδ hN C a))
    (g : Ici N → Strip D input output)
    (hg : ∀ a : Ici N, (g a).map = (C a).physicalMap)
    (hNS : ∀ a : Ici N, (g a).Nonstationary) :
    Continuous (fun a : Ici N ↦ stripPoint D input output ⟨g a, hNS a⟩) := by
  have hRecovery := S.continuous_regionalZero_recovery_on_ray hδ hN C hCoordinates g hg
  exact (isQuotientMap_stripPoint D input output).continuous.comp
    (hRecovery.subtype_mk hNS)

end JainFirst.Pairwise.TrineAmbient
