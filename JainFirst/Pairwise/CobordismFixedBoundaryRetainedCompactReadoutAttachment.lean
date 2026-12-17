module

public import JainFirst.Pairwise.CobordismFixedBoundaryRetainedCompactResidual

/-! Attach the compact comparison readout to the genuine original
completed incoming strip section. The original tube and state frame
remain inputs to the section, not another chart selected here. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold
open JainFirst.Floer JainFirst.Floer.V4

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable (D : Type) [Fintype D]
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Compact" => (Pair × (D → UnitSphere))
local notation "Edge" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IK" => (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 2) (𝓡 2)) (sphereProductModel D))
local notation "IE" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "V₂" => EuclideanSpace ℝ (Fin 2)
local notation "Vₖ" => ((V₂ × V₂) × (D → V₂))
local notation "Vₑ" => ((ℂ × (V₂ × V₂)) × (D → V₂))
local notation "Wₖ" => ((Vec3 × Vec3) × (D → Vec3))
local notation "Wₑ" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "iₖ" => cobordismFixedBoundary_compactProductInclusion D
local notation "iₑ" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "projC" => cobordismFixedBoundary_compactCentre D

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {j₀ : SmoothEmbedding I₀ ((ModelWithCorners.prod (𝓡 2) (𝓡 2)).prod (sphereProductModel D))
    ∞ N₀ ((UnitSphere × UnitSphere) × (D → UnitSphere))}
  {j₁ : SmoothEmbedding I₁ ((ModelWithCorners.prod (𝓡 2) (𝓡 2)).prod (sphereProductModel D))
    ∞ N₁ ((UnitSphere × UnitSphere) × (D → UnitSphere))}

variable {u : C(Square, CobordismFixedBoundaryAmbient (D → UnitSphere))}
variable {K : CobordismFixedBoundaryAmbientFrame
  (cobordismFixedBoundary_compactProductInclusion D) (cobordismFixedBoundary_compactCentre D u)}
variable {F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u}
variable (T : CobordismFixedBoundaryCompactTube
  (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁)
  (cobordismFixedBoundary_compactProductInclusion D) j₀ j₁
  (cobordismFixedBoundary_compactCentre D u) K.matrix)


variable {E₀ E₁ G₀ G₁ M₀ M₁ : Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [TopologicalSpace G₀] {J₀ : ModelWithCorners ℝ E₀ G₀}
  [TopologicalSpace G₁] {J₁ : ModelWithCorners ℝ E₁ G₁}
  [TopologicalSpace M₀] [ChartedSpace G₀ M₀]
  [TopologicalSpace M₁] [ChartedSpace G₁ M₁]
  {l₀ : SmoothEmbedding J₀
    ((𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel D))
    ∞ M₀ (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {l₁ : SmoothEmbedding J₁
    ((𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel D))
    ∞ M₁ (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {U : CobordismFixedBoundaryCompactTube (I₀ := J₀) (I₁ := J₁) (N₀ := M₀) (N₁ := M₁)
    (cobordismFixedBoundary_fullAmbientInclusion D) l₀ l₁ u F.matrix}
  {σ : SmoothTwoForm ((𝓘(ℝ, ℂ).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))} {A : StripData σ}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ
    ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (D → EuclideanSpace ℝ (Fin 2)))}
local instance retainedCompactAttachmentExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

namespace CobordismFixedBoundarySpatialSectionData

variable (C : CobordismFixedBoundarySpatialSectionData A U δ planes)
include C
local notation "J" => spatialAmbientStructure iₑ C.normalize A.complexStructure
local notation "Λ" => U.smoothReadout
local notation "ν" => (volume.restrict openStrip : Measure Point)

/-- On a same-plane-centre strip the unprojected lower-order derivative
of the retained weighted section is computed in the compact tube
comparison, with the original physical time and matrix. -/
theorem ambientZerothResidual_hasFDerivAt_of_retainedCompactReadout
    (c : ℂ) (hConst : ∀ q, (u q).1.1 = c)
    (hu : ContMDiffOn 𝓘(ℝ, Point) IE ∞ (stripMap u) closedStrip)
    (hA : ∀ q : Square, ∀ x : Vₑ,
      let w := K.matrix q (show Vₖ from (x.1.2,x.2))
      F.matrix q x = ((x.1.1,w.1),w.2))
    (z : Point) (hz : z ∈ openStrip) :
    HasFDerivAt (cobordismFixedBoundary_ambientZerothResidual Λ J (C.background z))
      (fderiv ℝ (tubeAmbientResidual (retainedCompactComparisonReadout D T c)
        (fun v ↦ J (z.2,v)) z (1,0) (0,1)) 0) 0 := by
  apply C.ambientZerothResidual_hasFDerivAt_of_matching_physical_tube hu z hz
    (retainedCompactComparisonReadout_firstJet D T c hu hA z hz).1
  · exact Eventually.of_forall (fun y ↦ (retainedCompactComparisonReadout_centre D T c hConst y).symm)
  · intro v
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hz] with y hy
    exact ((retainedCompactComparisonReadout_firstJet D T c hu hA y hy).2 v).symm

/-- Feed the retained compact comparison into the exact completed
symbol of the original weighted section. Only the matching physical
compact residual derivative and the principal action remain to supply. -/
theorem centreSymbol_ae_of_retainedCompactReadout
    {L₀ L₁ : Set Edge} {input output : HamiltonianChord A L₀ L₁}
    (w : Strip A input output) (hw : w.map = u)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (c : ℂ) (hConst : ∀ q, (u q).1.1 = c)
    (hA : ∀ q : Square, ∀ x : Vₑ,
      let v := K.matrix q (show Vₖ from (x.1.2,x.2))
      F.matrix q x = ((x.1.1,v.1),v.2))
    (P L : Point → Vₑ →L[ℝ] Vₑ)
    (hP : ∀ᵐ z ∂ν, ∀ v,
      J (cobordismFixedBoundary_timedValue Λ (C.background z,0))
        (fiberDerivative Λ ((C.background z).1,0) v) =
          fiberDerivative Λ ((C.background z).1,0) (P z v))
    (hL : ∀ᵐ z ∂ν,
      fderiv ℝ (tubeAmbientResidual (retainedCompactComparisonReadout D T c)
        (fun v ↦ J (z.2,v)) z (1,0) (0,1)) 0 =
        (fiberDerivative Λ ((C.background z).1,0)).comp (L z)) :
    ∀ᵐ z ∂ν, ∀ q : Vₑ × Vₑ × Vₑ,
      C.centreSymbol z q = q.2.1 + P z q.2.2 + L z q.1 := by
  refine C.centreSymbol_ae_of_strip w hw hZero P L hP ?_
  have hu : ContMDiffOn 𝓘(ℝ, Point) IE ∞ (stripMap u) closedStrip := hw ▸ w.smooth
  filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet,
    hL] with z hz hR
  exact hR ▸ C.ambientZerothResidual_hasFDerivAt_of_retainedCompactReadout D T c hConst hu hA z hz

section NativeEnd

open NativeCylindricalEdgeFirst
local notation "IF" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) IK)
local notation "Flat" => (ℂ × Compact)
local notation "planar" => (SmoothEmbedding.id (I := 𝓘(ℝ, ℂ)) (n := ∞) (M := ℂ))

omit C in
/-- The actual weighted section of the literal edge-first datum has
the transported compact zeroth derivative at a same-plane centre.
The ambient coordinate transport uses the original normalizer. -/
theorem ambientZerothResidual_hasFDerivAt_nativeCompact
    {Jₖ : SmoothAlmostComplexStructure IK Compact}
    (h₀ : (compactForm D).Compatible Jₖ) (Q : Fin 3 → StripData (compactForm D))
    {d : ℝ} (hd : 0 < d) (k : Fin 3) {c : ℂ}
    (hc : c ∈ nativeCylindricalEndNeighborhood d k)
    (C' : CobordismFixedBoundarySpatialSectionData (data D h₀ Q d) U δ planes)
    (hConst : ∀ q : Square, (u q).1.1 = c)
    (hu : ContMDiffOn 𝓘(ℝ, Point) IE ∞ (stripMap u) closedStrip)
    (hA : ∀ q : Square, ∀ x : Vₑ,
      let w := K.matrix q (show Vₖ from (x.1.2,x.2))
      F.matrix q x = ((x.1.1,w.1),w.2))
    (n : Wₖ → Compact) (nf : ℂ × Wₖ → Flat)
    {O : Set Wₖ} {Of : Set (ℂ × Wₖ)}
    (hO : IsOpen O) (hOf : IsOpen Of)
    (hn : ContMDiffOn 𝓘(ℝ, Wₖ) IK ∞ n O)
    (hnf : ContMDiffOn 𝓘(ℝ, ℂ × Wₖ) IF ∞ nf Of)
    (hdom : MapsTo iₖ univ O)
    (hdomf : MapsTo (cobordismFixedBoundary_prodAmbient planar iₖ) univ Of)
    (hleft : LeftInverse n iₖ) (hleftf : LeftInverse nf (cobordismFixedBoundary_prodAmbient planar iₖ))
    (z : Point) (hz : z ∈ openStrip)
    (M : Vₖ →L[ℝ] Wₖ)
    (hM : HasFDerivAt (tubeAmbientResidual (⇑iₖ ∘ retainedCompactPhysicalTube D T)
      (fun a ↦ spatialAmbientStructure iₖ n (Q k).complexStructure (z.2,a)) z (1,0) (0,1)) M 0)
    (hZero : tubeAmbientResidual (⇑iₖ ∘ retainedCompactPhysicalTube D T)
      (fun a ↦ spatialAmbientStructure iₖ n (Q k).complexStructure (z.2,a)) z (1,0) (0,1) 0 = 0) :
    let H := ⇑iₑ ∘ (⇑(toCompactProduct D).symm ∘ nf)
    let L := (ContinuousLinearEquiv.prodAssoc ℝ ℂ (V₂ × V₂) (D → V₂)).toContinuousLinearMap
    HasFDerivAt (cobordismFixedBoundary_ambientZerothResidual Λ
      (spatialAmbientStructure iₑ C'.normalize (data D h₀ Q d).complexStructure) (C'.background z))
      (((fderiv ℝ H (c,iₖ (projC u (stripParameter z.1,chordParameter z.2)))).comp
        ((0 : ℂ →L[ℝ] ℂ).prodMap M)).comp L) 0 := by
  intro H L
  have he := C'.ambientZerothResidual_hasFDerivAt_of_retainedCompactReadout D T c hConst hu hA z hz
  have hD := retainedCompactComparisonReadout_nativeResidual_hasFDerivAt D T h₀ Q hd k hc
    n nf C'.normalize hO hOf C'.O_open hn hnf C'.normalize_smooth hdom hdomf
    (fun x _ ↦ C'.ambientInclusion (mem_range_self x)) hleft hleftf C'.normalize_left
    hu z hz (1,0) (0,1) z.2 M hM hZero
  change HasFDerivAt (tubeAmbientResidual (retainedCompactComparisonReadout D T c)
      (fun a ↦ spatialAmbientStructure iₑ C'.normalize (data D h₀ Q d).complexStructure (z.2,a))
      z (1,0) (0,1))
    (((fderiv ℝ H (c,iₖ (projC u (stripParameter z.1,chordParameter z.2)))).comp
      ((0 : ℂ →L[ℝ] ℂ).prodMap M)).comp L) 0 at hD
  rw [hD.fderiv] at he
  exact he

end NativeEnd

end CobordismFixedBoundarySpatialSectionData

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.ambientZerothResidual_hasFDerivAt_of_retainedCompactReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.ambientZerothResidual_hasFDerivAt_of_retainedCompactReadout

/-- info: 'JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.centreSymbol_ae_of_retainedCompactReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.centreSymbol_ae_of_retainedCompactReadout

/-- info: 'JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.ambientZerothResidual_hasFDerivAt_nativeCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.ambientZerothResidual_hasFDerivAt_nativeCompact
