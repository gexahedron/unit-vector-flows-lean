module

public import JainFirst.Pairwise.CobordismFixedBoundaryRetainedCompactReadoutAttachment
public import JainFirst.Pairwise.CobordismFixedBoundaryResidualTangent
import all JainFirst.Pairwise.CobordismFixedBoundaryRetainedProductFrame

/-! Identify transported compact tangent outputs with the actual retained
edge-first centre matrix. This equality uses the same product frame,
not a new target normalization or a shifted strip. -/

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

open NativeCylindricalEdgeFirst
local notation "IF" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) IK)
local notation "Flat" => (ℂ × Compact)
local notation "planar" => (SmoothEmbedding.id (I := 𝓘(ℝ, ℂ)) (n := ∞) (M := ℂ))

/-- Transporting a compact frame output from the physical end plateau
gives precisely the original matrix acting on the zero-planar state. -/
theorem retainedCompactFrame_output_transport
    {u : C(Square, Edge)}
    {K : CobordismFixedBoundaryAmbientFrame iₖ (projC u)}
    {F : CobordismFixedBoundaryAmbientFrame iₑ u}
    (hK : ∀ q : Square, ∀ x : Vₑ,
      let v := K.frame q (show Vₖ from (x.1.2,x.2))
      F.frame q x = ((x.1.1,v.1),v.2))
    (nf : ℂ × Wₖ → Flat) {Of : Set (ℂ × Wₖ)}
    (hOf : IsOpen Of)
    (hnf : ContMDiffOn 𝓘(ℝ, ℂ × Wₖ) IF ∞ nf Of)
    (hdomf : MapsTo (cobordismFixedBoundary_prodAmbient planar iₖ) univ Of)
    (hleftf : LeftInverse nf (cobordismFixedBoundary_prodAmbient planar iₖ))
    (q : Square) (v : Vₖ) :
    fderiv ℝ (⇑iₑ ∘ (⇑(toCompactProduct D).symm ∘ nf))
      ((u q).1.1,iₖ (projC u q)) (0,K.matrix q v) =
        F.matrix q ((0,v.1),v.2) := by
  let c : ℂ := (u q).1.1
  let x : Compact := projC u q
  change fderiv ℝ (⇑iₑ ∘ (⇑(toCompactProduct D).symm ∘ nf))
    (c,iₖ x) (0,K.matrix q v) = F.matrix q ((0,v.1),v.2)
  rw [K.matrix_eq, F.matrix_eq, hK q ((0,v.1),v.2)]
  exact nativeCylindricalEnd_ambient_transport_compact_tangent D iₖ iₑ nf
    hOf hnf hdomf hleftf c x (K.frame q v)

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
local instance retainedCompactFrameTransportExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

namespace CobordismFixedBoundarySpatialSectionData

theorem ambientZerothResidual_hasFDerivAt_of_compact_frame_coefficient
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
    (hK : ∀ q : Square, ∀ x : Vₑ,
      let v := K.frame q (show Vₖ from (x.1.2,x.2))
      F.frame q x = ((x.1.1,v.1),v.2))
    (z : Point) (hz : z ∈ openStrip)
    (S : Vₖ →L[ℝ] Vₖ)
    (hM : HasFDerivAt (tubeAmbientResidual (⇑iₖ ∘ retainedCompactPhysicalTube D T)
      (fun a ↦ spatialAmbientStructure iₖ n (Q k).complexStructure (z.2,a)) z (1,0) (0,1))
      ((K.matrix (stripParameter z.1,chordParameter z.2)).comp S) 0)
    (hZero : tubeAmbientResidual (⇑iₖ ∘ retainedCompactPhysicalTube D T)
      (fun a ↦ spatialAmbientStructure iₖ n (Q k).complexStructure (z.2,a)) z (1,0) (0,1) 0 = 0) :
    let R := ContinuousLinearEquiv.prodAssoc ℝ ℂ (V₂ × V₂) (D → V₂)
    let L := R.symm.toContinuousLinearMap.comp (((0 : ℂ →L[ℝ] ℂ).prodMap S).comp R.toContinuousLinearMap)
    HasFDerivAt (cobordismFixedBoundary_ambientZerothResidual U.smoothReadout
      (spatialAmbientStructure iₑ C'.normalize (data D h₀ Q d).complexStructure) (C'.background z))
      ((fiberDerivative U.smoothReadout ((C'.background z).1,0)).comp L) 0 := by
  intro R L
  let q : Square := (stripParameter z.1,chordParameter z.2)
  have he := C'.ambientZerothResidual_hasFDerivAt_nativeCompact D T h₀ Q hd k hc
    hConst hu hA n nf hO hOf hn hnf hdom hdomf hleft hleftf z hz _ hM hZero
  let H := ⇑iₑ ∘ (⇑(toCompactProduct D).symm ∘ nf)
  have heq : (fiberDerivative U.smoothReadout ((C'.background z).1,0)).comp L =
      (fderiv ℝ H (c,iₖ (projC u q))).comp
        (((0 : ℂ →L[ℝ] ℂ).prodMap ((K.matrix q).comp S)).comp R.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro x
    have hb : (C'.background z).1 = cobordismFixedBoundary_physicalFeatures iₑ u F.matrix z := by
      rw [C'.background_exact z (Ioo_subset_Icc_self hz)]
      rfl
    rw [ContinuousLinearMap.comp_apply, hb]
    change fiberDerivative U.smoothReadout ((cobordismFixedBoundary_physicalFeatures iₑ u F.matrix z),0) (L x) = _
    unfold cobordismFixedBoundary_physicalFeatures
    rw [U.center_deriv q]
    have h := retainedCompactFrame_output_transport D hK nf hOf hnf hdomf hleftf q (S (x.1.2,x.2))
    rw [hConst q] at h
    exact h.symm
  rw [heq]
  exact he


/-- At a zero of the compact residual, the original zeroth derivative
has zero planar part and a compact coefficient
in exactly the frame retained by the original section. -/
theorem exists_ambientZerothResidual_hasFDerivAt_of_compact_plateau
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
    (hK : ∀ q : Square, ∀ x : Vₑ,
      let v := K.frame q (show Vₖ from (x.1.2,x.2))
      F.frame q x = ((x.1.1,v.1),v.2))
    (z : Point) (hz : z ∈ openStrip)
    (M : Vₖ →L[ℝ] Wₖ)
    (hM : HasFDerivAt (tubeAmbientResidual (⇑iₖ ∘ retainedCompactPhysicalTube D T)
      (fun a ↦ spatialAmbientStructure iₖ n (Q k).complexStructure (z.2,a)) z (1,0) (0,1))
      M 0)
    (hZero : tubeAmbientResidual (⇑iₖ ∘ retainedCompactPhysicalTube D T)
      (fun a ↦ spatialAmbientStructure iₖ n (Q k).complexStructure (z.2,a)) z (1,0) (0,1) 0 = 0) :
    ∃ S : Vₖ →L[ℝ] Vₖ,
      M = (K.matrix (stripParameter z.1,chordParameter z.2)).comp S ∧
      let R := ContinuousLinearEquiv.prodAssoc ℝ ℂ (V₂ × V₂) (D → V₂)
      let L := R.symm.toContinuousLinearMap.comp (((0 : ℂ →L[ℝ] ℂ).prodMap S).comp R.toContinuousLinearMap)
      HasFDerivAt (cobordismFixedBoundary_ambientZerothResidual U.smoothReadout
        (spatialAmbientStructure iₑ C'.normalize (data D h₀ Q d).complexStructure) (C'.background z))
        ((fiberDerivative U.smoothReadout ((C'.background z).1,0)).comp L) 0 := by
  let q : Square := (stripParameter z.1,chordParameter z.2)
  let Γ := retainedCompactPhysicalTube D T
  have hΓ := retainedCompactPhysicalTube_smooth D T hu z hz 0 (mem_ball_self T.radius_pos)
  have hnear : ∀ᶠ v : Vₖ in 𝓝 0, MDifferentiableAt 𝓘(ℝ, Point × Vₖ) IK Γ (z,v) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self T.radius_pos)] with v hv
    exact (retainedCompactPhysicalTube_smooth D T hu z hz v hv).mdifferentiableAt (by simp)
  have hf := tubeAmbientResidual_derivative_fixed_by_centre_projection iₖ n (Q k).complexStructure hO
    hn hdom hleft z (1,0) (0,1) z.2 hΓ hnear M hM hZero
  have hcΓ : retainedCompactPhysicalTube D T (z,0) = projC u q := T.center_eq q
  rw [hcΓ] at hf
  obtain ⟨S,hS⟩ := derivative_factor_of_centre_projection iₖ n hO hn hdom hleft
    (projC u q) (K.frame q) M hf
  have hMat : ((mfderiv IK 𝓘(ℝ, Wₖ) iₖ (projC u q)).comp (K.frame q).toContinuousLinearMap) =
      K.matrix q := by
    apply ContinuousLinearMap.ext
    intro x
    exact (K.matrix_eq q x).symm
  rw [hMat] at hS
  refine ⟨S,hS,?_⟩
  exact C'.ambientZerothResidual_hasFDerivAt_of_compact_frame_coefficient D T h₀ Q hd k hc
    hConst hu hA n nf hO hOf hn hnf hdom hdomf hleft hleftf hK z hz S (hS ▸ hM) hZero


/-- A genuine projected compact zero-Hamiltonian strip supplies both
differentiability and vanishing of the compact residual automatically. -/
theorem exists_ambientZerothResidual_hasFDerivAt_of_actual_compact_strip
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
    (hK : ∀ q : Square, ∀ x : Vₑ,
      let v := K.frame q (show Vₖ from (x.1.2,x.2))
      F.frame q x = ((x.1.1,v.1),v.2))
    {L₀ L₁ : Set Compact} {input output : HamiltonianChord (Q k) L₀ L₁}
    (w : Strip (Q k) input output) (hw : w.map = projC u)
    (hHam : ∀ t x, (Q k).hamiltonian (t,x) = 0)
    (z : Point) (hz : z ∈ openStrip) :
    let M := fderiv ℝ (tubeAmbientResidual (⇑iₖ ∘ retainedCompactPhysicalTube D T)
      (fun a ↦ spatialAmbientStructure iₖ n (Q k).complexStructure (z.2,a)) z (1,0) (0,1)) 0
    ∃ S : Vₖ →L[ℝ] Vₖ,
      M = (K.matrix (stripParameter z.1,chordParameter z.2)).comp S ∧
      let R := ContinuousLinearEquiv.prodAssoc ℝ ℂ (V₂ × V₂) (D → V₂)
      let L := R.symm.toContinuousLinearMap.comp (((0 : ℂ →L[ℝ] ℂ).prodMap S).comp R.toContinuousLinearMap)
      HasFDerivAt (cobordismFixedBoundary_ambientZerothResidual U.smoothReadout
        (spatialAmbientStructure iₑ C'.normalize (data D h₀ Q d).complexStructure) (C'.background z))
        ((fiberDerivative U.smoothReadout ((C'.background z).1,0)).comp L) 0 := by
  intro M
  have hΓ := retainedCompactPhysicalTube_smooth D T hu z hz 0 (mem_ball_self T.radius_pos)
  have he (y : Point) : retainedCompactPhysicalTube D T (y,0) = stripMap w.map y := by
    rw [hw]
    exact T.center_eq _
  have hDiff := tubeAmbientResidual_differentiableAt_of_physical_tube iₖ n
    (Q k).complexStructure hO hn hdom z (1,0) (0,1) z.2 hΓ
  have hZero := tubeAmbientResidual_zero_of_actual_strip w hHam iₖ n hO hn hdom hleft z hz
    (hΓ.mdifferentiableAt (by simp)) he
  exact C'.exists_ambientZerothResidual_hasFDerivAt_of_compact_plateau D T h₀ Q hd k hc hConst hu hA
    n nf hO hOf hn hnf hdom hdomf hleft hleftf hK z hz M hDiff.hasFDerivAt hZero

end CobordismFixedBoundarySpatialSectionData

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.retainedCompactFrame_output_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.retainedCompactFrame_output_transport

/-- info: 'JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.ambientZerothResidual_hasFDerivAt_of_compact_frame_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.ambientZerothResidual_hasFDerivAt_of_compact_frame_coefficient

/-- info: 'JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.exists_ambientZerothResidual_hasFDerivAt_of_compact_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.exists_ambientZerothResidual_hasFDerivAt_of_compact_plateau

/-- info: 'JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.exists_ambientZerothResidual_hasFDerivAt_of_actual_compact_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.exists_ambientZerothResidual_hasFDerivAt_of_actual_compact_strip
