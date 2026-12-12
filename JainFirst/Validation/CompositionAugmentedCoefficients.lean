module

-- Projection of the frozen private zeroth source and its two private imports.
public import JainFirst.Validation.CompositionFixedZeroth
public import JainFirst.Unconditional.StageGluing.Frames.Transport.Derivative
public import JainFirst.Pairwise.NativeSelectedContinuationSectionCore

/-!
A single finite feature and its first jet for both full native rows. The
Hamiltonian clock channels are value inputs; both horizontal derivatives
come from the projection of the SAME augmented first jet. This supplies
the local FramedSectionAt identities, not its global bounded background.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Validation.CompositionAugmentedCoefficients

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.NativeInterface.V2 JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeSelectedContinuationSection
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout
open JainFirst.Unconditional.StageGluing.Frames.Transport (uniqueDiffOn_closedStrip')
open JainFirst.Validation.CompositionFixedPrincipal
open JainFirst.Validation.CompositionBoundedHamiltonian
open JainFirst.Validation.CompositionFixedZeroth

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 5500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Clock" => ((ℝ × ℝ) × (ℝ × ℝ))
local notation "R2" => (EuclideanSpace ℝ (Fin 2))
local notation "Λ" => HilbertParameters

variable {Index : Type} [Fintype Index]
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (Index → Vec3))
local notation "Target" => (CobordismFixedBoundaryAmbient (Index → UnitSphere))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel Index))
local notation "Fibre" => ((ℂ × (R2 × R2)) × (Index → R2))
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "Feature" => (ℝ × (ℝ × Base))
local notation "F" => (Clock × Feature)
local notation "Jet" => (Feature × (Point →L[ℝ] Feature))
local notation "FullJet" => (F × (Point →L[ℝ] F))
local notation "incl" => (cobordismFixedBoundary_fullAmbientInclusion Index)

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
variable {form : SmoothTwoForm (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel Index)) (CobordismFixedBoundaryAmbient (Index → UnitSphere))} {A : StripData form} {O K : Set (CobordismFixedBoundaryAmbient (Index → UnitSphere))}
variable (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : Λ) (c : Λ × Λ)

def augmentedReadout (readout : Base × Fibre → Ambient) (p : F × Fibre) : Ambient :=
  principalPhysicalReadout W readout (p.1.2, p.2)

def projectJet (p : FullJet) : Jet :=
  (p.1.2, (ContinuousLinearMap.snd ℝ Clock Feature).comp p.2)

def augmentedPrincipal (A : StripData form) (readout : Base × Fibre → Ambient)
    (p : FullJet × Fibre) : Fibre →L[ℝ] Fibre :=
  fixedAnchorPrincipal W A readout (p.1.1.2, p.2)

def augmentedZeroth (readout : Base × Fibre → Ambient)
    (p : FullJet × Fibre) : Fibre :=
  fixedAnchorZeroth W Kplus Kminus bplus bminus c readout
    (p.1.1.1, (projectJet p.1, p.2))

theorem contDiff_augmentedReadout {readout : Base × Fibre → Ambient}
    (hr : ContDiff ℝ ∞ readout) : ContDiff ℝ ∞ (augmentedReadout W readout) :=
  (contDiff_principalPhysicalReadout W hr).comp (contDiff_fst.snd.prodMk contDiff_snd)

/-- The enlarged readout ignores only Hamiltonian coefficient channels.
Its fibre derivative is exactly the same displaced physical derivative. -/
theorem vertical_augmentedReadout {readout : Base × Fibre → Ambient}
    (hr : ContDiff ℝ ∞ readout) (f : F) (x : Fibre) :
    vertical (augmentedReadout W readout) (f, x) =
      vertical (principalPhysicalReadout W readout) (f.2, x) := by
  let g : Fibre → Ambient := fun u ↦ principalPhysicalReadout W readout (f.2, u)
  have h₁ : HasFDerivAt g (vertical (augmentedReadout W readout) (f, x)) x :=
    (((contDiff_augmentedReadout W hr).differentiable (by simp) (f, x)).hasFDerivAt.comp
      x (hasFDerivAt_prodMk_right f x))
  have h₂ : HasFDerivAt g (vertical (principalPhysicalReadout W readout) (f.2, x)) x :=
    (((contDiff_principalPhysicalReadout W hr).differentiable (by simp) (f.2, x)).hasFDerivAt.comp
      x (hasFDerivAt_prodMk_right f.2 x))
  exact h₁.unique h₂

set_option synthInstance.maxSize 1024 in
/-- Smoothness on the genuine admissible jet-displacement domain, before
choosing any particular background for any neck. -/
theorem contDiffOn_augmentedCoefficients {readout : Base × Fibre → Ambient}
    (hr : ContDiff ℝ ∞ readout) (hω : form.IsNondegenerate) :
    let U := domain (augmentedReadout W readout) (ambientSphereOpen (D := Index))
    ContDiffOn ℝ ∞ (augmentedPrincipal W A readout) U ∧
      ContDiffOn ℝ ∞ (augmentedZeroth W Kplus Kminus bplus bminus c readout) U := by
  dsimp only
  let U := domain (augmentedReadout W readout) (ambientSphereOpen (D := Index))
  have hJet : ContDiff ℝ ∞ (projectJet (Index := Index)) :=
    contDiff_fst.snd.prodMk (contDiff_const.clm_comp contDiff_snd)
  have hMem (p : FullJet × Fibre) (hp : p ∈ U) :
      Injective (vertical (principalPhysicalReadout W readout) (p.1.1.2, p.2)) ∧
        principalPhysicalReadout W readout (p.1.1.2, p.2) ∈ ambientSphereOpen (D := Index) := by
    change Injective (vertical (augmentedReadout W readout) (p.1.1, p.2)) ∧
      principalPhysicalReadout W readout (p.1.1.2, p.2) ∈ ambientSphereOpen (D := Index) at hp
    rw [vertical_augmentedReadout W hr] at hp
    exact hp
  refine ⟨?_, ?_⟩
  · exact (contDiffOn_fixedAnchorPrincipal W A hr).comp
      (contDiff_fst.fst.snd.prodMk contDiff_snd).contDiffOn (fun p hp ↦ hMem p hp)
  · exact (contDiffOn_fixedAnchorZeroth (A := A) W Kplus Kminus bplus bminus c hω hr).comp
      (contDiff_fst.fst.fst.prodMk ((hJet.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
      (fun p hp ↦ ⟨mem_univ _, hMem p hp⟩)

-- The actual augmented feature contains the exact two H clocks and the
-- transverse time, shear, and fixed-anchor base frame of the zeroth row.
def augmentedFeatureAt (forward : Bool) (T : ℝ) (base : C(Square, Base))
    (z : Point) : F :=
  (compositionHChannels T z, roundTripFeature forward T base z)

private theorem contDiff_compositionHChannels (T : ℝ) :
    ContDiff ℝ ∞ (compositionHChannels T) :=
  (((contDiff_continuationBoundedLength 2).comp (contDiff_fst.add contDiff_const)).prodMk
    ((contDiff_continuationBoundedLength 2).comp (contDiff_fst.sub contDiff_const))).prodMk
      (contDiff_const.prodMk contDiff_snd)

theorem projectJet_augmentedFeatureAt (forward : Bool) (T : ℝ) (base : C(Square, Base))
    (hBase : ContDiffOn ℝ ∞ (stripMap base) JainFirst.Floer.closedStrip) {z : Point} (hz : z ∈ JainFirst.Floer.closedStrip) :
    projectJet ((augmentedFeatureAt forward T base z),
      fderivWithin ℝ (augmentedFeatureAt forward T base) JainFirst.Floer.closedStrip z) =
      (roundTripFeature forward T base z,
        fderivWithin ℝ (roundTripFeature forward T base) JainFirst.Floer.closedStrip z) := by
  have hφ : ContDiffOn ℝ ∞ (augmentedFeatureAt forward T base) JainFirst.Floer.closedStrip :=
    (contDiff_compositionHChannels T).contDiffOn.prodMk (contDiffOn_roundTripFeature forward T base hBase)
  let L := ContinuousLinearMap.snd ℝ Clock Feature
  have hD := (L.hasFDerivAt.comp_hasFDerivWithinAt z
    (hφ.differentiableOn (by simp) z hz).hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_closedStrip' z hz)
  exact Prod.ext rfl hD.symm

section Match

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {j₀ : SmoothEmbedding I₀ (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel Index)) ∞ N₀ (CobordismFixedBoundaryAmbient (Index → UnitSphere))}
  {j₁ : SmoothEmbedding I₁ (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel Index)) ∞ N₁ (CobordismFixedBoundaryAmbient (Index → UnitSphere))}
  {v : C(Square, (CobordismFixedBoundaryAmbient (Index → UnitSphere)))} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ ((ℂ × (R2 × R2)) × (Index → R2))}

/-- Exactly the same-tube readback and the two native coefficient clauses,
on the actual augmented jet. At zero the unchanged weighted value is the
native framed centre residual, with no new offset or measure convention. -/
theorem augmentedCoefficients_match_original
    (forward : Bool) {T : ℝ} (hT : 1 ≤ T)
    (Fr : CobordismFixedBoundaryAmbientFrame incl v)
    (hv : ContMDiffOn 𝓘(ℝ, Point) Model ∞ (stripMap v) JainFirst.Floer.closedStrip)
    (TC : CobordismFixedBoundaryCompactTube incl j₀ j₁ v Fr.matrix)
    (readout : Base × Fibre → Ambient) (hCommon : TC.smoothReadout = readout)
    (S : SpatialStripTube Model (M := Target) δ planes)
    (hRetain : S.compactTube = TC.tube) (hRadius : S.radius ≤ TC.radius)
    {z : Point} (hz : z ∈ openStrip) {x : Fibre} (hx : x ∈ ball 0 S.radius) :
    let P := relativeMovingTube W forward S 0 T
    let φ := augmentedFeatureAt forward T (cobordismFixedBoundaryFeature incl v Fr.matrix)
    let jet := (φ z, fderivWithin ℝ φ JainFirst.Floer.closedStrip z)
    let D := translatedData Kplus Kminus bplus bminus T c
    augmentedReadout W readout (φ z, x) = incl (P.tube (z, x)) ∧
      augmentedPrincipal W A readout (jet, x) = P.continuationPrincipalInFrame D z x ∧
      augmentedZeroth W Kplus Kminus bplus bminus c readout (jet, x) =
        P.continuationZerothResidualInFrame D z x ∧
      (x = 0 → Real.exp (δ * |z.1|) •
          augmentedZeroth W Kplus Kminus bplus bminus c readout (jet, x) =
        Real.exp (δ * |z.1|) • P.frame 0 z (continuationNativeResidual D (P.map 0) z)) := by
  dsimp only
  let P := relativeMovingTube W forward S 0 T
  let base := cobordismFixedBoundaryFeature incl v Fr.matrix
  let φ := augmentedFeatureAt forward T base
  let χ := roundTripFeature forward T base
  let jet := (φ z, fderivWithin ℝ φ JainFirst.Floer.closedStrip z)
  let D := translatedData Kplus Kminus bplus bminus T c
  have hzC : z ∈ JainFirst.Floer.closedStrip := Ioo_subset_Icc_self hz
  have hBase : ContDiffOn ℝ ∞ (stripMap base) JainFirst.Floer.closedStrip :=
    contDiffOn_cobordismFixedBoundary_physicalFeatures incl v Fr hv
  have hP := fixedAnchorPrincipal_matches_original W A forward T Kplus Kminus bplus bminus c
    TC readout hCommon S hRetain hRadius hzC hx
  have hF := (fixedAnchorZeroth_matches_original W Kplus Kminus bplus bminus c
    forward hT Fr hv TC readout hCommon S hRetain hRadius hz hx).2
  have hProj : projectJet jet = (χ z, fderivWithin ℝ χ JainFirst.Floer.closedStrip z) :=
    projectJet_augmentedFeatureAt forward T base hBase hzC
  have hzF : augmentedZeroth W Kplus Kminus bplus bminus c readout (jet, x) =
      P.continuationZerothResidualInFrame D z x := by
    change fixedAnchorZeroth W Kplus Kminus bplus bminus c readout
      (compositionHChannels T z, (projectJet jet, x)) = _
    rw [hProj]
    exact hF
  refine ⟨hP.1, hP.2.2.2.2, hzF, ?_⟩
  intro hx₀
  rw [hzF, hx₀, P.continuationZerothResidualInFrame_eq_framed_origin D hz]

end Match
end JainFirst.Validation.CompositionAugmentedCoefficients

/--
info: 'JainFirst.Validation.CompositionAugmentedCoefficients.augmentedCoefficients_match_original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Validation.CompositionAugmentedCoefficients.augmentedCoefficients_match_original
/--
info: 'JainFirst.Validation.CompositionAugmentedCoefficients.contDiffOn_augmentedCoefficients' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Validation.CompositionAugmentedCoefficients.contDiffOn_augmentedCoefficients
