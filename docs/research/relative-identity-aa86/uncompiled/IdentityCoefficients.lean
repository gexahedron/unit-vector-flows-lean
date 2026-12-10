module

public import JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceMoving
public import JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficientFeatures
public import JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNormalization
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficients
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMoving

/-!
# Actual moving coefficients on the prescribed certified identity reference

The reference tube is the deterministic radius restriction of the original
certified regular tube.  The real neck is added to the finite readout
features with zero physical source derivative.  The main finite-readout
theorems then construct both coefficients, prove their joint smoothness,
and identify them with the genuine relative moving tube at every displaced
point.  The original background, weight, curved trace planes, selected
almost complex structure, and two comparison parameters are retained.

This is the coefficient adapter needed for the identity face.  It uses the
main fixed-readout analysis, and does not import uncompiled research from
the parallel general parameter-sections contribution #173.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeIdentityRegularity

open Floer Floer.V4 Analysis NativeInterface.V2 JainFirst.Pairwise
  Pairwise.NativeSelectedContinuationSection
  Pairwise.NativeRelativeContinuationSection
  Pairwise.NativeRelativeContinuationSection.Coefficients
  Pairwise.NativeRelativeContinuationMoving
  Pairwise.NativeRelativeContinuationMoving.Readout
  Unconditional.ContinuationData IdentityCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4096

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Parameter" => ℝ × (HilbertParameters × HilbertParameters)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : Type} [Fintype D]
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "Jet" => (Feature × (Point →L[ℝ] Feature))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {j₀ : SmoothEmbedding I₀ Model ∞ N₀ Target}
  {j₁ : SmoothEmbedding I₁ Model ∞ N₁ Target}
  {u₀ : C(Square, Target)}
  {Fr : CobordismFixedBoundaryAmbientFrame incl u₀}
  {form : SmoothTwoForm Model Target} {A : StripData form}
  {T : CobordismFixedBoundaryCompactTube incl j₀ j₁ u₀ Fr.matrix}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
  {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {O K : Set Target}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : HilbertParameters)
  (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
  (Q : CertifiedReferenceReadout C 2 (ambientSphereOpen (D := D)))

/-- Both actual finite coefficients are constructed on the prescribed
identity reference.  Their full native readback is an output, not a premise. -/
theorem exists_identityMovingCoefficients (hω : form.IsNondegenerate) :
    ∃ (G : Parameter × (Jet × Fibre) → Fibre →L[ℝ] Fibre)
      (F : Parameter × (Jet × Fibre) → Fibre),
      ContDiffOn ℝ ∞ G
        (univ ×ˢ (Q.backgroundDomain ×ˢ ball (0 : Fibre) Q.restrictedTube.radius)) ∧
      ContDiffOn ℝ ∞ F
        (univ ×ˢ (Q.backgroundDomain ×ˢ ball (0 : Fibre) Q.restrictedTube.radius)) ∧
      (∀ p ∈ movingNeckNeighborhood 0, ∀ z ∈ openStrip,
        ∀ x ∈ ball (0 : Fibre) Q.restrictedTube.radius,
        G (p, Q.background z, x) =
          (relativeMovingTube W forward Q.restrictedTube 0 p.1).continuationPrincipalInFrame
            (translatedData Kplus Kminus bplus bminus p.1 p.2) z x) ∧
      (∀ p ∈ movingNeckNeighborhood 0, ∀ z ∈ openStrip,
        ∀ x ∈ ball (0 : Fibre) Q.restrictedTube.radius,
        F (p, Q.background z, x) =
          (relativeMovingTube W forward Q.restrictedTube 0 p.1).continuationZerothResidualInFrame
            (translatedData Kplus Kminus bplus bminus p.1 p.2) z x) := by
  let family : Parameter → ContinuationData form :=
    fun p ↦ translatedData Kplus Kminus bplus bminus p.1 p.2
  let clock : Feature → Point := certifiedReferenceSourceClock
  let q : Feature × Fibre → Ambient := certifiedReferenceFiniteReadout T
  let moving : ℝ × (Feature × Fibre) → Ambient :=
    relativePhysicalReadout W forward 0 clock q
  let lifted : (ℝ × Feature) × Fibre → Ambient := neckReadout moving
  let liftedClock : ℝ × Feature → Point := neckClock clock
  have hclock : ContDiff ℝ ∞ clock := contDiff_certifiedReferenceSourceClock
  have hq : ContDiff ℝ ∞ q := contDiff_certifiedReferenceFiniteReadout
  have hMoving : ContDiff ℝ ∞ moving :=
    contDiff_relativePhysicalReadout W forward 0 hclock hq
  have hLifted : ContDiff ℝ ∞ lifted := contDiff_neckReadout hMoving
  have hLiftedClock : ContDiff ℝ ∞ liftedClock := contDiff_neckClock hclock
  let J : (Parameter × Point) × Ambient → Ambient →L[ℝ] Ambient :=
    parameterAmbientStructure incl ambientNormalize family
  let XH : (Parameter × Point) × Ambient → Ambient :=
    parameterAmbientHamiltonian incl ambientNormalize family
  have hJbase := contDiffOn_continuationSpatialAmbientStructure incl
    (ambientNormalize (D := D)) (ContinuationData.ofStripData A).complexStructure
      isOpen_ambientSphereOpen incl.contMDiff contMDiffOn_ambientNormalize
  have hJ : ContDiffOn ℝ ∞ J (univ ×ˢ ambientSphereOpen (D := D)) :=
    hJbase.comp (contDiff_fst.snd.prodMk contDiff_snd).contDiffOn
      (fun p hp ↦ ⟨mem_univ _, hp.2⟩)
  have hXH : ContDiffOn ℝ ∞ XH (univ ×ˢ ambientSphereOpen (D := D)) :=
    contDiffOn_parameterAmbientHamiltonian incl ambientNormalize family hω
      incl.contMDiff contMDiffOn_ambientNormalize
      (translatedData_jointSmooth_hamiltonian Kplus Kminus bplus bminus)
  let G : Parameter × (Jet × Fibre) → Fibre →L[ℝ] Fibre :=
    fun p ↦ parameterPrincipal lifted liftedClock J (neckArgument p)
  let F : Parameter × (Jet × Fibre) → Fibre :=
    fun p ↦ parameterZeroth lifted liftedClock J XH (neckArgument p)
  obtain ⟨hG, hF⟩ := contDiffOn_parameterCoefficients lifted liftedClock
    hLifted hLiftedClock hJ hXH
  have hDomain : MapsTo
      (neckArgument (X := Feature) (E := Fibre)
        (P := HilbertParameters × HilbertParameters))
      (univ ×ˢ (Q.backgroundDomain ×ˢ ball (0 : Fibre) Q.restrictedTube.radius))
      (univ ×ˢ domain lifted (ambientSphereOpen (D := D))) := by
    intro p hp
    refine ⟨mem_univ _, ?_⟩
    apply (neckArgument_mem_domain_iff moving hMoving
      (ambientSphereOpen (D := D)) p.1 p.2.1 p.2.2).2
    change (p.2.1, p.2.2) ∈ domain
      (fun a : Feature × Fibre ↦ relativePhysicalReadout W forward 0 clock q (p.1.1, a))
      (ambientSphereOpen (D := D))
    rw [domain_relativePhysicalReadout_eq W forward 0 hclock hq]
    exact Q.restrictedTube_coefficientDomain hp.2
  have hGs : ContDiffOn ℝ ∞ G
      (univ ×ˢ (Q.backgroundDomain ×ˢ ball (0 : Fibre) Q.restrictedTube.radius)) :=
    hG.comp contDiff_neckArgument.contDiffOn hDomain
  have hFs : ContDiffOn ℝ ∞ F
      (univ ×ˢ (Q.backgroundDomain ×ˢ ball (0 : Fibre) Q.restrictedTube.radius)) :=
    hF.comp contDiff_neckArgument.contDiffOn hDomain
  have hCoeffs (p : Parameter) (hp : p ∈ movingNeckNeighborhood 0)
      (z : Point) (hz : z ∈ openStrip) (x : Fibre)
      (hx : x ∈ ball 0 Q.restrictedTube.radius) :
      G (p, Q.background z, x) =
          (relativeMovingTube W forward Q.restrictedTube 0 p.1).continuationPrincipalInFrame
            (family p) z x ∧
        F (p, Q.background z, x) =
          (relativeMovingTube W forward Q.restrictedTube 0 p.1).continuationZerothResidualInFrame
            (family p) z x := by
    let χ : Point → Feature := stripMap Q.compactFeature
    let χp : Point → ℝ × Feature := fun w ↦ (p.1, χ w)
    have hχp : ContDiffOn ℝ ∞ χp closedStrip :=
      contDiffOn_const.prodMk Q.feature_smooth
    have hClock : ∀ w ∈ closedStrip,
        liftedClock (χp w) = (continuationBoundedLength 2 w.1, w.2) :=
      Q.clock_eq
    have hRead : ∀ w ∈ closedStrip,
        ∀ v ∈ ball (0 : Fibre) Q.restrictedTube.radius,
        lifted (χp w, v) =
          incl ((relativeMovingTube W forward Q.restrictedTube 0 p.1).tube (w, v)) := by
      intro w hw v hv
      exact relativePhysicalReadout_eq_tube W forward 0 hp Q.restrictedTube
        clock q χ (by simpa only [abs_zero, zero_add] using Q.clock_eq)
        Q.restrictedTube_readout_eq hw hv
    have hzC : z ∈ closedStrip := Ioo_subset_Icc_self hz
    have hBgz : Q.background z ∈ Q.backgroundDomain :=
      Q.background_mem (subset_closure (mem_range_self z))
    have hI : Injective (vertical lifted (χp z, x)) := by
      have hDom := (hDomain (p, Q.background z, x) ⟨mem_univ _, hBgz, hx⟩).2
      have h := hDom.1
      change Injective (vertical lifted ((p.1, (Q.background z).1), x)) at h
      simpa only [Q.background_jet z hzC] using h
    have hTail : (family p).ExactOnStripData A (sourceTails 2) := by
      simpa only [abs_zero, zero_add] using
        moving_exact_local_tails Kplus Kminus bplus bminus 0 hp p.2
    have hCap (w : Point) (y : Target) :
        (family p).hamiltonian
            ((continuationBoundedLength 2 w.1, w.2), y) =
            (family p).hamiltonian (w, y) ∧
          (family p).complexStructure.tangentEndomorphism
            ((continuationBoundedLength 2 w.1, w.2), y) =
            (family p).complexStructure.tangentEndomorphism (w, y) :=
      (family p).coefficients_at_boundedLength
        (P := A) (Q := A) (R := 2) (by positivity)
        ⟨fun s hs ↦ hTail.hamiltonian s (Or.inl hs),
          fun s hs ↦ hTail.complexStructure s (Or.inl hs)⟩
        ⟨fun s hs ↦ hTail.hamiltonian s (Or.inr hs),
          fun s hs ↦ hTail.complexStructure s (Or.inr hs)⟩ w y
    have hNative := parameterCoefficients_match_native lifted liftedClock
      (relativeMovingTube W forward Q.restrictedTube 0 p.1)
      incl ambientNormalize isOpen_ambientSphereOpen incl.contMDiff
      contMDiffOn_ambientNormalize
      (fun y _ ↦ inclusion_mem_ambientSphereOpen y) ambientNormalize_leftInverse
      family χp hχp hLifted 2 hClock hRead p hCap hz hx hI
    change parameterPrincipal lifted liftedClock J
        (p, neckJet p.1 (Q.background z), x) = _ ∧
      parameterZeroth lifted liftedClock J XH
        (p, neckJet p.1 (Q.background z), x) = _
    rw [Q.background_jet z hzC,
      neckJet_eq_actual χ Q.feature_smooth p.1 z hzC]
    exact hNative
  exact ⟨G, F, hGs, hFs,
    fun p hp z hz x hx ↦ (hCoeffs p hp z hz x hx).1,
    fun p hp z hz x hx ↦ (hCoeffs p hp z hz x hx).2⟩

end JainFirst.Unconditional.RelativeIdentityRegularity
