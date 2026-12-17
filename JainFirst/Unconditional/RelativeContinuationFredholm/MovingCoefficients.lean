module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionJointReadout
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingNormalize
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMoving

/-!
# Actual finite coefficients of the moving relative continuation section

Both relative Hilbert directions belong to the literal translated family.
The reference readout is moved by the original relative boundary shear.
The construction below supplies smooth finite coefficients and proves their
native formulas on the whole original ball.  It does not assume any of the
four coefficient obligations used by `moving_section_realizes`.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
open NativeSelectedContinuationSection NativeRelativeContinuationMoving
  NativeRelativeContinuationMoving.Readout

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Point" => (ℝ × ℝ)
local notation "Jet(" X ")" => (X × (Point →L[ℝ] X))
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)

variable {Index : Type} [Fintype Index]
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (Index → Vec3))
local notation "Target" => CobordismFixedBoundaryAmbient (Index → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel Index))
local notation "Fibre" => ((ℂ × (R² × R²)) × (Index → R²))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion Index

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel Index))
    (CobordismFixedBoundaryAmbient (Index → UnitSphere))}
  (hform : form.IsNondegenerate)
  {A : StripData form} {O K : Set (CobordismFixedBoundaryAmbient (Index → UnitSphere))}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : Λ)
  {δ : ℝ} {planes : Bool → ℝ →
    Submodule ℝ ((ℂ × (R² × R²)) × (Index → R²))}
  (S : SpatialStripTube
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel Index))
    (M := CobordismFixedBoundaryAmbient (Index → UnitSphere)) δ planes) (T₀ : ℝ)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

include hform in
/-- Construct the full moving G/F data from the same reference physical
readout.  The reference domain, radius and original weight are unchanged;
the actual native formulas hold throughout a neighborhood of the original
finite neck, for both unrestricted relative Hilbert parameters. -/
theorem moving_coefficients_of_retained_readout_withFormulas
    (readout : X × Fibre → Ambient) (hr : ContDiff ℝ ∞ readout)
    (clock : X → Point) (hc : ContDiff ℝ ∞ clock)
    (χ : Point → X) (hχ : ContDiffOn ℝ ∞ χ Floer.closedStrip)
    (hClock : ∀ z ∈ Floer.closedStrip,
      clock (χ z) = (continuationBoundedLength (|T₀| + 2) z.1, z.2))
    (hRead : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : Fibre) S.radius,
      readout (χ z, x) = incl (S.tube (z, x)))
    (background : Point →ᵇ Jet(X)) (U : Set Jet(X))
    (hBg : background ∈ boundedCompositionDomain U)
    (hJet : ∀ z ∈ Floer.closedStrip,
      background z = (χ z, fderivWithin ℝ χ Floer.closedStrip z))
    (hDomain : U ×ˢ ball (0 : Fibre) S.radius ⊆
      domain readout (ambientSphereOpen (D := Index))) :
    ∃ (G : Parameter × (Jet(X) × Fibre) → Fibre →L[ℝ] Fibre)
      (F : Parameter × (Jet(X) × Fibre) → Fibre),
      ContDiffOn ℝ ∞ G (univ ×ˢ (U ×ˢ ball (0 : Fibre) S.radius)) ∧
      ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : Fibre) S.radius)) ∧
      (let D : Parameter → ContinuationData form :=
        fun p ↦ translatedData Kplus Kminus bplus bminus p.1 p.2
       let q : Parameter × (X × Fibre) → Ambient :=
        fun p ↦ relativePhysicalReadout W forward T₀ clock readout (p.1.1, p.2)
       G = Coefficients.jointPrincipal q clock
          (Coefficients.parameterAmbientStructure incl fullAmbientNormalize D) ∧
        F = Coefficients.jointZeroth q clock
          (Coefficients.parameterAmbientStructure incl fullAmbientNormalize D)
          (Coefficients.parameterAmbientHamiltonian incl fullAmbientNormalize D)) ∧
      (∀ p ∈ movingNeckNeighborhood T₀, ∀ z ∈ openStrip, ∀ x ∈ ball (0 : Fibre) S.radius,
        G (p, background z, x) =
          (relativeMovingTube W forward S T₀ p.1).continuationPrincipalInFrame
            (translatedData Kplus Kminus bplus bminus p.1 p.2) z x) ∧
      (∀ p ∈ movingNeckNeighborhood T₀, ∀ z ∈ openStrip, ∀ x ∈ ball (0 : Fibre) S.radius,
        F (p, background z, x) =
          (relativeMovingTube W forward S T₀ p.1).continuationZerothResidualInFrame
            (translatedData Kplus Kminus bplus bminus p.1 p.2) z x) := by
  let D : Parameter → ContinuationData form :=
    fun p ↦ translatedData Kplus Kminus bplus bminus p.1 p.2
  let q : Parameter × (X × Fibre) → Ambient :=
    fun p ↦ relativePhysicalReadout W forward T₀ clock readout (p.1.1, p.2)
  have hq : ContDiff ℝ ∞ q :=
    (contDiff_relativePhysicalReadout W forward T₀ hc hr).comp
      (contDiff_fst.fst.prodMk contDiff_snd)
  let J := Coefficients.parameterAmbientStructure incl fullAmbientNormalize D
  let XH := Coefficients.parameterAmbientHamiltonian incl fullAmbientNormalize D
  have hJs : ContMDiff ((𝓘(ℝ, Parameter).prod 𝓘(ℝ, Point)).prod Model)
      (ModelWithCorners.prod Model 𝓘(ℝ, Fibre →L[ℝ] Fibre)) ∞
      (fun p : (Parameter × Point) × Target ↦ Bundle.TotalSpace.mk' (Fibre →L[ℝ] Fibre)
        (E := fun x : Target ↦ TangentSpace Model x →L[ℝ] TangentSpace Model x) p.2
        ((D p.1.1).complexStructure.tangentEndomorphism (p.1.2, p.2))) :=
    (ContinuationData.ofStripData A).complexStructure.contMDiff_tangentEndomorphism.comp
      (contMDiff_fst.snd.prodMk contMDiff_snd)
  have hJ : ContDiffOn ℝ ∞ J (univ ×ˢ ambientSphereOpen (D := Index)) :=
    Coefficients.contDiffOn_parameterAmbientStructure incl fullAmbientNormalize D
      isOpen_ambientSphereOpen (incl).contMDiff contMDiffOn_fullAmbientNormalize hJs
  have hXH : ContDiffOn ℝ ∞ XH (univ ×ˢ ambientSphereOpen (D := Index)) :=
    Coefficients.contDiffOn_parameterAmbientHamiltonian incl fullAmbientNormalize D
      hform (incl).contMDiff contMDiffOn_fullAmbientNormalize
      (translatedData_jointSmooth_hamiltonian Kplus Kminus bplus bminus)
  let G := Coefficients.jointPrincipal q clock J
  let F := Coefficients.jointZeroth q clock J XH
  obtain ⟨hG, hF⟩ := Coefficients.contDiffOn_jointCoefficients q clock hq hc hJ hXH
  have hDom (p : Parameter) {v : Jet(X) × Fibre}
      (hv : v ∈ U ×ˢ ball (0 : Fibre) S.radius) :
      (p, v) ∈ Coefficients.jointDomain q (ambientSphereOpen (D := Index)) := by
    rw [Coefficients.mem_jointDomain_iff q hq]
    change v ∈ domain (fun r : X × Fibre ↦
      relativePhysicalReadout W forward T₀ clock readout (p.1, r)) _
    rw [domain_relativePhysicalReadout_eq W forward T₀ hc hr]
    exact hDomain hv
  have hCoeffs (p : Parameter) (hp : p ∈ movingNeckNeighborhood T₀)
      (z : Point) (hz : z ∈ openStrip) (x : Fibre) (hx : x ∈ ball 0 S.radius) :
      G (p, background z, x) =
          (relativeMovingTube W forward S T₀ p.1).continuationPrincipalInFrame (D p) z x ∧
        F (p, background z, x) =
          (relativeMovingTube W forward S T₀ p.1).continuationZerothResidualInFrame (D p) z x := by
    have hzC : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
    have hI : Injective (Coefficients.jointVertical q (p, χ z, x)) := by
      have hBgz : background z ∈ U := hBg (subset_closure (mem_range_self z))
      have h := (hDom p (v := (background z, x)) ⟨hBgz, hx⟩).1
      simpa only [hJet z hzC] using h
    have hTail : (D p).ExactOnStripData A (sourceTails (|T₀| + 2)) :=
      moving_exact_local_tails Kplus Kminus bplus bminus T₀ hp p.2
    have hCap (w : Point) (y : Target) :
        (D p).hamiltonian ((continuationBoundedLength (|T₀| + 2) w.1, w.2), y) =
            (D p).hamiltonian (w, y) ∧
          (D p).complexStructure.tangentEndomorphism
            ((continuationBoundedLength (|T₀| + 2) w.1, w.2), y) =
            (D p).complexStructure.tangentEndomorphism (w, y) :=
      (D p).coefficients_at_boundedLength (P := A) (Q := A)
        (R := |T₀| + 2) (by positivity)
        ⟨fun s hs ↦ hTail.hamiltonian s (Or.inl hs),
          fun s hs ↦ hTail.complexStructure s (Or.inl hs)⟩
        ⟨fun s hs ↦ hTail.hamiltonian s (Or.inr hs),
          fun s hs ↦ hTail.complexStructure s (Or.inr hs)⟩ w y
    rw [hJet z hzC]
    exact Coefficients.jointCoefficients_match_native q clock hq
      (fun a : Parameter ↦ relativeMovingTube W forward S T₀ a.1)
      incl fullAmbientNormalize isOpen_ambientSphereOpen (incl).contMDiff
      contMDiffOn_fullAmbientNormalize (fun x _ ↦ inclusion_mem_ambientSphereOpen x)
      fullAmbientNormalize_inclusion D χ hχ (|T₀| + 2) hClock p
      (fun w hw y hy ↦ relativePhysicalReadout_eq_tube W forward T₀ hp S
        clock readout χ hClock hRead hw hy) hCap hz hx hI
  exact ⟨G, F, hG.mono (fun p hp ↦ hDom p.1 hp.2),
    hF.mono (fun p hp ↦ hDom p.1 hp.2), ⟨rfl, rfl⟩,
    fun p hp z hz x hx ↦ (hCoeffs p hp z hz x hx).1,
    fun p hp z hz x hx ↦ (hCoeffs p hp z hz x hx).2⟩

end JainFirst.Pairwise.NativeRelativeContinuationSection
