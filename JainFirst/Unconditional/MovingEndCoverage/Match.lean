module

public import JainFirst.Unconditional.MovingEndCoverage.Fields

public import JainFirst.Unconditional.MovingEndCoverage.Symbol
public import JainFirst.Unconditional.MovingEndInverse.Fixed
public import JainFirst.Unconditional.MovingEndFrames.Readout
public import JainFirst.Pairwise.NativeRelativeContinuationSectionJointReadout

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndFrames.Selected
public import JainFirst.Unconditional.ContinuationBreakingIndex.NativeRadius
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! Both varying coefficients of the actual chart agree with the physical
ones at the very same increment and state. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeSelectedContinuationSection
  NativeCylindricalSelectedComparison NativeRelativeContinuationSection
  NativeRelativeContinuationMoving.Readout
open JainFirst.Unconditional.ContinuationBreakingFrames JainFirst.Unconditional.MovingEndCoverage
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4096
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 240000

local instance coverageMatchLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Feature" => ReferenceFeature D
local notation "Jet" => ReferenceJet D
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "S₀" => Floer.closedStrip
local notation "J" => (Bool ⊕ D)
local notation "Λ" => HilbertParameters
local notation "Y" => StripLp (E := Fibre) 4
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance coverageMatchFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance coverageMatchProper : ProperSpace (Point →L[ℝ] Feature) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) ∞ N₀ (CobordismFixedBoundaryAmbient (D → UnitSphere)))
  (j₁ : SmoothEmbedding I₁
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) ∞ N₁ (CobordismFixedBoundaryAmbient (D → UnitSphere)))
  (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) (T₀ δ : ℝ)
variable {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
    {A : StripData form} {O K : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) (c : HilbertParameters × HilbertParameters)
local notation "Datum" T:max => translatedData Kplus Kminus bplus bminus T c


open NativeRelativeContinuationMoving
local notation "Param" => ℝ × (Λ × Λ)
local notation "familyD" => (fun p : Param ↦ translatedData Kplus Kminus bplus bminus (Prod.fst p) (Prod.snd p))
local notation "Read" B:max => endReadout W forward T₀ (EndBounds.readout B)
local notation "Pjet" => (Coefficients.parameterAmbientStructure incl fullAmbientNormalize familyD)
local notation "Fjet" => (Coefficients.parameterAmbientHamiltonian incl fullAmbientNormalize familyD)
local notation "Equation" B:max y:max => EndEquation W forward j₀ j₁ K₀ T₀ δ
  Kplus Kminus bplus bminus c B y

local instance coverageMatchJet : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet



set_option quotPrecheck false
local notation "Coeffs" B:max => EndCoefficients W forward T₀ Kplus Kminus bplus bminus c B
local notation "readParam" B:max => (fun p : Param × (Feature × Fibre) ↦
  endPhysical W forward T₀ B (p.1.1,p.2))
local notation "pt" x:max => (((T₀+(x).2.2,c),(x).1,(x).2.1) : Param × (Jet × Fibre))
local notation "GP" B:max => (fun x : Jet × (Fibre × ℝ) ↦
  Coefficients.jointPrincipal (readParam B) endClock Pjet (pt x))
local notation "GF" B:max => (fun x : Jet × (Fibre × ℝ) ↦
  Coefficients.jointZeroth (readParam B) endClock Pjet Fjet (pt x))
local notation "backs" B:max => ((range (EndBounds.clock B) ×ˢ (EndBounds.frameSet B)) ×ˢ
  closedBall (0 : Point →L[ℝ] Feature) (EndBounds.jetBound B))
variable {B : EndBounds (D := D)}
    {P : C(ChordInterval × ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere))}
    (E : EndEquation W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c B P)

local notation "member" σ:max => (relativeMovingTube W forward E.tube T₀ (T₀+σ))
local notation "background" z:max =>
  ((stripMap E.features z,fderivWithin ℝ (stripMap E.features) S₀ z) : Jet)


theorem EndEquation.increment_background (z : Point) (hz : z ∈ S₀) :
    background z ∈ backs B := by
  refine ⟨EndChart.features_range W forward j₀ j₁ K₀ T₀ δ E.toEndChart _,?_⟩
  obtain ⟨b,hb,h⟩ := exists_jetBackground_mem E.features E.features_smooth E.jets
  have hm := hb z
  rw [h z hz] at hm
  exact hm.2

theorem EndEquation.increment_match {z : Point} (hz : z ∈ openStrip)
    {σ : ℝ} (hT : T₀+σ ∈ Ioo (T₀-1) (T₀+1)) {x : Fibre} (hx : x ∈ ball (0:Fibre) B.radius)
    (hi : (background z,x) ∈ domain (Read B) (ambientSphereOpen (D := D))) :
    (GP B) (background z,x,σ) = (member σ).continuationPrincipalInFrame (Datum (T₀+σ)) z x ∧
    (GF B) (background z,x,σ) = (member σ).continuationZerothResidualInFrame (Datum (T₀+σ)) z x := by
  let S := fun q : Param ↦ relativeMovingTube W forward E.tube T₀ q.1
  let χ := stripMap E.features
  have hRead (w : Point) (hw : w ∈ S₀) (v : Fibre)
      (hv : v ∈ ball (0:Fibre) (S (T₀+σ,c)).radius) :
      (readParam B) ((T₀+σ,c),χ w,v) = incl ((S (T₀+σ,c)).tube (w,v)) :=
    EndChart.physical W forward j₀ j₁ K₀ T₀ δ E.toEndChart hT hw
      (by rw [← E.radius]; exact hv)
  have ht := moving_exact_local_tails Kplus Kminus bplus bminus T₀ hT c
  have hCap (w : Point) (y : Target) :
      (Datum (T₀+σ)).hamiltonian ((continuationBoundedLength (|T₀|+2) w.1,w.2),y) =
        (Datum (T₀+σ)).hamiltonian (w,y) ∧
      (Datum (T₀+σ)).complexStructure.tangentEndomorphism
        ((continuationBoundedLength (|T₀|+2) w.1,w.2),y) =
        (Datum (T₀+σ)).complexStructure.tangentEndomorphism (w,y) :=
    (Datum (T₀+σ)).coefficients_at_boundedLength (P := A) (Q := A)
      (R := |T₀|+2) (by positivity)
      ⟨fun s hs ↦ ht.hamiltonian s (Or.inl hs),fun s hs ↦ ht.complexStructure s (Or.inl hs)⟩
      ⟨fun s hs ↦ ht.hamiltonian s (Or.inr hs),fun s hs ↦ ht.complexStructure s (Or.inr hs)⟩ w y
  have hinj := ((increment_domain W forward T₀ B (T₀+σ,c) (background z,x)).2 hi).1
  exact Coefficients.jointCoefficients_match_native (readParam B) endClock
    (increment_read_smooth W forward T₀ B) S incl fullAmbientNormalize
    isOpen_ambientSphereOpen (incl).contMDiff contMDiffOn_fullAmbientNormalize
    (fun y _ ↦ inclusion_mem_ambientSphereOpen y) fullAmbientNormalize_inclusion
    familyD χ E.features_smooth (|T₀|+2) E.clock (T₀+σ,c) hRead hCap hz
    (by rw [← E.radius] at hx; exact hx) hinj

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
