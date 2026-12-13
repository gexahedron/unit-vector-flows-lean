module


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

/-! Joint coefficients of the physical equation for the retained increment.
The neighbourhood is chosen before the gluing length. -/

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

local instance coverageFieldsLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance coverageFieldsFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance coverageFieldsProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance coverageFieldsJet : ProperSpace Jet := by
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
variable (B : EndBounds (D := D))

theorem increment_read_smooth :
    ContDiff ℝ ∞ (readParam B) :=
  (endPhysical_smooth W forward T₀ B).comp
    (contDiff_fst.fst.prodMk contDiff_snd)

theorem increment_domain (a : Param) (x : Jet × Fibre) :
    (a,x) ∈ Coefficients.jointDomain (readParam B) (ambientSphereOpen (D := D)) ↔
      x ∈ domain (Read B) (ambientSphereOpen (D := D)) := by
  rw [Coefficients.mem_jointDomain_iff _ (increment_read_smooth W forward T₀ B)]
  have he := domain_relativePhysicalReadout_eq W forward T₀ endClock_smooth
    (endReadout_smooth W forward T₀ B.smooth) a.1
  exact Set.ext_iff.mp he x

theorem increment_coefficients (hform : form.IsNondegenerate) :
    ∃ (U : Set Jet) (r : ℝ), IsOpen U ∧ backs B ⊆ U ∧ 0 < r ∧ r ≤ B.radius ∧
      (U ×ˢ ball (0 : Fibre) r ⊆ domain (Read B) (ambientSphereOpen (D := D))) ∧
      ContDiffOn ℝ ∞ (GP B) (U ×ˢ ball (0 : Fibre × ℝ) r) ∧
      ContDiffOn ℝ ∞ (GF B) (U ×ˢ ball (0 : Fibre × ℝ) r) := by
  obtain ⟨U,r,hU,hKU,hr,hrle,hDom⟩ :=
    end_domain W forward T₀ B.smooth B.compact B.actual B.at_zero B.clock B.jetBound B.radius_pos
  let data : Param → ContinuationData form := familyD
  have hJs : ContMDiff ((𝓘(ℝ, Param).prod 𝓘(ℝ, Point)).prod I)
      (ModelWithCorners.prod I 𝓘(ℝ, Fibre →L[ℝ] Fibre)) ∞
      (fun p : (Param × Point) × Target ↦ Bundle.TotalSpace.mk' (Fibre →L[ℝ] Fibre)
        (E := fun x : Target ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2
        ((data p.1.1).complexStructure.tangentEndomorphism (p.1.2, p.2))) :=
    (ContinuationData.ofStripData A).complexStructure.contMDiff_tangentEndomorphism.comp
      (contMDiff_fst.snd.prodMk contMDiff_snd)
  have hJ : ContDiffOn ℝ ∞ Pjet (univ ×ˢ ambientSphereOpen (D := D)) :=
    Coefficients.contDiffOn_parameterAmbientStructure incl fullAmbientNormalize data
      isOpen_ambientSphereOpen (incl).contMDiff contMDiffOn_fullAmbientNormalize hJs
  have hXH : ContDiffOn ℝ ∞ Fjet (univ ×ˢ ambientSphereOpen (D := D)) :=
    Coefficients.contDiffOn_parameterAmbientHamiltonian incl fullAmbientNormalize data
      hform (incl).contMDiff contMDiffOn_fullAmbientNormalize
      (translatedData_jointSmooth_hamiltonian Kplus Kminus bplus bminus)
  obtain ⟨hG,hF⟩ := Coefficients.contDiffOn_jointCoefficients (readParam B) endClock
    (increment_read_smooth W forward T₀ B) endClock_smooth hJ hXH
  let embed := fun x : Jet × (Fibre × ℝ) ↦ pt x
  have hsm : ContDiff ℝ ∞ embed :=
    ((contDiff_const.add contDiff_snd.snd).prodMk contDiff_const).prodMk
      (contDiff_fst.prodMk contDiff_snd.fst)
  have he : MapsTo embed (U ×ˢ ball 0 r)
      (Coefficients.jointDomain (readParam B) (ambientSphereOpen (D := D))) := by
    intro x hx
    refine (increment_domain W forward T₀ B _ _).mpr (hDom ⟨hx.1,?_⟩)
    exact mem_ball_zero_iff.mpr ((norm_fst_le x.2).trans_lt (mem_ball_zero_iff.mp hx.2))
  exact ⟨U,r,hU,hKU,hr,hrle,hDom,hG.comp hsm.contDiffOn he,hF.comp hsm.contDiffOn he⟩

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
