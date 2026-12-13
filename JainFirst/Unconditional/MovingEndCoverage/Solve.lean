module

public import JainFirst.Unconditional.MovingEndCoverage.Bounds
public import JainFirst.Unconditional.MovingEndInverse.PhysicalPhase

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

/-! Uniform uniqueness on the actual physical slice, with a second uniqueness test that only uses the values of the displacement and parameter. -/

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

local instance coverageSolveLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance coverageSolveFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance coverageSolveProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance coverageSolveJet : ProperSpace Jet := by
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

open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

def EndEquation.Corrected {B : EndBounds (D := D)} {P : C(Square,Target)}
    (E : Equation B P) (V : Point → Fibre ≃L[ℝ] Fibre)
    (J₀ : InteriorPhaseTest Fibre) (a M ρ η : ℝ)
    (x : StripW1p δ E.planes 4 × ℝ) : Prop :=
  x.1 ∈ E.tube.region ∧ x.2 ∈ Ioo (-1 : ℝ) 1 ∧
  ∃ phase : StripW1p δ E.planes 4 →L[ℝ] ℝ,
    (∀ y, phase y = ∫ z, J₀.cutoff (z+(a,0)) * (Real.exp (-δ * |z.1|) *
      J₀.covector (V (z+(a,0)) ((E.tube.frame 0 z).symm (y.val z).1))) ∂ν) ∧
    HasPhysicalJointInverse phase (fderiv ℝ E.sectionMap 0) M ∧
    JointCorrection E.sectionMap phase (EndEquation.atPoint W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E) M ρ η x

theorem solve_joint (hform : form.IsNondegenerate) (hδ : 0 ≤ δ)
    {M : ℝ} (hM : 0 < M) :
    ∃ ρ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ {P : C(Square,Target)} (E : Equation B P)
      (V : Point → Fibre ≃L[ℝ] Fibre) (J₀ : InteriorPhaseTest Fibre) (a : ℝ),
      EndEquation.sliced W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E V J₀ a M →
      2 * M * ‖E.sectionMap 0‖ ≤ ρ →
        ∃ x, EndEquation.Corrected W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E V J₀ a M ρ η x := by
  obtain ⟨r,hr,hB,hr₁,C,hC,k,hk,H⟩ :=
    joint_control W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c B hform hδ
  obtain ⟨ρ,hρ,hρ',η,hη,_,h⟩ :=
    joint_zero («J» := (Fibre × ℝ) × Fibre × Fibre) (V := Fibre × ℝ)
      («Y» := Fibre) (p := 4) (μ := ν) hr hC hk hM
  refine ⟨ρ,hρ,η,hη,?_⟩
  rintro P E V J₀ a ⟨phase,hphase,hi⟩ he
  let _ : CompleteSpace (StripW1p δ E.planes 4) := Submodule.topologicalClosure.completeSpace _
  obtain ⟨x,hx⟩ := h _ _ _ _ (H E) phase hi he
  have hh (z : Point) : ‖(E.tube.fullBoundedValue x.1 z,x.2)‖ ≤ C*ρ :=
    ((H E).bound z x).trans (mul_le_mul_of_nonneg_left hx.2.2.2.1 hC.le)
  refine ⟨x,?_,?_,phase,hphase,hi,hx⟩
  · rw [E.tube.region_eq_fullBoundedValue_preimage,E.radius]
    apply mem_ball_zero_iff.mpr
    refine lt_of_le_of_lt ?_ (hρ'.trans hB)
    apply (BoundedContinuousFunction.norm_le (mul_nonneg hC.le hρ.le)).mpr
    exact fun z ↦ (_root_.norm_fst_le (E.tube.fullBoundedValue x.1 z,x.2)).trans (hh z)
  · apply abs_lt.mp
    rw [← Real.norm_eq_abs]
    exact ((_root_.norm_snd_le (E.tube.fullBoundedValue x.1 0,x.2)).trans (hh 0)).trans_lt (hρ'.trans_le hr₁)

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
