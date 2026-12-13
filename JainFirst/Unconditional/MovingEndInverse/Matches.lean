module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndInverse.Fixed
public import JainFirst.Unconditional.MovingEndFrames.Readout
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! The two frozen coefficients are those of the native member on the same local tube. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeSelectedContinuationSection
  NativeCylindricalSelectedComparison NativeRelativeContinuationSection
  NativeRelativeContinuationMoving.Readout
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4096
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 240000

local instance breakingMatchLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance breakingMatchFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance breakingMatchProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance breakingMatchJet : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {B : EndBounds (D := D)} {P : C(ChordInterval × ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere))}
  (C : EndCoefficients W forward T₀ Kplus Kminus bplus bminus c B)
  (E : EndEquation W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c B P)


theorem EndCoefficients.feature_mem (q : Square) : E.features q ∈ C.fixed.featureSet := by
  rw [C.set_eq]
  exact EndChart.features_range W forward j₀ j₁ K₀ T₀ δ E.toEndChart q

theorem EndCoefficients.matches
    (z : Point) (hz : z ∈ openStrip) (x : Fibre) (hx : x ∈ ball (0:Fibre) C.fixed.radius) :
    let S := E.tube.shrink C.fixed.radius C.fixed.radius_pos (C.radius_le.trans_eq E.radius.symm)
    let χ := stripMap E.features
    let p : Jet × Fibre := ((χ z,fderivWithin ℝ χ S₀ z),x)
    C.fixed.principal p = S.continuationPrincipalInFrame (Datum T₀) z x ∧
    C.fixed.zeroth p = S.continuationZerothResidualInFrame (Datum T₀) z x := by
  let S := E.tube.shrink C.fixed.radius C.fixed.radius_pos (C.radius_le.trans_eq E.radius.symm)
  let χ := stripMap E.features
  have hRead (w : Point) (hw : w ∈ S₀) (v : Fibre) (hv : v ∈ ball (0:Fibre) S.radius) :
      (Read B) (χ w,v) = incl (S.tube (w,v)) :=
    E.read w hw v (ball_subset_ball (C.radius_le.trans_eq E.radius.symm) hv)
  have hi := C.fixed.readout_injective_ball (χ z)
    (EndCoefficients.feature_mem W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c C E (stripParameter z.1,chordParameter z.2)) x hx
  rw [C.read] at hi
  have ht := moving_exact_local_tails Kplus Kminus bplus bminus T₀
    (show T₀ ∈ Ioo (T₀-1) (T₀+1) from ⟨by linarith,by linarith⟩) c
  have hCap (w : Point) (y : Target) :
      (Datum T₀).hamiltonian ((continuationBoundedLength (|T₀|+2) w.1,w.2),y) =
        (Datum T₀).hamiltonian (w,y) ∧
      (Datum T₀).complexStructure.tangentEndomorphism
        ((continuationBoundedLength (|T₀|+2) w.1,w.2),y) =
        (Datum T₀).complexStructure.tangentEndomorphism (w,y) :=
    (Datum T₀).coefficients_at_boundedLength (P := A) (Q := A)
      (R := |T₀|+2) (by positivity)
      ⟨fun s hs ↦ ht.hamiltonian s (Or.inl hs),fun s hs ↦ ht.complexStructure s (Or.inl hs)⟩
      ⟨fun s hs ↦ ht.hamiltonian s (Or.inr hs),fun s hs ↦ ht.complexStructure s (Or.inr hs)⟩ w y
  rw [C.principal,C.zeroth]
  exact Coefficients.parameterCoefficients_match_native (Read B) endClock S
    incl fullAmbientNormalize isOpen_ambientSphereOpen (incl).contMDiff contMDiffOn_fullAmbientNormalize
    (fun y _ ↦ inclusion_mem_ambientSphereOpen y) fullAmbientNormalize_inclusion
    familyD χ E.features_smooth (endReadout_smooth W forward T₀ B.smooth) (|T₀|+2)
    E.clock hRead (T₀,c) hCap hz hx hi

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
