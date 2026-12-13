module

public import JainFirst.Unconditional.MovingEndCoverage.Solve
public import JainFirst.Unconditional.MovingEndCoverage.NegativeOffset
public import JainFirst.Unconditional.MovingEndCoverage.PositiveOffset
public import JainFirst.Unconditional.MovingEndInverse.Family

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

/-! Choose the correction once on one tail. Its member is read at the solved value of the parameter, with the original phase and no further normalization. -/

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

local instance coverageTailLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance coverageTailFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance coverageTailProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance coverageTailJet : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet



local notation "Lo" => (fun q ↦ cobordismFixedBoundaryLower (profile W forward T₀ q) K₀)
local notation "Hi" => (fun _ : ChordInterval ↦ range j₁)
set_option quotPrecheck false in
local notation "LBr" => (fun q : ChordInterval ↦
  (cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
    ((relativeContinuationTubeGauge W forward 0 T₀).action (q,chordStart)))
set_option quotPrecheck false in
local notation "HBr" => (fun q : ChordInterval ↦
  (cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
    ((relativeContinuationTubeGauge W forward 0 T₀).action (q,chordFinish)))

open NativeSelectedContinuationReadoutDraft Native.StripAnalysis Native.Slice.Block
open NativeSelectedContinuationReadoutDraft.BreakingNeck
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Unconditional.MovingCompositionInverse

open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationEndJets

local notation "Retained" => EndFamilyAt W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c

open JainFirst.Unconditional.MovingEndCoverage
set_option quotPrecheck false


variable {f g : C(ChordInterval × ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere))}
    {U : ℝ → C(ChordInterval × ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere))}
    {r : ℝ → ℝ} (X : EndFamilyAt W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c f g U r)

local notation "corr" => (EndEquation.Corrected W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c)
local notation "estimateAt" => (EndFamilyAt.estimate W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c X)

structure EndTail (V : Point → Fibre ≃L[ℝ] Fibre)
    (J₀ : InteriorPhaseTest Fibre) (side : Bool) (M : ℝ) where
  start : ℝ
  start_le : X.start ≤ start
  ρ : ℝ
  ρ_pos : 0 < ρ
  η : ℝ
  η_pos : 0 < η
  state : ∀ R, ∀ h : start ≤ R,
    StripW1p δ (X.equation R (start_le.trans h)).planes 4 × ℝ
  corrected : ∀ R h, corr (X.equation R (start_le.trans h))
    V J₀ (breakingShift side R) M ρ η (state R h)
  positive : ∀ R h, 0 < T₀+(state R h).2
  small : ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ h : start ≤ R, ‖state R h‖ < ε

local notation "tailOf" => (EndTail W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c X)

theorem EndFamilyAt.tail (hω : form.IsNondegenerate) (hδ : 0 ≤ δ)
    (V : Point → Fibre ≃L[ℝ] Fibre) (J₀ : InteriorPhaseTest Fibre)
    (side : Bool) {M : ℝ} (hM : 0 < M)
    (hi : ∀ᶠ R in atTop, estimateAt V J₀ side M R)
    (hs : ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ h : X.start ≤ R, ‖(X.equation R h).sectionMap 0‖ < ε) :
    Nonempty (tailOf V J₀ side M) := by
  obtain ⟨ρ,hρ,η,hη,H⟩ := solve_joint W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c X.bounds hω hδ hM
  have hp : 0 < 2*M := by positivity
  have hh : ∀ᶠ R in atTop, ∃ (h : X.start ≤ R)
      (x : StripW1p δ (X.equation R h).planes 4 × ℝ),
      corr (X.equation R h) V J₀ (breakingShift side R) M ρ η x ∧
        0 < T₀+x.2 ∧ ‖x‖ ≤ 2*M*‖(X.equation R h).sectionMap 0‖ := by
    filter_upwards [hi,hs (min ρ T₀ / (2*M)) (div_pos (lt_min hρ X.positive) hp)]
      with R hi' hs'
    obtain ⟨h,h'⟩ := hi'
    obtain ⟨hρ',ht⟩ := lt_min_iff.mp ((lt_div_iff₀' hp).mp (hs' h))
    obtain ⟨x,hx⟩ := H (X.equation R h) V J₀ (breakingShift side R) h' hρ'.le
    refine ⟨h,x,hx,?_⟩
    obtain ⟨_,_,_,_,_,hsol⟩ := hx
    have hn := hsol.2.2.1
    have hσ := (_root_.norm_snd_le x).trans_lt (hn.trans_lt ht)
    rw [Real.norm_eq_abs] at hσ
    exact ⟨by linarith [(abs_lt.mp hσ).1],hn⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 hh
  choose hstart u hu using hN
  refine ⟨N,hstart N le_rfl,ρ,hρ,η,hη,u,fun R h ↦ (hu R h).1,
    fun R h ↦ (hu R h).2.1,?_⟩
  intro ε hε
  filter_upwards [hs (ε/(2*M)) (div_pos hε hp)] with R hR h
  exact (hu R h).2.2.trans_lt ((lt_div_iff₀' hp).mp (hR _))

variable {X}
  {V : (ℝ × ℝ) → ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (D → EuclideanSpace ℝ (Fin 2))) ≃L[ℝ]
    ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) × (D → EuclideanSpace ℝ (Fin 2)))}
  {J₀ : InteriorPhaseTest ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) × (D → EuclideanSpace ℝ (Fin 2)))}
  {side : Bool} {M : ℝ}
  (Q : EndTail W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c X V J₀ side M)

def EndTail.length (R : ℝ) (h : Q.start ≤ R) := T₀ + (Q.state R h).2

def EndTail.read (R : ℝ) (h : Q.start ≤ R) : C(Square,Target) :=
  (relativeMovingTube W forward (X.equation R (Q.start_le.trans h)).tube T₀
    (T₀+(Q.state R h).2)).map (Q.state R h).1

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
