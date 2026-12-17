module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndInverse.Located
public import JainFirst.Unconditional.MovingEndInverse.IndexAt
public import JainFirst.Unconditional.MovingEndInverse.Variation
public import JainFirst.Unconditional.MovingEndInverse.Location
public import JainFirst.Unconditional.MovingEndInverse.JointGauge
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceTransport
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingCoefficients
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMoving
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingTube
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! Index and uniform-model input from the original joint section, with the relative parameters frozen. -/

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
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

local instance breakingModelLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance breakingModelFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance breakingModelProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance breakingModelJet : ProperSpace Jet := by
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


open NativeSelectedContinuationReadoutDraft Native.StripAnalysis
variable {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {t : ℝ} {D₀ : ContinuationData form}
  {u : ContinuationStrip D₀ (fun q ↦ cobordismFixedBoundaryLower (profile W forward t q) K₀)
    (fun _ ↦ range j₁) input output}
  (C : MovingReferenceReadout W forward j₀ j₁ K₀ t u δ)

local notation "Tube" => relativeMovingTube W forward C.tube t T₀
local notation "State" => StripW1p δ C.planes 4
local notation "Img" => FrameImage Fibre Ambient (Feature × Fibre)
local notation "Reader" => (fun b : Feature × Fibre ↦
  relativePhysicalReadout W forward t C.clock C.readout (T₀,b))

open JainFirst.Unconditional.ContinuationActualIndexAttachment
open JainFirst.Unconditional.MovingEndInverse Native.Slice.Block

theorem MovingReferenceReadout.model
    (hω : form.IsNondegenerate) (hδ : 0 ≤ δ)
    (hT : T₀ ∈ Ioo (t-1) (t+1)) (x : State)
    (Ψ : State × Param → Y) (hs : ContDiffOn ℝ ∞ Ψ (C.tube.region ×ˢ univ))
    (hr : ∀ y ∈ C.tube.core, ∀ p ∈ movingNeckNeighborhood t,
      (Ψ (y,p) : Point → Fibre) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        (relativeMovingTube W forward C.tube t p.1).frame y z
          (continuationNativeResidual (familyD p)
            ((relativeMovingTube W forward C.tube t p.1).map y) z))
    (hx : x ∈ C.tube.region)
    (v : ContinuationStrip (Datum T₀) Lo Hi input output)
    (he : (Tube).map x = v.map) (hEnd : ContinuationStripFullEndJets v δ)
    (C' : MovingReferenceReadout W forward j₀ j₁ K₀ T₀ v δ)
    {L : StripW1p δ C'.planes 4 →L[ℝ] Y}
    (hL : IsPhysicalState (relativeMovingTube W forward C'.tube T₀ T₀) (Datum T₀) L)
    (hf : L.IsFredholm) :
    let T := fderiv ℝ (fun p : State × ℝ ↦ Ψ (p.1,(p.2,c))) (x,T₀)
    T.IsFredholm ∧ T.index = L.index + 1 ∧
    (L.index = -1 → Surjective T →
      ∃ (M : StripLocation incl (Feature × Fibre) δ v LBr HBr) (f : ℝ → Y),
        ParameterObservation W forward T₀ δ Kplus Kminus bplus bminus c M.tube M.state f ∧
          ((stripJetOperator 0 M.planes 4 (stripSmoothWeightSpliceSymbol M.coefficient δ)).coprod
            ((stripWeightTargetGauge (V := Fibre) δ 4).toContinuousLinearMap.comp (fderiv ℝ f 0))).IsInvertible) := by
  intro T
  have hData := MovingReferenceReadout.adopt W forward j₀ j₁ K₀ T₀ δ
    C hδ hT x hx v he hEnd
  have hc : x ∈ C.tube.core := hData.1
  have hb := hData.2.1
  refine hData.2.2.elim ?_
  intro g hg
  have hsym := MovingReferenceReadout.adopt_symbol W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c
    C hω hδ hT x Ψ hs hr hc hb
  refine hsym.elim ?_
  intro N hsymb
  have hN := hsymb.1
  have hD := hsymb.2.1
  have hds := hsymb.2.2
  have hsI := MovingReferenceReadout.same_index W forward j₀ j₁ K₀ T₀ δ
    C hω hδ x hc v he hEnd C' (L := L) hL hf (g := g)
    (q := fun z ↦ (C.feature z,(Tube).fullBoundedValue x z)) hg (N := N) hN
  have hFred := hsI.1
  have hi := hsI.2
  have hx' : (x,(T₀,c)) ∈ C.tube.region ×ˢ (univ : Set Param) := ⟨hx,mem_univ _⟩
  have hn : C.tube.region ×ˢ (univ : Set Param) ∈ 𝓝 (x,(T₀,c)) :=
    (C.tube.region_isOpen.prod isOpen_univ).mem_nhds hx'
  have hd : DifferentiableAt ℝ Ψ (x,(T₀,c)) := (hs.contDiffAt hn).differentiableAt (by simp)
  have hj := (slice_length_derivative Ψ x T₀ c hd).2
  have hobs := member_observation W forward T₀ δ Kplus Kminus bplus bminus c C.tube t hT x hx
    (fun σ ↦ Ψ (x,(T₀+σ,c))) (slice_length_derivative Ψ x T₀ c hd).1
    (fun σ hσ ↦ hr x hc (T₀+σ,c) hσ)
  let f (σ : ℝ) := Ψ (x,(T₀+σ,c))
  have ht : T = (stripJetOperator δ C.planes 4 N).coprod (fderiv ℝ f 0) :=
    hj.trans (congrArg (fun A : State →L[ℝ] Y ↦ A.coprod (fderiv ℝ f 0)) hD)
  rw [ht]
  have hjI := member_joint_index N (fderiv ℝ f 0) hFred
  have hfj := hjI.1
  have hij := hjI.2
  refine ⟨hfj,hij.trans (congrArg (· + 1) hi),?_⟩
  intro hi' hon
  exact MovingReferenceReadout.located_joint W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c C x hc v he
    (g := g) (q := fun z ↦ (C.feature z,(Tube).fullBoundedValue x z)) hg (N := N) hN hds
    f hobs hFred (hi.trans hi') hon

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
