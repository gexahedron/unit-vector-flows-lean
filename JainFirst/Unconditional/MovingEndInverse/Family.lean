module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndInverse.PhysicalEstimate
public import JainFirst.Unconditional.MovingEndFrames.Family
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! Apply the estimate to the actual section at every sufficiently large physical length. -/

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

local instance breakingFamilyLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance breakingFamilyFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance breakingFamilyProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance breakingFamilyJet : ProperSpace Jet := by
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

/-- The only translation in the phase is by the full physical length,
with sign determined by the end being attached. -/
def EndFamilyAt.estimate {a b : C(Square,Target)} {U : ℝ → C(Square,Target)} {r : ℝ → ℝ}
    (X : Retained a b U r) (V : Point → Fibre ≃L[ℝ] Fibre)
    (J₀ : InteriorPhaseTest Fibre) (side : Bool) (k R : ℝ) : Prop :=
  ∃ h : X.start ≤ R, EndEquation.sliced W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c (X.equation R h)
    V J₀ (breakingShift side R) k

theorem EndFamilyAt.estimate_mono {a b : C(Square,Target)} {U : ℝ → C(Square,Target)} {r : ℝ → ℝ}
    (X : Retained a b U r) (V : Point → Fibre ≃L[ℝ] Fibre)
    (J₀ : InteriorPhaseTest Fibre) (side : Bool) {k k' R : ℝ} (h : k ≤ k')
    (he : EndFamilyAt.estimate W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c X V J₀ side k R) :
    EndFamilyAt.estimate W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c X V J₀ side k' R := by
  obtain ⟨hl,phase,hphase,e,he',hb⟩ := he
  exact ⟨hl,phase,hphase,e,he',hb.trans h⟩

theorem EndFamilyAt.large
    (hj₀ : ∀ q, range j₀ = cobordismFixedBoundaryLower (profile W forward 0 q) K₀)
    (hδ : 0 ≤ δ) (side : Bool)
    {i o : C(ChordInterval,Target)} (w : ContinuationStrip (Datum T₀) Lo Hi i o)
    (M : StripLocation incl (Feature × Fibre) δ w LBr HBr) (f : ℝ → Y)
    (hF : ParameterObservation W forward T₀ δ Kplus Kminus bplus bminus c M.tube M.state f)
    (hω : form.IsSymplectic)
    {L₀ L₁ : Set Target} (g : HamiltonianChord A L₀ L₁)
    (L H : BraneData I Target) [L.model.Boundaryless] [H.model.Boundaryless]
    (hl : hω.isNondegenerate.IsLagrangianEmbedding L.model L.embedding)
    (hu : hω.isNondegenerate.IsLagrangianEmbedding H.model H.embedding)
    (hl' : L.support = L₀) (hu' : H.support = L₁)
    {gap : ℝ} (hg : δ < gap)
    (hSpec : EndSpectralRealization A L H (fun _ x ↦ x) g gap)
    (he : stable (Datum T₀) A Lo Hi LBr HBr L H)
    (h₀ : ∀ t y, A.hamiltonian (t,y) = 0)
    {x y : HamiltonianChord A L₀ L₁} (u : Strip A x y)
    (V : StripLocation incl Base δ u.toContinuation (fun _ ↦ L) (fun _ ↦ H))
    (J₀ : InteriorPhaseTest Fibre)
    (hrec : SignedRecovery side hδ J₀ (stripJetOperator 0 V.planes 4
      (stripDirectionalSymbol V.coefficient (breakingSlope side δ))))
    (hj : ((stripJetOperator 0 M.planes 4 (stripSmoothWeightSpliceSymbol M.coefficient δ)).coprod
      ((stripWeightTargetGauge (V := Fibre) δ 4).toContinuousLinearMap.comp (fderiv ℝ f 0))).IsInvertible)
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (C : ChordFlowCoordinates A L₀ L₁ g.val Z)
    {D₀ D₁ : ContinuationData form} {i' o' : C(ChordInterval,Target)}
    {A₀ A₁ B₀ B₁ : ChordInterval → Set Target}
    (a : ContinuationStrip D₀ A₀ A₁ g.val o')
    (b : ContinuationStrip D₁ B₀ B₁ i' g.val)
    (huv : ContinuationStripFullEndJets a δ) (hvv : ContinuationStripFullEndJets b δ)
    (ha : a.map = if side then w.map else u.map)
    (hb : b.map = if side then u.map else w.map)
    {U : ℝ → C(Square,Target)} {r : ℝ → ℝ}
    (X : Retained a.map b.map U r)
    (hEnds : ∀ᶠ R in atTop, ∀ t,
      U R (chordStart,t) = o' t ∧ U R (chordFinish,t) = i' t)
    (hsp : spliced side C a.map b.map (fun R ↦ U (2*R))) :
    ∃ k > (0 : ℝ), ∀ᶠ R in atTop, EndFamilyAt.estimate W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c
      X (V.tube.frame V.state) J₀ side k R := by
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.1 hEnds
  let t (R : ℝ) := max (max r₀ X.start) (2*R)
  have ht (R : ℝ) : X.start ≤ t R := le_trans (le_max_right _ _) (le_max_left _ _)
  have ht' (R : ℝ) : r₀ ≤ t R := le_trans (le_max_left _ _) (le_max_left _ _)
  have ht'' : ∀ᶠ R in atTop, t R = 2*R := by
    filter_upwards [eventually_ge_atTop (max r₀ X.start / 2)] with R hR
    exact max_eq_right (by linarith : max r₀ X.start ≤ 2*R)
  let p := fun R ↦ U (t R)
  let E := fun R ↦ X.equation (t R) (ht R)
  have hsp' : spliced side C a.map b.map p := by
    filter_upwards [hsp,ht''] with R hR heq
    unfold p
    rw [heq]
    exact hR
  have hp : aligned side w.map u.map p :=
    aligned_of_spliced side (Z := C) (by rw [← ha,← hb]; exact hsp')
  obtain ⟨G⟩ := exists_end_coefficients W forward T₀ Kplus Kminus bplus bminus c
    hω.isNondegenerate X.bounds
  have hEnds' : ∀ R t, p R (chordStart,t) = o' t ∧ p R (chordFinish,t) = i' t :=
    fun R ↦ hr₀ _ (ht' R)
  let S := fun R ↦ EndCoefficients.framed W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c G (E R)
      hj₀ hδ i' o' (hEnds' R)
  have hs : ∃ N : NeckChart A g, small S side N :=
    small_of_spliced S side a b huv hvv C h₀ hsp'
  obtain ⟨k,hk,h⟩ := EndCoefficients.physical_estimate W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c
    G hj₀ hδ i' o' p E hEnds' side w M f hF hω g L H hl hu hl' hu' hg hSpec
    he h₀ u V J₀ hrec hj hp hs
  have h' : ∀ᶠ R in atTop, EndFamilyAt.estimate W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c
      X (V.tube.frame V.state) J₀ side k (2*R) := by
    filter_upwards [h,ht''] with R hR heq
    rw [← heq]
    refine ⟨ht R,?_⟩
    have he : breakingShift side (t R) = breakingShift side (2*R) := congrArg _ heq
    rw [he]
    exact hR
  obtain ⟨N,hN⟩ := eventually_atTop.1 h'
  refine ⟨k,hk,?_⟩
  filter_upwards [eventually_ge_atTop (2*N)] with R hR
  simpa only [show 2*(R/2) = R by ring] using hN (R/2) (by linarith)

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
