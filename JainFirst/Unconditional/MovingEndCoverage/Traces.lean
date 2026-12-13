module

public import JainFirst.Unconditional.MovingEndCoverage.Tube
public import JainFirst.Unconditional.MovingEndInverse.Framed

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndInverse.Fields
import all JainFirst.Unconditional.ContinuationBreakingFrames.Restored
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! A uniform radius for both side conditions in the original reference equation. -/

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

local instance coveringTracesLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance coveringTracesFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance coveringTracesProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance coveringTracesJet : ProperSpace Jet := by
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

variable {B : EndBounds (D := D)} {P : C(ChordInterval × ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere))}
  (C : EndCoefficients W forward T₀ Kplus Kminus bplus bminus c B)
  (E : EndEquation W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c B P)



open JainFirst.Unconditional.ContinuationEquationContinuity
  JainFirst.Unconditional.ContinuationBreakingTraces

variable (hj₀ : ∀ q, range j₀ = cobordismFixedBoundaryLower (profile W forward 0 q) K₀)
    (hδ : 0 ≤ δ) (input output : C(ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere)))
    (hEnds : ∀ t, P (chordStart,t) = output t ∧ P (chordFinish,t) = input t)
    {Q : C(ChordInterval × ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere))}
    (L : EndEquation W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c B Q)
    (hl : ∀ t, Q (chordStart,t) = output t ∧ Q (chordFinish,t) = input t)

set_option quotPrecheck false
local notation "frameAt" M:max h:max =>
  (EndCoefficients.framed W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c C M
    hj₀ hδ input output h)


open JainFirst.Unconditional.MovingEndCoverage
  JainFirst.Pairwise.NativeRelativeContinuationMoving
open Module

theorem boundary_clock {z : Point} (hz : z ∈ S₀) :
    relativeFiniteClock forward 0 (T₀,endClock (stripMap E.features z)) =
      sectionGaugeClock forward 0 T₀ (stripParameter z.1,chordParameter z.2) := by
  rw [← relativeFiniteClock_eq_sectionGaugeClock forward 0 T₀ hz,E.clock z hz]
  by_cases h : z.1 ∈ sourceTails (|T₀|+2)
  · have hb : continuationBoundedLength (|T₀|+2) z.1 ∈ sourceTails (|T₀|+2) := by
      rcases h with h|h
      · exact Or.inl (continuationBoundedLength_le_left (by positivity) h)
      · exact Or.inr (le_continuationBoundedLength_right (by positivity) h)
    have ht : T₀ ∈ Ioo (T₀-1) (T₀+1) := by constructor <;> linarith
    simp only [relativeFiniteClock, moving_compactClock_local_tails forward T₀ ht h,
      moving_compactClock_local_tails forward T₀ ht hb,compactClock_zero]
  · have hl : -(|T₀|+2) ≤ z.1 := le_of_not_ge (fun h' ↦ h (Or.inl h'))
    have hu : z.1 ≤ |T₀|+2 := le_of_not_ge (fun h' ↦ h (Or.inr h'))
    rw [continuationBoundedLength_eq_of_mem ⟨hl,hu⟩]

theorem reference_traces (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁)) :
    ∃ r > (0:ℝ), r ≤ C.fixed.radius ∧
      ∀ {p : C(Square,Target)} (M : Equation B p)
        (he : ∀ t, p (chordStart,t) = output t ∧ p (chordFinish,t) = input t),
        (∀ s, ∀ w ∈ ball (0:Fibre) r,
          (frameAt M he).tube.tube ((s,0),w) ∈ (Lo) (stripParameter s) ↔
            w ∈ (frameAt M he).planes false s) ∧
        (∀ s, ∀ w ∈ ball (0:Fibre) r,
          (frameAt M he).tube.tube ((s,1),w) ∈ range j₁ ↔
            w ∈ (frameAt M he).planes true s) := by
  let L₀ := cobordismFixedBoundary_embeddingBrane j₀
  let L₁ := cobordismFixedBoundary_embeddingBrane j₁
  let _ : L₀.model.Boundaryless := inferInstanceAs I₀.Boundaryless
  let _ : L₁.model.Boundaryless := inferInstanceAs I₁.Boundaryless
  let _ : IsManifold L₀.model ∞ L₀.carrier := inferInstanceAs (IsManifold I₀ ∞ N₀)
  let _ : IsManifold L₁.model ∞ L₁.carrier := inferInstanceAs (IsManifold I₁ ∞ N₁)
  obtain ⟨r₀,hr₀,h₀,H₀⟩ := end_trace_radius W forward T₀ (A := C.fixed) B C.set_eq C.read
    L₀ j₀.isSmoothEmbedding hc₀
  obtain ⟨r₁,hr₁,_,H₁⟩ := end_trace_radius W forward T₀ (A := C.fixed) B C.set_eq C.read
    L₁ j₁.isSmoothEmbedding hc₁
  refine ⟨min r₀ r₁,lt_min hr₀ hr₁,(min_le_left _ _).trans h₀,?_⟩
  intro p M he
  let S := frameAt M he
  constructor
  · intro s w hw
    let q := stripParameter s
    let τ := sectionGaugeClock forward 0 T₀ (q,chordStart)
    have hz : (s,(0:ℝ)) ∈ S₀ := by simp [JainFirst.Floer.closedStrip]
    have hτ : relativeFiniteClock forward 0 (T₀,endClock (stripMap S.features (s,0))) = τ := by
      have h := boundary_clock W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c M hz
      rw [chordParameter_zero_eq] at h
      exact h
    have hs : ∀ y, y ∈ (Lo) q ↔ planarGaugeMotion W (-τ) y ∈ L₀.support := by
      intro y
      have hneg : -τ = sectionGaugeClock forward T₀ 0 (q,chordStart) := by
        unfold τ sectionGaugeClock
        rw [← mul_neg,neg_sub]
      change _ ↔ _ ∈ range j₀
      rw [hj₀ q,hneg]
      exact (sectionGaugeMotion_lower_iff W forward T₀ 0 q y K₀).symm
    have hd := ((relativeContinuationTubeGauge W forward 0 T₀).action
      (q,chordStart)).isSmoothEmbedding_comp (by simp) j₀.isSmoothEmbedding
    have hdim : finrank ℝ (S.planes false s) = finrank ℝ L₀.modelSpace :=
      finrank_planes_false S ((LBr) q) hd.isEmbedding.injective
        (fun y ↦ hd.isImmersion.mfderiv_injective (by simp) y) s rfl
    exact H₀ S hz hτ (S.planes false s) hdim ((Lo) q) hs
      (fun v hv h ↦ S.lower_fibre s v hv h) w (ball_subset_ball (min_le_left _ _) hw)
  · intro s w hw
    let q := stripParameter s
    have hz : (s,(1:ℝ)) ∈ S₀ := by simp [JainFirst.Floer.closedStrip]
    have hτ : relativeFiniteClock forward 0 (T₀,endClock (stripMap S.features (s,1))) = 0 := by
      have h := boundary_clock W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c M hz
      rw [chordParameter_one_eq,sectionGaugeClock_upper] at h
      exact h
    have hd := ((relativeContinuationTubeGauge W forward 0 T₀).action
      (q,chordFinish)).isSmoothEmbedding_comp (by simp) j₁.isSmoothEmbedding
    have hdim : finrank ℝ (S.planes true s) = finrank ℝ L₁.modelSpace :=
      finrank_planes_true S ((HBr) q) hd.isEmbedding.injective
        (fun y ↦ hd.isImmersion.mfderiv_injective (by simp) y) s rfl
    exact H₁ S hz hτ (S.planes true s) hdim (range j₁)
      (fun y ↦ by rw [neg_zero,planarGaugeMotion_zero]; rfl)
      (fun v hv h ↦ S.upper_fibre s v hv h) w (ball_subset_ball (min_le_right _ _) hw)

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
