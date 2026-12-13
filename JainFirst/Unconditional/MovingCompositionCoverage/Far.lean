module

public import JainFirst.Unconditional.MovingCompositionCoverage.Branch
public import JainFirst.Unconditional.MovingCompositionCoverage.Compare
public import JainFirst.Unconditional.MovingCompositionCoverage.Exhaust
public import JainFirst.Unconditional.MovingCompositionCoverage.Density
public import JainFirst.Unconditional.MovingEndInverse.ReadFar
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.LocalGradient
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ConcentrationSelection
import all JainFirst.Pairwise.NativeRelativeContinuationMovingRelative
public import JainFirst.Unconditional.MovingCompositionFrames.Retained

/-! The two prescribed levels control every part of the original strip. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open MeasureTheory
open scoped ENNReal
open JainFirst.Private.OriginalCompositionHeldSingleRestoration
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Unconditional.CylindricalEndData.Selection
  JainFirst.Unconditional.CylindricalRegularity.Aligned
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalEdgeFirst
open JainFirst.Pairwise.NativeRelativeContinuationMoving
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.StageGluing.Frames.Transport
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
open JainFirst.Unconditional.ContinuationEquationContinuity
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Validation.CompositionAugmentedCoefficients
open JainFirst.Validation.CompositionAugmentedWholeJets
open JainFirst.Validation.CompositionRestoredRows
open JainFirst.Validation.CompositionHeldInput

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1200
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 14000000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Λ" => HilbertParameters

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "DartR" => RemainingDart edge
local notation "Target" => (CobordismFixedBoundaryAmbient (DartR → UnitSphere))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel DartR))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (DartR → Vec3))
local notation "J" => (Bool ⊕ DartR)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Clock" => ((ℝ × ℝ) × (ℝ × ℝ))
local notation "R2" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R2 × R2)) × (DartR → R2))
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "F" => (Clock × (ℝ × (ℝ × Base)))
local notation "incl" => (cobordismFixedBoundary_fullAmbientInclusion DartR)

local instance coverageFarTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance coverageFarTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) axes U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR axes U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)


local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "Track" => JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB axes


local notation "RoundTrack" d:max => lowerTrack G edge hRef Up hUp WB axes d
local notation "P₀" => originalHeightData hRef Up hUp axes (∅, false)
local notation "Jlow" d:max => lowerEmbedding G φ edge P₀ (profile_smooth WB d 0 chordStart)
local notation "Jup" => upperEmbedding edge hR s
local notation "Jet" => (F × (Point →L[ℝ] F))

local instance coverageFarBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxSize 1024 in
local instance coverageFarJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet
local notation "ChartModel" => BoundaryCoordinates (Module.finrank ℝ (ℝ × (V → Fin 3 → ℝ)))
local notation "Buffer" => (Set.prod (Set.Icc (-2 : ℝ) 2) (Set.Icc (0 : ℝ) 1))
variable (K : ∀ d : Bool, Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s axes (retainedData hQ W p s b) d)
    (a : Bool → HilbertParameters) (δ : ℝ)
local notation "Pairs" d:max => RigidPairs hQ W s p b K a δ d
local notation "Reg" d:max => SelectedMovingFamilyRegularWithGeometry hQ W s p b (K d) δ (a d)
set_option quotPrecheck false
local notation "High" => (upperBrane edge hR s).support
local notation "S₀" => JainFirst.Floer.closedStrip
local notation "ν" => (volume.restrict JainFirst.Floer.openStrip : Measure Point)
local notation "Problem" d:max c:max T:max => translatedData (K d).family (K (!d)).family
  (a d) (a (!d)) T c
local notation "Middle" j:max => sphereCoords ((j).1.val chordStart)
local notation "Left" j:max => (j).2.2.2.1.val.map
local notation "Right" j:max => (j).2.2.2.2.val.map

local instance coverageFarL4 : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩


open JainFirst.Unconditional.ContinuationBreakingTraces
  JainFirst.Unconditional.MovingCompositionCoverage
  JainFirst.Pairwise.NativeSelectedContinuationSection
open Module

variable {d : Bool} {c : Λ × Λ} {j : RigidPairs hQ W s p b K a δ d}
  (Z : MovingFrames hQ W s p b K a δ d c j)


open JainFirst.Unconditional.ContinuationLimitUniqueness
  JainFirst.Unconditional.ContinuationChordMatching
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.MovingHomotopyLevels
  JainFirst.Unconditional.MovingEndInverse
  JainFirst.Pairwise.NativeRelativeContinuation

local notation "u₁" => j.2.2.2.1.val
local notation "u₂" => j.2.2.2.2.val
local notation "solution" t:max => ContinuationStrip (Problem d c t) ((RoundTrack d) t)
  (fun _ ↦ High) j.2.2.1.val j.2.1.val
local notation "dataAt" => (fun t ↦ Problem d c t)
local notation "extraAt" => fullPaths hQ W s p b

theorem MovingFrames.whole_distance (he : edge ∉ s)
    (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) (ht : Tendsto T atTop atTop)
    (v : ∀ n, solution (T n))
    (hleft : SmoothReading (I := Model) (fun n ↦ (v n).map) (fun n ↦ -T n) (Left j))
    (hright : SmoothReading (I := Model) (fun n ↦ (v n).map) T (Right j))
    (henergy : Tendsto (fun n ↦ (v n).energy) atTop (𝓝 ((u₁).energy + (u₂).energy))) :
    Tendsto (fun n ↦ dist (v n).map (Z.preglue (T n))) atTop (𝓝 0) := by
  let i : HamiltonianChord Datum ((Track d) chordStart) High := by
    have hlow : j.2.2.1.val chordStart ∈ (Track d) chordStart := by
      have hh : j.2.2.1.val chordStart ∈ (Track (!(!d))) chordStart :=
        (nextStart hQ W s p b (!d) j.2.2.1).property.1
      rwa [Bool.not_not] at hh
    exact ⟨j.2.2.1.val,hlow,j.2.2.1.property.2⟩
  let e : Bool → Point → ℝ
    | false => continuationDensity ((K d).family.data (a d)) (Left j)
    | true => continuationDensity ((K (!d)).family.data (a (!d))) (Right j)
  have hi : ∀ k, IntegrableOn (e k) S₀ := by
    rintro (_|_)
    · exact continuationDensity_integrable_closed u₁
    · exact continuationDensity_integrable_closed u₂
  have hj : ∀ k, ∀ q ∈ JainFirst.Floer.openStrip,
      Tendsto (fun n ↦ continuationDensity (Problem d c (T n)) (v n).map
        (q+(transition T k n,0))) atTop (𝓝 (e k q)) := by
    intro k q hq
    cases k
    · refine density_of_reading (D := dataAt ∘ T) (low := (RoundTrack d) ∘ T)
        (x := fun _ ↦ j.2.2.1.val) (y := fun _ ↦ j.2.1.val)
        v u₁ hleft hq (Eventually.of_forall fun n y ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [translatedData_sameComplexStructure,(K d).family.sameComplexStructure (a d)]
      change (ContinuationData.ofStripData Datum).complexStructure.tangentEndomorphism
        ((q.1 + -T n,q.2 + 0),y) = _
      rw [add_zero,NativeRelativeContinuation.ofStripData_structure Datum,
        NativeRelativeContinuation.ofStripData_structure Datum q]
    · refine density_of_reading (D := dataAt ∘ T) (low := (RoundTrack d) ∘ T)
        (x := fun _ ↦ j.2.2.1.val) (y := fun _ ↦ j.2.1.val)
        v u₂ hright hq (Eventually.of_forall fun n y ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [translatedData_sameComplexStructure,(K (!d)).family.sameComplexStructure (a (!d))]
      change (ContinuationData.ofStripData Datum).complexStructure.tangentEndomorphism
        ((q.1 + T n,q.2 + 0),y) = _
      rw [add_zero,NativeRelativeContinuation.ofStripData_structure Datum,
        NativeRelativeContinuation.ofStripData_structure Datum q]
  have hE := two_exhaust (D := dataAt ∘ T) (lower := (RoundTrack d) ∘ T)
    (x := j.2.2.1.val) (y := j.2.1.val) v (transition T) (transitions_separated ht)
    hi hj (by
      rw [show (∫ q in S₀, e false q) = (u₁).energy from continuation_integral_closed_eq_energy u₁,
          show (∫ q in S₀, e true q) = (u₂).energy from continuation_integral_closed_eq_energy u₂]
      exact henergy)
  obtain ⟨B,hB⟩ := henergy.bddAbove_range
  have hn := full_paths_between hQ W s p b (K d) (K (!d)) (a d) (a (!d)) c he hT
    (input := i) (output := j.2.1) v (B := B) (fun n ↦ hB (mem_range_self n))
    (two_centres (transition T)) two_index hE (selects_transitions T)
  obtain ⟨ψ,Q₀,Q₁,hc,ho,hl,hh,hg⟩ := Z.splice
  refine preglue_distance (D := dataAt ∘ T) (l := (RoundTrack d) ∘ T) (h := fun _ _ ↦ High)
    v j.1 (retainedData_hamiltonian_zero hQ W s p b) u₁ u₂ Z.preglue
    ψ Q₀ Q₁ hc ho hl hh hg T ht hleft.values hright.values
    (finite_fullPaths hQ W s p b he)
    (mem_fullPaths hQ W s p b d false j.2.1) (mem_fullPaths hQ W s p b d true j.1)
    (mem_fullPaths hQ W s p b (!d) true j.2.2.1) ?_
  intro ε hε
  obtain ⟨R,hR⟩ := hn ε hε
  refine ⟨R, ?_⟩
  filter_upwards [hR] with n hn' r hr₀ hr₁
  exact hn' r (by rintro (_|_); exact hr₀; exact hr₁)

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
