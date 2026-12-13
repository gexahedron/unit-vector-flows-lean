module

public import JainFirst.Unconditional.MovingCompositionCoverage.Tail
public import JainFirst.Unconditional.MovingCompositionFrames.Offset
public import JainFirst.Unconditional.MovingCompositionInverse.Application
public import JainFirst.Unconditional.MovingCompositionFrames.Retained

/-! Choose a recovered correction once for every sufficiently long neck before a sequence is supplied. -/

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

local instance coverageBranchTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance coverageBranchTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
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

local instance coverageBranchBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxSize 1024 in
local instance coverageBranchJetProper : ProperSpace Jet := by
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

local instance coverageBranchL4 : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩


open JainFirst.Unconditional.ContinuationBreakingTraces
  JainFirst.Unconditional.MovingCompositionCoverage
  JainFirst.Pairwise.NativeSelectedContinuationSection
open Module

variable {d : Bool} {c : Λ × Λ} {j : RigidPairs hQ W s p b K a δ d}
  (Z : MovingFrames hQ W s p b K a δ d c j)


open JainFirst.Native.StripAnalysis

namespace MovingFrames

variable {hQ W s p b K a δ} {j : RigidPairs hQ W s p b K a δ d}
  (u : MovingFrames hQ W s p b K a δ d c j)

/-- Each map on this tail is the readout of one zero of the original
section at parameter T. The uniqueness radii are fixed before T varies. -/
structure CorrectionTail where
  start : ℝ
  start_le : u.start ≤ start
  B : ℝ
  B_pos : 0 < B
  r : ℝ
  r_pos : 0 < r
  η : ℝ
  η_pos : 0 < η
  ρ : ℝ
  ρ_pos : 0 < ρ
  state : ∀ (T : ℝ) (h : start ≤ T), StripW1p δ (u.equation T (start_le.trans h)).planes 4
  capture : ∀ (T : ℝ) (h : start ≤ T),
    u.Captures B r η ρ T (start_le.trans h) (state T h)
  small : ∀ ε > (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∀ h : start ≤ T, ‖state T h‖ < ε

variable {u}

def CorrectionTail.read (q : u.CorrectionTail) (T : ℝ) (h : q.start ≤ T) :
    C(Square, Target) :=
  (u.equation T (q.start_le.trans h)).tube.map (q.state T h)

theorem CorrectionTail.unique (q : u.CorrectionTail)
    (T : ℝ) (h : q.start ≤ T)
    (y : StripW1p δ (u.equation T (q.start_le.trans h)).planes 4)
    (hy : y ∈ (u.equation T (q.start_le.trans h)).tube.region)
    (hz : (u.equation T (q.start_le.trans h)).sectionMap y = 0)
    (hn : ‖y‖ ≤ q.r) :
    y = q.state T h :=
  (q.capture T h).1.2.2.2.2 y hy hz (Or.inl hn)

end MovingFrames

theorem selected_correction_tail
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (hδ : 0 < δ) (hδ₁ : δ < 1) (he : edge ∉ s) (c : Λ × Λ) (d : Bool)
    (windows : RetainedSelectionWindows hQ W p δ)
    (hStage : SelectedStageParameterRegular hQ W windows s b)
    (hreg : ∀ e : Bool, Reg e)
    (u : MovingSelection hQ W s p b K a δ d c) (j : Pairs d) :
    Nonempty (u j).CorrectionTail := by
  obtain ⟨B,hB,N,_,hInv⟩ := selected_moving_composition_inverse hQ W s p b K a δ
    ordinaryAxes H aL hPacket hδ he c d windows hStage hreg u 3
  obtain ⟨κ,hκ,C,_,T₀,_,hOffset⟩ := selected_moving_composition_sameFrame_offset
    hQ W s p b K a δ ordinaryAxes H aL hPacket hδ hδ₁ he c d windows hStage hreg u
  have hDecay : Tendsto (fun T : ℝ ↦ C * Real.exp (-(κ * T))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hκ)).const_mul C
  have hsmall : ∀ b₀ > (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∀ hT : (u j).start ≤ T,
      ‖((u j).equation T hT).sectionMap 0‖ ≤ b₀ := by
    intro b₀ hb₀
    filter_upwards [eventually_ge_atTop T₀,(tendsto_order.1 hDecay).2 b₀ hb₀] with T ht ht' h
    exact ((hOffset j T ht).2 h).trans ht'.le
  have hi : ∀ᶠ T in atTop, ∃ hT : (u j).start ≤ T, (u j).InverseAt B T hT := by
    filter_upwards [eventually_ge_atTop N] with T ht
    exact hInv T ht j
  obtain ⟨r, hr, η, hη, ρ, hρ, hlate⟩ :=
    (u j).late_capture ordinaryAxes H aL hPacket hδ he hB hi hsmall
  obtain ⟨A,hA⟩ := eventually_atTop.1 hlate
  choose hstart x hx using hA
  have h₀ := hstart A le_rfl
  refine ⟨A,h₀,B,hB,r,hr,η,hη,ρ,hρ,x,hx,?_⟩
  intro t ht
  have hp : 0 < 2 * B := by positivity
  filter_upwards [hsmall (t / 2 / (2 * B)) (by positivity)] with T hb hT
  exact lt_of_le_of_lt ((hx T hT).1.2.2.1.trans
    ((le_div_iff₀' hp).mp (hb _))) (half_lt_self ht)

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
