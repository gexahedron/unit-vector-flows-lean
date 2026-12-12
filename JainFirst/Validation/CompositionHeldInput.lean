module

public import JainFirst.Unconditional.ContinuationBreakingPreglue.Paper
public import JainFirst.Floer.CompactStripShift
public import JainFirst.StripGluingSmooth

/-!
The checked ingredients of the original composition preglue (#311):
choose a simultaneous original two-brane chart at the already matched
full chord, cut and paste the literal maps, and compactify both ends.
There is no choice of a comparison solution, neck-dependent chart,
phase, change of weight, or claim of the preglue being a solution.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Validation.CompositionHeldInput

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Native.BlockG2 (lengthShift_start lengthShift_finish)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 6000000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Λ" => HilbertParameters

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "DartR" => RemainingDart edge
local notation "Target" => (CobordismFixedBoundaryAmbient (DartR → UnitSphere))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel DartR))
local notation "incl" => (cobordismFixedBoundary_fullAmbientInclusion DartR)

local instance compositionTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance compositionTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  (forward : Bool)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "Track" => JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a

local notation "ChartModel" => BoundaryCoordinates (Module.finrank ℝ (ℝ × (V → Fin 3 → ℝ)))

/-- From the original supplied comparison pair, choose the one original
simultaneous chart and its actual compactified preglue. The chart upper
plane is the physical upper brane, by the accepted zero-H identity of its
flow, not the definitional unfolding of an opaque chart choice. Any
already held compactified map with the same literal chart formula agrees. -/
theorem exists_selectedComposition_originalChart_andPreglue
    (he : edge ∉ s)
    (Kplus : Family G φ edge hRef Up hUp hR WB s a Datum forward)
    (Kminus : Family G φ edge hRef Up hUp hR WB s a Datum (!forward))
    (bplus bminus : Λ)
    (g : HamiltonianChord Datum (Track forward chordFinish) (upperBrane edge hR s).support)
    {uOut : HamiltonianChord Datum (Track forward chordStart) (upperBrane edge hR s).support}
    {uIn : HamiltonianChord Datum (Track (!forward) chordFinish) (upperBrane edge hR s).support}
    (u₁ : ContinuationStrip (Kplus.family.data bplus) (Track forward) (fun _ ↦ (upperBrane edge hR s).support)
      g.val uOut.val)
    (u₂ : ContinuationStrip (Kminus.family.data bminus) (Track (!forward)) (fun _ ↦ (upperBrane edge hR s).support)
      uIn.val g.val) :
    ∃ (ψ : PartialDiffeomorph Model 𝓘(ℝ, ChartModel) Target ChartModel ∞)
      (Q₀ Q₁ : Submodule ℝ ChartModel) (P : ℝ → C(Square, Target)),
      g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
      ψ.toOpenPartialHomeomorph.IsImage (Track forward chordFinish) Q₀ ∧
      ψ.toOpenPartialHomeomorph.IsImage (upperBrane edge hR s).support Q₁ ∧
      ∀ᶠ T : ℝ in atTop,
        let U := JainFirst.StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
          (stripMap u₁.map) (stripMap u₂.map) T
        EqOn (stripMap (P T)) U JainFirst.Floer.closedStrip ∧
        (∀ t, P T (chordStart,t) = uOut.val t ∧ P T (chordFinish,t) = uIn.val t) ∧
        ∀ v : C(Square, Target), EqOn (stripMap v) U JainFirst.Floer.closedStrip → v = P T := by
  have hH := retainedData_hamiltonian_zero hQ W s p b
  obtain ⟨C⟩ := nonempty_movingCollarCoordinates G φ edge hR hRef Up hUp WB a (paperEnd hQ)
    Datum hH s he forward chordFinish forward
    (track_finish_eq G φ edge hR hRef Up hUp WB a forward Kplus.lower_positive_collar) g
  have hFlow : C.flow 1 ⁻¹' (upperBrane edge hR s).support = (upperBrane edge hR s).support := by
    ext x
    change C.flow 1 x ∈ (upperBrane edge hR s).support ↔ x ∈ (upperBrane edge hR s).support
    rw [C.hamiltonian_flow.eq_id_of_zero Datum hH (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) x]
  have hUpper : C.chart.toOpenPartialHomeomorph.IsImage (upperBrane edge hR s).support C.upperPlane := by
    simpa only [hFlow] using C.upper_image
  have hG (t : ChordInterval) : g.val t = g.val chordStart :=
    Native.Gluing.chord_constant_of_zeroHamiltonian Datum hH g t
  have hLimL := tendsto_stripMap_atTop_of_face u₁.map (fun t ↦ (u₁.atInput t).trans (hG t))
  have hLimR := tendsto_stripMap_atBot_of_face u₂.map (fun t ↦ (u₂.atOutput t).trans (hG t))
  have hS₁ : ContMDiffOn 𝓘(ℝ, Point) Model ∞ (stripMap u₁.map)
      (Set.prod Set.univ (Icc (0 : ℝ) 1)) := u₁.smooth.mono (fun _ h ↦ h.2)
  have hS₂ : ContMDiffOn 𝓘(ℝ, Point) Model ∞ (stripMap u₂.map)
      (Set.prod Set.univ (Icc (0 : ℝ) 1)) := u₂.smooth.mono (fun _ h ↦ h.2)
  let cut (T : ℝ) : Point → Target :=
    JainFirst.StripGluing.chartPreglue C.chart.toOpenPartialHomeomorph
      (stripMap u₁.map) (stripMap u₂.map) T
  let left (T : ℝ) := compactStripShift T u₁.map
  let right (T : ℝ) := compactStripShift (-T) u₂.map
  have hTailL (T : ℝ) (z : Point) (_ : z ∈ JainFirst.Floer.closedStrip) (hz : z.1 ≤ -1) :
      cut T z = stripMap (left T) z := by
    dsimp only [cut, left]
    rw [JainFirst.StripGluing.chartPreglue_left _ _ _ hz, stripMap_compactStripShift]
    exact congrArg (stripMap u₁.map) (Prod.ext rfl (add_zero _))
  have hTailR (T : ℝ) (z : Point) (_ : z ∈ JainFirst.Floer.closedStrip) (hz : 1 ≤ z.1) :
      cut T z = stripMap (right T) z := by
    dsimp only [cut, right]
    rw [JainFirst.StripGluing.chartPreglue_right _ _ _ hz, stripMap_compactStripShift]
    exact congrArg (stripMap u₂.map) (Prod.ext (sub_eq_add_neg _ _) (sub_zero _))
  have hS := JainFirst.StripGluing.eventually_contMDiffOn_chartPreglue C.chart
    C.center_mem C.center_zero hS₁ hS₂ hLimL hLimR
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hS
  have hCont (T : ℝ) (hT : T₀ ≤ T) : Continuous (compactifyStrip (cut T) (left T) (right T)) := by
    have hCT : ContinuousOn (cut T) JainFirst.Floer.closedStrip :=
      (hT₀ T hT).continuousOn.mono (fun _ hz ↦ ⟨mem_univ _, hz⟩)
    exact continuous_compactifyStrip hCT (hTailL T) (hTailR T)
  let P (T : ℝ) : C(Square, Target) :=
    if hT : T₀ ≤ T then ⟨compactifyStrip (cut T) (left T) (right T), hCont T hT⟩ else u₁.map
  refine ⟨C.chart, C.lowerPlane, C.upperPlane, P, C.center_mem, C.center_zero,
    C.lower_image, hUpper, ?_⟩
  filter_upwards [eventually_ge_atTop T₀] with T hT
  change EqOn (stripMap (P T)) (cut T) JainFirst.Floer.closedStrip ∧ _ ∧ _
  have hP : EqOn (stripMap (P T)) (cut T) JainFirst.Floer.closedStrip := by
    intro z hz
    dsimp only [P]
    rw [dite_eq_left hT]
    exact compactifyStrip_stripParameter (cut T) (left T) (right T) hz
  refine ⟨hP, ?_, ?_⟩
  · intro t
    constructor
    · dsimp only [P]
      rw [dite_eq_left hT]
      change compactifyStrip (cut T) (left T) (right T) (chordStart,t) = _
      dsimp only [left]
      rw [compactifyStrip_start, compactStripShift_apply, lengthShift_start]
      exact u₁.atOutput t
    · dsimp only [P]
      rw [dite_eq_left hT]
      change compactifyStrip (cut T) (left T) (right T) (chordFinish,t) = _
      dsimp only [right]
      rw [compactifyStrip_finish, compactStripShift_apply, lengthShift_finish]
      exact u₂.atInput t
  · intro v hv
    apply compactStripMap_ext
    intro s t
    have hzt : (s,(t : ℝ)) ∈ JainFirst.Floer.closedStrip := t.property
    have hfinite := (hv hzt).trans (hP hzt).symm
    change v (stripParameter s,chordParameter (t : ℝ)) =
      P T (stripParameter s,chordParameter (t : ℝ)) at hfinite
    rw [show chordParameter (t : ℝ) = t from projIcc_val zero_le_one t] at hfinite
    exact hfinite

end JainFirst.Validation.CompositionHeldInput

/--
info: 'JainFirst.Validation.CompositionHeldInput.exists_selectedComposition_originalChart_andPreglue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Validation.CompositionHeldInput.exists_selectedComposition_originalChart_andPreglue
