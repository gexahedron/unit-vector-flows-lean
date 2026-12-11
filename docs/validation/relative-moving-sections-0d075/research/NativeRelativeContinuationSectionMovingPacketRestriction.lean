module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingPacketAtlas
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingParameterRestriction

/-!
# Research draft: nonnegative neck and identity face for the exact packet

Uncompiled and outside the active implementation manifest. The existing native
zero-set homeomorphism is restricted to the original parameter subsets T >= 0
and T = 0, using the relative topology. The original packet, completed state,
weight, coefficient attachment, full chords and physical map are retained.

The only analytic hypotheses remain closed range and finite kernel of this
packet's literal state linearization. Base-parameter membership is only the
geometric condition needed for a relative neighborhood of the basepoint.
The zero-face formula uses the relative gauge at equal necks; it does not
assume that the reverse absolute clock vanishes.

This does not construct the missing compact branch, a manifold-with-corners
structure, or a certified frame/operator for an arbitrary packet.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 9000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "TargetLp" => StripLp (E := Fibre) 4
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance movingPacketRestrictionTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingPacketRestrictionTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : Λ)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "P₀" => originalHeightData hRef Up hUp a (∅, false)
local notation "K₀" => compactSupport edge (originalMovedLower G hRef Up hUp a)

variable {forward : Bool}
  (Kplus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (Kminus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (bplus bminus : HilbertParameters) (p₀ : ℝ × (HilbertParameters × HilbertParameters))
  {input output : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge
      (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart)
    (upperBrane edge hR s).support}
  (u : ContinuationStrip
    (translatedData Kplus.family Kminus.family bplus bminus p₀.1 p₀.2)
    (lowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) a forward p₀.1)
    (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)

/-- The original full parameter space restricted to nonnegative neck. -/
abbrev NonnegativeMovingNeckParameters := {q : Parameter // 0 ≤ q.1}

/-- The identity face of the original full parameter space. -/
abbrev ZeroMovingNeckParameters := {q : Parameter // q.1 = 0}

variable {δ : ℝ}
  (P : RetainedMovingSectionConstruction hQ W s p b
    Kplus Kminus bplus bminus p₀ u δ)

/-- Restrict the already constructed local native-zero homeomorphism to
an arbitrary subset of the original parameters. Both neighborhoods are open
in the relative product topologies, with no regularity assumption on K. -/
theorem RetainedMovingSectionConstruction.nativeAtlas_on_parameter_subset
    (K : Set Parameter) (hp₀ : p₀ ∈ K)
    (hClosed : IsClosed (P.linearization.range : Set TargetLp))
    (hFinite : FiniteDimensional ℝ P.linearization.ker) :
    ∃ (N : Set (StripW1p δ P.reference.planes 4 × K))
      (O : Set (K × C(Square, Target))),
      IsOpen N ∧ (0, ⟨p₀, hp₀⟩) ∈ N ∧
      IsOpen O ∧ (⟨p₀, hp₀⟩, u.map) ∈ O ∧
      ∃ e : {x : StripW1p δ P.reference.planes 4 × K //
          x ∈ N ∧ P.sectionMap (x.1, x.2.val) = 0} ≃ₜ
        {q : K × C(Square, Target) // q ∈ O ∧
          ∃ v : ContinuationStrip
            (translatedData Kplus.family Kminus.family bplus bminus q.1.val.1 q.1.val.2)
            (lowerTrack G edge hRef Up hUp WB a forward q.1.val.1)
            (fun _ ↦ (upperBrane edge hR s).support) input.val output.val,
            v.map = q.2},
        ∀ x, (e x).val = (x.val.2, (relativeMovingTube WB forward P.reference.tube p₀.1 x.val.2.val.1).map x.val.1) := by
  obtain ⟨N, O, hN, hCenterN, hO, hCenterO, e, he⟩ :=
    RetainedMovingSectionConstruction.nativeAtlas
      hQ W s p b Kplus Kminus bplus bminus p₀ u P hClosed hFinite
  let native (q : Parameter × C(Square, Target)) : Prop :=
    ∃ v : ContinuationStrip
      (translatedData Kplus.family Kminus.family bplus bminus q.1.1 q.1.2)
      (lowerTrack G edge hRef Up hUp WB a forward q.1.1)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val,
      v.map = q.2
  have hParameter (x : {x : StripW1p δ P.reference.planes 4 × Parameter //
      x ∈ N ∧ P.sectionMap x = 0}) : (e x).val.1 = x.val.2 :=
    congrArg Prod.fst (he x)
  let NK : Set (StripW1p δ P.reference.planes 4 × K) :=
    (fun x : StripW1p δ P.reference.planes 4 × K ↦ (x.1, x.2.val)) ⁻¹' N
  let OK : Set (K × C(Square, Target)) :=
    (fun q : K × C(Square, Target) ↦ (q.1.val, q.2)) ⁻¹' O
  obtain ⟨hNK, hCenterNK, hOK, hCenterOK, eK, heK⟩ :=
    JainFirst.Pairwise.NativeRelativeContinuationMoving.parameterSubset_homeomorph
      (fun x : StripW1p δ P.reference.planes 4 × Parameter ↦ P.sectionMap x = 0)
      native N O (0 : StripW1p δ P.reference.planes 4) p₀ u.map
      hN hCenterN hO hCenterO e hParameter K hp₀
  refine ⟨NK, OK, hNK, hCenterNK, hOK, hCenterOK, eK, ?_⟩
  intro x
  have hAmbient := he ⟨(x.val.1, x.val.2.val), x.property⟩
  exact (heK x).trans (Prod.ext rfl (congrArg Prod.snd hAmbient))

/-- The paper's nonnegative-neck parameter domain has the same local
native-zero homeomorphism, interpreted in its relative topology. -/
theorem RetainedMovingSectionConstruction.nativeAtlas_nonnegative_neck
    (hNeck : 0 ≤ p₀.1)
    (hClosed : IsClosed (P.linearization.range : Set TargetLp))
    (hFinite : FiniteDimensional ℝ P.linearization.ker) :
    ∃ (N : Set (StripW1p δ P.reference.planes 4 × NonnegativeMovingNeckParameters))
      (O : Set (NonnegativeMovingNeckParameters × C(Square, Target))),
      IsOpen N ∧ (0, ⟨p₀, hNeck⟩) ∈ N ∧
      IsOpen O ∧ (⟨p₀, hNeck⟩, u.map) ∈ O ∧
      ∃ e : {x : StripW1p δ P.reference.planes 4 × NonnegativeMovingNeckParameters //
          x ∈ N ∧ P.sectionMap (x.1, x.2.val) = 0} ≃ₜ
        {q : NonnegativeMovingNeckParameters × C(Square, Target) // q ∈ O ∧
          ∃ v : ContinuationStrip
            (translatedData Kplus.family Kminus.family bplus bminus q.1.val.1 q.1.val.2)
            (lowerTrack G edge hRef Up hUp WB a forward q.1.val.1)
            (fun _ ↦ (upperBrane edge hR s).support) input.val output.val,
            v.map = q.2},
        ∀ x, (e x).val = (x.val.2, (relativeMovingTube WB forward P.reference.tube p₀.1 x.val.2.val.1).map x.val.1) := by
  exact RetainedMovingSectionConstruction.nativeAtlas_on_parameter_subset
    hQ W s p b Kplus Kminus bplus bminus p₀ u P
    {q : Parameter | 0 ≤ q.1} hNeck hClosed hFinite

/-- On the identity face T = 0 at a zero-neck reference, the forward map
is the same reference-tube physical map, for both orientations. Neither the
state completion nor its original weight is changed. -/
theorem RetainedMovingSectionConstruction.nativeAtlas_zero_neck
    (hNeck : p₀.1 = 0)
    (hClosed : IsClosed (P.linearization.range : Set TargetLp))
    (hFinite : FiniteDimensional ℝ P.linearization.ker) :
    ∃ (N : Set (StripW1p δ P.reference.planes 4 × ZeroMovingNeckParameters))
      (O : Set (ZeroMovingNeckParameters × C(Square, Target))),
      IsOpen N ∧ (0, ⟨p₀, hNeck⟩) ∈ N ∧
      IsOpen O ∧ (⟨p₀, hNeck⟩, u.map) ∈ O ∧
      ∃ e : {x : StripW1p δ P.reference.planes 4 × ZeroMovingNeckParameters //
          x ∈ N ∧ P.sectionMap (x.1, x.2.val) = 0} ≃ₜ
        {q : ZeroMovingNeckParameters × C(Square, Target) // q ∈ O ∧
          ∃ v : ContinuationStrip
            (translatedData Kplus.family Kminus.family bplus bminus q.1.val.1 q.1.val.2)
            (lowerTrack G edge hRef Up hUp WB a forward q.1.val.1)
            (fun _ ↦ (upperBrane edge hR s).support) input.val output.val,
            v.map = q.2},
        ∀ x, (e x).val = (x.val.2, P.reference.tube.map x.val.1) := by
  obtain ⟨N, O, hN, hCenterN, hO, hCenterO, e, he⟩ :=
    RetainedMovingSectionConstruction.nativeAtlas_on_parameter_subset
      hQ W s p b Kplus Kminus bplus bminus p₀ u P
      {q : Parameter | q.1 = 0} hNeck hClosed hFinite
  refine ⟨N, O, hN, hCenterN, hO, hCenterO, e, ?_⟩
  intro x
  have hx : x.val.2.val.1 = 0 := x.val.2.property
  simpa only [hNeck, hx, relativeMovingTube_map_reference] using he x

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
