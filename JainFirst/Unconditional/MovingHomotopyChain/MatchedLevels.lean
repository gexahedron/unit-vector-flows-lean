module

public import JainFirst.Unconditional.MovingHomotopyChain.FiniteLevel

/-! Maslov defect of a moving homotopy strip against a finite-parameter breaking or the ordered composition, with any number of autonomous levels. -/

@[expose] public noncomputable section

open CategoryTheory Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open JainFirst.Unconditional.FixedContinuationChain
open Floer Floer.V4 Analysis NativeInterface.V2 GraphTrace Native.StripAnalysis
open NativeCylindricalReindex NativeCylindricalOriginalEnds NativeCylindricalGraph
  CylindricalGraphBraneAttachment GraphCoefficients.NativeVertexSupport
  NativeCylindricalCommonWeightPicker
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.ContinuationActualIndexAttachment
open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationCollaredMaslov

open JainFirst.Unconditional.ContinuationCollaredClass
  JainFirst.Unconditional.RelativeContinuationFredholm
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
  JainFirst.Unconditional.ContinuationActualIndexAttachment.Interop

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
set_option synthInstance.maxHeartbeats 240000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion RD
local notation "FeatureBase" => CobordismFixedBoundaryFeatures Fibre Ambient
local notation "Feature" => Point × (ℝ × FeatureBase)
local notation "Jet" => Feature × (Point →L[ℝ] Feature)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "edgeCoord" d:max => ite (d = true) (1 : ℝ) 0
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance parameterLevelsFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance parameterLevelsRealRank : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance parameterLevelsAnalyticSphere : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance parameterLevelsSmoothSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance parameterLevelsTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance parameterLevelsSmoothTrace : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local instance parameterLevelsFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance parameterLevelsFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance parameterLevelsFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance parameterLevelsFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance parameterLevelsFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance parameterLevelsFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) axes U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR axes U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "LowerFibre" => compactSupport edge (originalMovedLower G hRef Up hUp axes)
local notation "Low" => cobordismFixedBoundaryLower (NativeCylindricalTestWindow.outgoingProfile WB) LowerFibre
local notation "High" => NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "Labels" => stripLabels Low High
local notation "Native" => originalCollaredNativeSections G φ edge hRef Up hUp hR WB axes s
local notation "Track" v:max => movingLowerTrack G edge hRef Up hUp WB axes v


open JainFirst.Unconditional.RelativeIdentityRegularity.Adoption
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Unconditional.CylindricalEndData.Selection
  JainFirst.Unconditional.CylindricalRegularity.Aligned

variable (K : ∀ d : Bool, Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s axes (retainedData hQ W p s b) d)
    (a : Bool → HilbertParameters) (δ : ℝ)

local notation "P₀" => originalHeightData hRef Up hUp axes (∅,false)
local notation "hW" => contDiff_cylindricalTestProfile
  (NativeCylindricalTestWindow.H WB) (NativeCylindricalTestWindow.C WB + 1)
local notation "Lo" => cobordismFixedBoundary_embeddingBrane (lowerEmbedding G φ edge P₀ hW)
local notation "Hi" => cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)
local notation "Key" => ℝ × (ChordInterval → Target)
local notation "Cl" => PolygonClass (TopCat.of Target) Labels
local notation "Clock" d:max => if d then (0 : ℝ) else 1
local notation "End" d:max => HamiltonianChord Datum ((Track d) chordStart) High

variable (c : HilbertParameters × HilbertParameters)

def RoundTripLevels (d : Bool) {N : ℕ} (left right : Fin (N+1) → Key)
    (B : Fin (N+1) → Cl) (l : Fin (N+1) → ℤ) : Prop :=
  (∃ (T : ℝ) (j : Fin (N+1)),
    FiniteMovingLevel hQ W s p b K a δ c d T (left j) (right j) (B j) (l j) ∧
    ∀ t, t ≠ j → AutonomousMovingLevel hQ W s p b K a δ
      (left t) (right t) (B t) (l t)) ∨
  (∃ j j' : Fin (N+1), j < j' ∧
    FixedMovingLevel hQ W s p b K a δ d (left j) (right j) (B j) (l j) ∧
    FixedMovingLevel hQ W s p b K a δ (!d) (left j') (right j') (B j') (l j') ∧
    ∀ t, t ≠ j → t ≠ j' → AutonomousMovingLevel hQ W s p b K a δ
      (left t) (right t) (B t) (l t))

theorem moving_homotopy_chain
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (hδ : 0 < δ) (he : edge ∉ s) (d : Bool) {T : ℝ}
    {N : ℕ} {o i : Key} {left right : Fin (N+1) → Key}
    {A : Cl} {B : Fin (N+1) → Cl} {k : ℤ} {l : Fin (N+1) → ℤ}
    (ho : left 0 = o) (hi : right (Fin.last N) = i)
    (hm : ∀ t : Fin N, right t.castSucc = left t.succ)
    (hu : FiniteMovingLevel hQ W s p b K a δ c d T o i A k)
    (hw : RoundTripLevels hQ W s p b K a δ c d left right B l) :
    ∃ Z : (PolygonClass.boundary (X := TopCat.of Target) Labels).ker,
      Z.val = A - ∑ t, B t ∧
      (∀ cap : Key → Cl, Z.val =
        (A + cap i - cap o) - ∑ t, (B t + cap (right t) - cap (left t))) ∧
      k - ∑ t, l t = (Native).maslov Z := by
  obtain ⟨cost,hc⟩ := exists_common_cost WB Lo Hi
  have source := finite_moving_represents hQ W s p b K a δ c ordinaryAxes H aL
    hPacket hδ he cost hc hu
  have terms (t : Fin (N+1)) :
      Piece.Represents WB (Native) cost (left t) (right t) (B t) (l t) := by
    rcases hw with ⟨T',j,w,v⟩ | ⟨j,j',_,w,w',v⟩
    · by_cases ht : t = j
      · subst t
        exact finite_moving_represents hQ W s p b K a δ c ordinaryAxes H aL
          hPacket hδ he cost hc w
      exact moving_level_represents hQ W s p b K a δ ordinaryAxes H aL
        hPacket hδ he cost hc (d := d) (Or.inr (v t ht))
    · by_cases ht : t = j
      · subst t
        exact moving_level_represents hQ W s p b K a δ ordinaryAxes H aL
          hPacket hδ he cost hc (d := d) (Or.inl w)
      by_cases ht' : t = j'
      · subst t
        exact moving_level_represents hQ W s p b K a δ ordinaryAxes H aL
          hPacket hδ he cost hc (d := !d) (Or.inl w')
      exact moving_level_represents hQ W s p b K a δ ordinaryAxes H aL
        hPacket hδ he cost hc (d := d) (Or.inr (v t ht ht'))
  obtain ⟨Z,hZ,hI⟩ := Piece.represented_chain WB (Native) cost ho hi hm source terms
  refine ⟨Z,hZ,?_,hI⟩
  intro cap
  rw [matched_cap_difference cap A B ho hi hm,hZ]

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
