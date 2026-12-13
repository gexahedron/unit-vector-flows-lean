module

public import JainFirst.Unconditional.MovingEndInverse.Degree
public import JainFirst.Unconditional.CylindricalContinuationEnergy.Bounds
import all JainFirst.Pairwise.NativeCylindricalGraphSelectedHeight
public import JainFirst.Unconditional.FixedContinuationChain.HActual
public import JainFirst.Unconditional.FixedContinuationChain.MovingChain
public import JainFirst.Unconditional.FixedContinuationChain.Sewn

/-! All finite positive necks of a given state index have a common energy bound. -/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold MeasureTheory Metric Set TauCeti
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

local instance movingEndInvEnergyBoundFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance movingEndInvEnergyBoundRealRank : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance movingEndInvEnergyBoundAnalyticSphere : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance movingEndInvEnergyBoundSmoothSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance movingEndInvEnergyBoundTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance movingEndInvEnergyBoundSmoothTrace : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local instance movingEndInvEnergyBoundFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingEndInvEnergyBoundFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingEndInvEnergyBoundFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance movingEndInvEnergyBoundFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance movingEndInvEnergyBoundFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance movingEndInvEnergyBoundFeatureJetProper : ProperSpace Jet := by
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


local notation "solH" d:max T:max x:max y:max => ContinuationStrip
  (translatedData (Family.family (K d)) (Family.family (K (!d))) (a d) (a (!d)) T c)
  (lowerTrack G edge hRef Up hUp WB axes d T) (fun _ ↦ High) (Subtype.val x) (Subtype.val y)
local notation "secH" d:max T:max v:max => NativeSectionChosen hQ W s p b
  (K d) (K (!d)) (a d) (a (!d)) (T,c) v δ


/-- The state index is read from the derivative of a section at the admitted map. -/
def AtMovingIndex (d : Bool) (T : ℝ) (i o : End d) (w : solH d T i o) (k : ℤ) : Prop :=
  ∃ P : secH d T w, P.stateDerivative.index = k

theorem finite_h_degree_fixed
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s)
    (hδ : 0 < δ) (d : Bool) (i o : End d)
    {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r)
    (u : solH d t i o) (v : solH d r i o) {k : ℤ}
    (hu : AtMovingIndex hQ W s p b K a δ c d t i o u k)
    (hv : AtMovingIndex hQ W s p b K a δ c d r i o v k) :
    fixedHDegree hQ W s p b K a c d t i o u = fixedHDegree hQ W s p b K a c d r i o v := by
  obtain ⟨P,hP⟩ := hu
  obtain ⟨Q',hQ'⟩ := hv
  let T (j : Bool) := if j then r else t
  let w : ∀ j, solH d (T j) i o := fun j ↦ by cases j; exact u; exact v
  let A : ∀ j, secH d (T j) (w j) := fun j ↦ by cases j; exact P; exact Q'
  have h := finite_h_degree_comparison hQ W s p b K a δ c ordinaryAxes H aL hPacket he
    hδ d i o T (by rintro (_|_); exact ht; exact hr) w A
  change P.stateDerivative.index - Q'.stateDerivative.index =
    2 * (fixedHDegree hQ W s p b K a c d t i o u -
      fixedHDegree hQ W s p b K a c d r i o v) at h
  rw [hP,hQ'] at h
  omega

theorem finite_h_energy_bound
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s)
    (hδ : 0 < δ) (d : Bool) (i o : End d) (k : ℤ) :
    ∃ B, ∀ T : ℝ, 0 ≤ T → ∀ w : solH d T i o,
      AtMovingIndex hQ W s p b K a δ c d T i o w k → w.energy ≤ B := by
  by_cases hn : ∃ t ≥ (0 : ℝ), ∃ u : solH d t i o, AtMovingIndex hQ W s p b K a δ c d t i o u k
  · obtain ⟨t,ht,u,hu⟩ := hn
    obtain ⟨C,_,hC⟩ := selectedRelativeContinuation_energy_le_originalDegree_fixed_ends
      hQ W s p b ordinaryAxes H aL hPacket he (K d) (K (!d)) (a d) (a (!d)) i o (norm_nonneg c)
    have hc : c ∈ closedBall (0 : HilbertParameters × HilbertParameters) ‖c‖ :=
      by simp only [mem_closedBall,dist_zero_right,le_refl]
    refine ⟨(2 * Real.pi) * (fixedHDegree hQ W s p b K a c d t i o u : ℝ) + C,?_⟩
    intro T hT w hw
    rw [finite_h_degree_fixed hQ W s p b K a δ c ordinaryAxes H aL hPacket he
      hδ d i o ht hT u w hu hw]
    exact hC T hT c hc w
  exact ⟨0,fun t ht u hu ↦ False.elim (hn ⟨t,ht,u,hu⟩)⟩
end JainFirst.Pairwise.NativeCylindricalSelectedComparison
