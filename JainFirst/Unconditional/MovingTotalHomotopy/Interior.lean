module
public import JainFirst.Unconditional.MovingTotalHomotopy.Limit
public import JainFirst.Unconditional.MovingTotalHomotopy.Energy
public import JainFirst.Unconditional.MovingTotalHomotopy.Finite
public import JainFirst.Unconditional.MovingEndInverse.Sole

public import JainFirst.Unconditional.MovingEndInverse.AreaLimit
public import JainFirst.Unconditional.MovingEndInverse.FiniteRead
public import JainFirst.Unconditional.MovingEndInverse.SplitRead
public import JainFirst.Unconditional.MovingEndInverse.EnergyBound
public import JainFirst.Unconditional.MovingEndInverse.AreaIndices

public import JainFirst.Unconditional.FixedContinuationFiniteness.EndReading
public import JainFirst.Unconditional.MovingEndInverse.AreaCorrection
public import JainFirst.Unconditional.MovingEndInverse.Link
import all JainFirst.Unconditional.ContinuationChordMatching.Complete
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.ContinuationEnergy
import all JainFirst.Floer.StripCore

public import JainFirst.Unconditional.FixedContinuationChain.MovingChain
public import JainFirst.Unconditional.FixedContinuationEnergy.Cylinder
public import JainFirst.Unconditional.FixedContinuationFiniteness.Autonomous
public import JainFirst.Unconditional.FixedContinuationFiniteness.ZeroBalance
import all JainFirst.Pairwise.NativeCylindricalSelectedComparisonGeometry

/-! At a finite parameter the alternatives are a single member or one autonomous break. -/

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

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15500000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
set_option synthInstance.maxHeartbeats 460000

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

local instance movingTotalInteriorFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance movingTotalInteriorRealRank : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance movingTotalInteriorAnalyticSphere : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance movingTotalInteriorSmoothSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance movingTotalInteriorTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance movingTotalInteriorSmoothTrace : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local instance movingTotalInteriorFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingTotalInteriorFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingTotalInteriorFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance movingTotalInteriorFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance movingTotalInteriorFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance movingTotalInteriorFeatureJetProper : ProperSpace Jet := by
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
local notation "LoReg" d:max => profile_smooth WB d 0 chordStart
local notation "Kcl" d:max u:max => actualCollaredClass WB (continuous_movingBoundaryClock d) u
  LowerFibre High (fun _ ↦ rfl) (fun _ ↦ rfl)
local notation "Zcl" d:max v:max => actualCollaredClass WB (continuous_compactClock d 0)
  (asZeroNeck hQ W s p b (K d) (K (!d)) (a d) (a (!d)) 0 v) LowerFibre High
    (fun _ ↦ rfl) (fun _ ↦ rfl)
local notation "idx" d:max t:max v:max => JainFirst.Unconditional.CrossBlock.levelIndex RD
  (lowerEmbedding G φ edge P₀ (LoReg d)) (upperEmbedding edge hR s)
  (lowerEmbedding_range G φ edge P₀ (LoReg d)) (upperEmbedding_range edge hR s) t v

open JainFirst.Unconditional.FixedContinuationFiniteness
  JainFirst.Unconditional.FixedContinuationEnergy
  JainFirst.Unconditional.MovingTransitionIntegral
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Floer.FixedTransition

set_option linter.unusedSectionVars false

local notation "hUpper" => upperBrane_support edge hR s
local notation "physical" => (JainFirst.Unconditional.CrossBlock.pairArea RD
  (lowerEmbedding G φ edge P₀ (profile := NativeCylindricalTestWindow.outgoingProfile WB) hW)
  (upperEmbedding edge hR s)
  (L₀ := cobordismFixedBoundaryLower (NativeCylindricalTestWindow.outgoingProfile WB) LowerFibre)
  (L₁ := High)
  (lowerEmbedding_range G φ edge P₀ (profile := NativeCylindricalTestWindow.outgoingProfile WB) hW)
  (Eq.trans (upperEmbedding_range edge hR s) (Eq.symm hUpper))
  (lowerEmbedding_isLagrangian G φ edge P₀
    (profile := NativeCylindricalTestWindow.outgoingProfile WB) hW)
  (upperEmbedding_isLagrangian edge hR s) :
  PolygonClass (TopCat.of Target) (stripLabels (cobordismFixedBoundaryLower (NativeCylindricalTestWindow.outgoingProfile WB) LowerFibre) High) →ₗ[ℤ] ℝ)
set_option linter.unusedSectionVars false

local notation "cost" cap:max => comparisonCost (G := G) (φ := φ) (edge := edge)
  (axes := axes) W s cap

local notation "key" d:max e:max x:max => (side (ite (e = true) (!d) d),fun t ↦ x t)
local notation "fields" d:max => (fun (e : Bool) (x : C(ChordInterval, Target)) ↦ key d e x)

open JainFirst.Unconditional.MovingEndInverse JainFirst.Unconditional.ContinuationChordMatching

set_option quotPrecheck false
local notation "collar" => collaredArea (tracePlane RD) (WB).outgoingProfile (WB).incomingProfile
local notation "Level" => Layer (NativeCylindricalEdgeFirst.edgeForm RD)
local notation "leftKey" X:max => (Layer.start X,fun t ↦ Layer.output X t)
local notation "rightKey" X:max => (Layer.finish X,fun t ↦ Layer.input X t)
local notation "levelArea" X:max => (collar) (Layer.clock X) (Layer.strip X)
local notation "capped" cap:max X:max B:max => physical B +
  physical (cap (rightKey X)) - physical (cap (leftKey X))


variable (c : HilbertParameters × HilbertParameters)

local notation "solH" d:max T:max x:max y:max => ContinuationStrip
  (translatedData (Family.family (K d)) (Family.family (K (!d))) (a d) (a (!d)) T c)
  (lowerTrack G edge hRef Up hUp WB axes d T) (fun _ ↦ High) (Subtype.val x) (Subtype.val y)
local notation "regK" d:max => SelectedMovingFamilyRegularWithGeometry hQ W s p b (K d) δ (a d)
local notation "hidx" d:max => AtMovingIndex hQ W s p b K a δ c d
local notation "endKey" d:max i:max => (side d,fun t ↦ Subtype.val i t)
local notation "hclass" d:max t:max w:max => actualCollaredClass WB (continuous_compactClock d t)
  w LowerFibre High (fun _ ↦ rfl) (fun _ ↦ rfl)
local notation "hLeg" d:max t:max => LegAt
  (translatedData (Family.family (K d)) (Family.family (K (!d))) (a d) (a (!d)) t c)
  (lowerTrack G edge hRef Up hUp WB axes d t) Datum ((Track d) chordStart) ((Track d) chordStart)
  High (roundClock d t) (side d) (side d)
local notation "kLeg" d:max => LegAt ((K d).family.data (a d)) (Track d) Datum
  ((Track d) chordStart) ((Track d) chordFinish) High (single d) (side d) (side (!d))
local notation "flatLeg" d:max e:max => EndAt Datum ((Track d) (if e then chordFinish else chordStart))
  High (side (if e then !d else d))


local notation "roundLevels" d:max X:max => RoundTripLevels hQ W s p b K a δ c d
  (fun i ↦ leftKey (X i)) (fun i ↦ rightKey (X i))
local notation "autLevel" X:max => AutonomousMovingLevel hQ W s p b K a δ
  (leftKey X) (rightKey X)
local notation "fixLevel" d:max X:max => FixedMovingLevel hQ W s p b K a δ d
  (leftKey X) (rightKey X)
local notation "varLevel" d:max t:max X:max => FiniteMovingLevel hQ W s p b K a δ c d t
  (leftKey X) (rightKey X)
local notation "negLevel" d:max t:max => NegativeLevel hQ W s p b K a δ c d t
local notation "finiteList" d:max => FiniteList hQ W s p b (K d) (K (!d)) (a d) (a (!d)) c
local notation "splitList" d:max => SplitList hQ W s p b (K d) (K (!d)) (a d) (a (!d))

local notation "origList" d:max T:max i:max o:max => OriginalList hQ W s p b
  (K d) (K (!d)) (a d) (a (!d)) c (T := T) (input := i) (output := o)
local notation "seqD" d:max => translatedData (Family.family (K d)) (Family.family (K (!d)))
  (a d) (a (!d))
local notation "seqLo" d:max => lowerTrack G edge hRef Up hUp WB axes d
local notation "seenD" d:max T:max => (fun m ↦ (seqD d) (T m) c)

local notation "paysAt" d:max T:max i:max o:max => JainFirst.Unconditional.MovingHomotopyLevels.Pays
  (D := seenD d T) (low := (seqLo d) ∘ T) (high := fun _ _ ↦ High)
  (x := fun _ ↦ Subtype.val i) (y := fun _ ↦ Subtype.val o)


local notation "opposite" d:max => HamiltonianChord Datum ((Track d) chordFinish) High
local notation "solK" d:max x:max y:max => ContinuationStrip
  ((K d).family.data (a d)) (Track d) (fun _ ↦ High) (Subtype.val x) (Subtype.val y)
local notation "kidx" d:max => MovingAtIndex hQ W s p b (K d) δ (a d)
local notation "chosenProfile" d:max => RetainedMemberSelection hQ W (LoReg d) p s b
local notation "goodProfile" d:max sel:max => RetainedProfileRegular hQ W (LoReg d) p s b sel δ
local notation "correspond" x:max => zeroNeckChord hQ W s p b x

local notation "nearList" d:max T:max => NearBetween (D := seenD d T) (low := (seqLo d) ∘ T)
local notation "full" => fullPaths hQ W s p b
local notation "readsAt" d:max T:max i:max o:max => Reads (D := seenD d T) (low := (seqLo d) ∘ T)
  (i := Subtype.val i) (o := Subtype.val o) (U := High)

local notation "classified" d:max sel:max => IndexZeroLimit hQ W s p b K a δ c d sel

theorem finite_limit
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s) (d : Bool)
    {r η : ℝ} (sel : (chosenProfile d) r η)
    (hReg : goodProfile d sel) (hδ : 0 < δ) (hlo : LowerIndexBound hQ W s p b K a δ c d)
    {T : ℕ → ℝ} (hT : ∀ m, 0 ≤ T m)
    {n : ℕ} (X : Fin (n+1) → Level)
    {i o : End d} (u : ∀ m, solH d (T m) i o)
    (hu : ∀ m, (hidx d) (T m) i o (u m) 0)
    {ρ χ : ℝ} {σ : ℕ → ℕ} {q : Fin (n+1) → ℕ → ℝ}
    (h : (origList d T i o) X u ρ χ σ q)
    (hρ : 0 < ρ) (hχ : 0 < χ) (hn : (nearList d T) u σ q full)
    {t : ℝ} (j : Fin (n+1)) (ht : 0 ≤ t) (hlim : Tendsto (T ∘ σ) atTop (𝓝 t))
    (hj : ∀ m, q j m = 0) (hf : (finiteList d) X t j)
    (hpay : ∀ z, z ≠ j → (paysAt d T i o) u χ σ (q z)) :
    (classified d sel) (T ∘ σ) i o (fun m ↦ u (σ m)) := by
  obtain ⟨cap,hcap⟩ := Piece.exists_transverse_cap WB Labels
  obtain ⟨B,k,hcl,ha,hl,ht',hw,hk⟩ := finite_markers hQ W s p b K a δ c
    ordinaryAxes H aL hPacket he d sel hReg hlo cap hcap X ht j hf
  have hrest := fun z hz ↦ (hk z hz).1
  obtain ⟨hs,hE⟩ := zero_energy_limit hQ W s p b K a δ c ordinaryAxes H aL hPacket hδ he d
    cap hcap hT X (i := i) (o := o) u hu h hcl ha j hl hrest
  rcases one_break_or_none k j hl hrest hs with hz | ⟨hm,z,hz,hkz,hzero⟩
  · have heq : ∑ r, (X r).strip.energy = (X j).strip.energy :=
      Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
        (fun r _ hr ↦ (hk r hr).2.1 (hz r))
    rw [heq] at hE
    rw [hz j] at hw
    obtain ⟨hi,ho,hm⟩ := sole_limit (D := seenD d T) (low := (seqLo d) ∘ T) u X j
      h.2.1 h.2.2.1 (finite_fullPaths hQ W s p b he)
      (mem_fullPaths hQ W s p b d false o) (mem_fullPaths hQ W s p b d false i)
      hn hj hρ hχ (h.2.2.2.1 j) hE hpay
    obtain ⟨x,y,w,hx,hidx'⟩ := hw
    rw [hx] at hi ho hm
    have hu' : x = i := Subtype.ext hi
    have hv' : y = o := Subtype.ext ho
    subst x y
    exact .inl ⟨t,w,ht,hidx',hlim,hm⟩
  rw [hm] at hw
  refine Or.inr (Or.inr ⟨t,X j,X z,q z,ht' hm,hlim,hw,(hk z hz).2.2 hkz,?_⟩)
  have vanish (r : Fin (n+1)) (hr : r ≠ j) (hr' : r ≠ z) : (X r).strip.energy = 0 :=
    (hk r hr).2.1 (hzero r hr hr')
  rcases lt_or_gt_of_ne hz with h₀ | h₁
  · have hp := reads_pair X (D := seenD d T) (low := (seqLo d) ∘ T) u q
      (σ := σ) h.2.1 h.2.2.1 hρ h.2.2.2.1 hE h₀ (fun r h₁ h₂ ↦ vanish r h₂ h₁)
    rw [show q j = fun _ ↦ 0 from funext hj] at hp
    have hd := h.2.2.1 z j h₀
    simp only [hj,zero_sub] at hd
    exact .inl ⟨by simpa only [Function.comp_def,neg_neg] using tendsto_neg_atTop_atBot.comp hd,hp⟩
  · have hp := reads_pair X (D := seenD d T) (low := (seqLo d) ∘ T) u q
      (σ := σ) h.2.1 h.2.2.1 hρ h.2.2.2.1 hE h₁ vanish
    rw [show q j = fun _ ↦ 0 from funext hj] at hp
    have hd := h.2.2.1 j z h₁
    simp only [hj,sub_zero] at hd
    exact .inr ⟨hd,hp⟩

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
