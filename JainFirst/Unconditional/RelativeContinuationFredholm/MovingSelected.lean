module

public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingProduction
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingAttachment
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-! The retained spectral-rate packet now supplies the actual round-trip
Fredholm state and state-plus-neck derivatives of the same selected
moving relative section, with no supplied Fredholm or end-jet premise. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeContinuationFredholm

open JainFirst.Pairwise
open JainFirst.NativeInterface
open JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
  JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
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
set_option maxHeartbeats 17000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

-- Use the original restricted and product norms explicitly, as in the generic
-- moving section. The supplier's private local bindings do not propagate here.
private local instance movingFredholmSelectedStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

private local instance movingFredholmSelectedStateParameterNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ ((StripW1p weight boundaryPlanes 4) × Parameter) :=
  Prod.normedSpace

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
local notation "Feature" => ReferenceFeature RD
local notation "Jet" => ReferenceJet RD
local instance selectedFredholmFeatureNormedSpace : NormedSpace ℝ Feature := by
  unfold ReferenceFeature CobordismFixedBoundaryFeatures
  infer_instance
local instance selectedFredholmDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
-- Keep the same canonical Module structures visible to the finite-dimensional
-- instance targets, as at the one-end coefficient supplier.
local instance selectedFredholmDerivativeModule : Module ℝ (Point →L[ℝ] Feature) :=
  (selectedFredholmDerivativeNormedSpace (edge := edge)).toModule
local instance selectedFredholmJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance selectedFredholmJetModule : Module ℝ Jet :=
  (selectedFredholmJetNormedSpace (edge := edge)).toModule
local instance selectedFredholmJetFinite : FiniteDimensional ℝ Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact Module.Finite.prod

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance movingFredholmSelectedTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingFredholmSelectedTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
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


/-- The selected packet keeps the literal coefficients and the two
derivatives of their literal relative section together. -/
def RetainedMovingFredholmSectionAt (δ : ℝ) : Prop :=
  ∃ (C : RetainedMovingReferenceReadout hQ W s p b
      Kplus Kminus bplus bminus p₀ u δ)
      (G : Parameter × (Jet × Fibre) → Fibre →L[ℝ] Fibre)
      (F : Parameter × (Jet × Fibre) → Fibre)
      (hG : ContDiffOn ℝ ∞ G
        (univ ×ˢ (C.backgroundDomain ×ˢ ball (0 : Fibre) C.tube.radius)))
      (hF : ContDiffOn ℝ ∞ F
        (univ ×ˢ (C.backgroundDomain ×ˢ ball (0 : Fibre) C.tube.radius))),
      (∀ p ∈ movingNeckNeighborhood p₀.1, ∀ z ∈ openStrip,
        ∀ x ∈ ball (0 : Fibre) C.tube.radius,
          G (p,C.background z,x) =
            (relativeMovingTube WB forward C.tube p₀.1 p.1).continuationPrincipalInFrame
              (translatedData Kplus.family Kminus.family bplus bminus p.1 p.2) z x) ∧
      (∀ p ∈ movingNeckNeighborhood p₀.1, ∀ z ∈ openStrip,
        ∀ x ∈ ball (0 : Fibre) C.tube.radius,
          F (p,C.background z,x) =
            (relativeMovingTube WB forward C.tube p₀.1 p.1).continuationZerothResidualInFrame
              (translatedData Kplus.family Kminus.family bplus bminus p.1 p.2) z x) ∧
      let Ψ := C.tube.spatialRelativeSection C.background C.backgroundDomain
        C.backgroundDomain_open p₀ G F hG hF (|p₀.1| + 3)
      let L := C.tube.spatialLinearization C.background C.backgroundDomain
        C.backgroundDomain_open (fun x ↦ G (p₀,x)) (fun x ↦ F (p₀,x))
        (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
      @ContDiffOn ℝ _ (StripW1p δ C.planes 4 × Parameter) _
        (by
          letI : NormedSpace ℝ (StripW1p δ C.planes 4) :=
            Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p δ C.planes 4)
          exact Prod.normedSpace) TargetLp _ _ (∞ : ℕ∞ω)
        Ψ (C.tube.region ×ˢ (univ : Set Parameter)) ∧
      Ψ (0,p₀) = 0 ∧
      HasFDerivAt (fun x ↦ Ψ (x,p₀)) L 0 ∧
      L.IsFredholm ∧
      (fderiv ℝ (fun q : StripW1p δ C.planes 4 × ℝ ↦ Ψ (q.1,(q.2,p₀.2)))
        ((0 : StripW1p δ C.planes 4),p₀.1)).IsFredholm ∧
      ∃ Bparam : Parameter →L[ℝ] TargetLp,
        HasFDerivAt Ψ (L.coprod Bparam) (0,p₀) ∧
        (∀ p : Parameter, Bparam p =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
          fderiv ℝ (fun q : Parameter ↦
            ((relativeMovingTube WB forward C.tube p₀.1 q.1).frame 0 z : Fibre ≃L[ℝ] Fibre)
              (continuationNativeResidual
                (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2)
                ((relativeMovingTube WB forward C.tube p₀.1 q.1).map 0) z)) p₀ p) ∧
        (∀ x ∈ C.tube.core, ∀ p ∈ movingNeckNeighborhood p₀.1,
          ContMDiffOn 𝓘(ℝ,Point) Model ∞
            (stripMap ((relativeMovingTube WB forward C.tube p₀.1 p.1).map x)) Floer.closedStrip ∧
          Ψ (x,p) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
            (relativeMovingTube WB forward C.tube p₀.1 p.1).frame x z
              (continuationNativeResidual
                (translatedData Kplus.family Kminus.family bplus bminus p.1 p.2)
                ((relativeMovingTube WB forward C.tube p₀.1 p.1).map x) z))

/-- Changing only the proof of smoothness of an equal profile does not
change the original lower brane or its carrier. -/
private theorem relativeLowerBrane_congr_profile
    (P : StripData (sphereProductForm (Dart E))) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : f = g) :
    lowerBrane G φ edge P hf = lowerBrane G φ edge P hg := by
  subst g
  rfl

private theorem relativeSpectra_congr
    {L₀ L₁ L₀' L₁' : Set Target}
    {g : HamiltonianChord Datum L₀ L₁} {g' : HamiltonianChord Datum L₀' L₁'}
    {lo lo' hi hi' : BraneData Model Target} {gap : ℝ}
    (hMap : g.val = g'.val) (hLo : lo = lo') (hHi : hi = hi')
    (hSpec : EndSpectralRealization Datum lo hi (fun _ x ↦ x) g gap) :
    EndSpectralRealization Datum lo' hi' (fun _ x ↦ x) g' gap := by
  unfold EndSpectralRealization at hSpec ⊢
  rw [← hMap,← hLo,← hHi]
  exact hSpec

/-- The original retained spectral-rate certificates discharge the
Fredholm gap for the same moving relative family. The reference chart,
actual endpoint normalization, coefficients and complete end jets are
all constructed at the unchanged weight. -/
theorem exists_retainedMovingRelativeSection_fredholm
    {δ : ℝ}
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ) :
    RetainedMovingFredholmSectionAt hQ W s p b
      Kplus Kminus bplus bminus p₀ u δ := by
  let lo := lowerEmbedding G φ edge P₀ (profile_smooth WB forward 0 chordStart)
  let hi := upperEmbedding edge hR s
  let hSymp := SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
    (sphereProductForm_isSymplectic RD)
  have hlo (c : ChordInterval) :
      range lo = cobordismFixedBoundaryLower (profile WB forward 0 c) K₀ := by
    change range (lowerEmbedding G φ edge P₀ (profile_smooth WB forward 0 chordStart)) = _
    rw [lowerEmbedding_range]
    have hprofile : profile WB forward 0 chordStart = profile WB forward 0 c := by
      simp only [profile,compactClock_zero]
    rw [hprofile,originalMovedLower]
  have hBase : NativeCylindricalSelectedComparison.movingLowerTrack
      G edge hRef Up hUp WB a forward chordStart = range lo := by
    rw [← lowerTrack_zero G edge hRef Up hUp WB a forward chordStart]
    exact (hlo chordStart).symm
  have hLo (c : ChordInterval) :
      relativeReferenceBrane WB forward (cobordismFixedBoundary_embeddingBrane lo) p₀.1 chordStart c =
        lowerBrane G φ edge P₀ (profile_smooth WB forward p₀.1 c) := by
    exact retainedReferenceLowerGauge_eq_actualLower (G := G) (φ := φ) (edge := edge)
      (a := a) W forward p₀.1 c
  have hHi (c : ChordInterval) :
      relativeReferenceBrane WB forward (cobordismFixedBoundary_embeddingBrane hi) p₀.1 chordFinish c =
        upperBrane edge hR s := by
    exact retainedReferenceUpperGauge_eq_actualUpper (edge := edge) W s forward p₀.1 c
  have hSuppLo (c : ChordInterval) :
      (relativeReferenceBrane WB forward (cobordismFixedBoundary_embeddingBrane lo)
        p₀.1 chordStart c).support =
        cobordismFixedBoundaryLower (profile WB forward p₀.1 c) K₀ := by
    rw [hLo,lowerBrane_support,originalMovedLower]
  have hSuppHi (c : ChordInterval) :
      (relativeReferenceBrane WB forward (cobordismFixedBoundary_embeddingBrane hi)
        p₀.1 chordFinish c).support = range hi := by
    rw [hHi]
    rfl
  have hLagLo (c : ChordInterval) : hSymp.isNondegenerate.IsLagrangianEmbedding
      (relativeReferenceBrane WB forward (cobordismFixedBoundary_embeddingBrane lo)
        p₀.1 chordStart c).model
      (relativeReferenceBrane WB forward (cobordismFixedBoundary_embeddingBrane lo)
        p₀.1 chordStart c).embedding := by
    rw [hLo]
    exact lowerBrane_isLagrangian G φ edge P₀ (profile_smooth WB forward p₀.1 c)
  have hLagHi (c : ChordInterval) : hSymp.isNondegenerate.IsLagrangianEmbedding
      (relativeReferenceBrane WB forward (cobordismFixedBoundary_embeddingBrane hi)
        p₀.1 chordFinish c).model
      (relativeReferenceBrane WB forward (cobordismFixedBoundary_embeddingBrane hi)
        p₀.1 chordFinish c).embedding := by
    rw [hHi]
    exact upperBrane_isLagrangian edge hR s
  let input' : HamiltonianChord Datum (range lo) (range hi) :=
    ⟨input.val,hBase ▸ input.property.1,input.property.2.1,input.property.2.2⟩
  let output' : HamiltonianChord Datum (range lo) (range hi) :=
    ⟨output.val,hBase ▸ output.property.1,output.property.2.1,output.property.2.2⟩
  have hSpectra (g : HamiltonianChord Datum (range lo) (range hi)) :
      ∃ gap, AdmissibleWeight δ gap ∧
        EndSpectralRealization Datum (cobordismFixedBoundary_embeddingBrane lo)
          (cobordismFixedBoundary_embeddingBrane hi) (fun _ x ↦ x) g gap := by
    cases forward
    · let hprof : ContDiff ℝ ∞ (WB).incomingProfile :=
        contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)
      have hProfile : profile WB false 0 chordStart = (WB).incomingProfile := by
        funext x
        simp [profile,compactClock_zero,PlanarGraphContinuation.height]
      have hBrane : cobordismFixedBoundary_embeddingBrane lo =
          lowerBrane G φ edge P₀ hprof :=
        relativeLowerBrane_congr_profile P₀ (profile_smooth WB false 0 chordStart) hprof hProfile
      let g' : HamiltonianChord Datum (lowerBrane G φ edge P₀ hprof).support
          (upperBrane edge hR s).support :=
        ⟨g.val,(congrArg BraneData.support hBrane) ▸ g.property.1,
          g.property.2.1,g.property.2.2⟩
      obtain ⟨gap,hWeight,hSpec⟩ := (incoming p b g').1
      exact ⟨gap,hWeight,relativeSpectra_congr hQ W s p b rfl hBrane.symm rfl hSpec⟩
    · let hprof : ContDiff ℝ ∞ (WB).outgoingProfile :=
        contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)
      have hProfile : profile WB true 0 chordStart = (WB).outgoingProfile := by
        funext x
        simp [profile,compactClock_zero,PlanarGraphContinuation.height]
      have hBrane : cobordismFixedBoundary_embeddingBrane lo =
          lowerBrane G φ edge P₀ hprof :=
        relativeLowerBrane_congr_profile P₀ (profile_smooth WB true 0 chordStart) hprof hProfile
      let g' : HamiltonianChord Datum (lowerBrane G φ edge P₀ hprof).support
          (upperBrane edge hR s).support :=
        ⟨g.val,(congrArg BraneData.support hBrane) ▸ g.property.1,
          g.property.2.1,g.property.2.2⟩
      obtain ⟨gap,hWeight,hSpec⟩ := (outgoing p b g').1
      exact ⟨gap,hWeight,relativeSpectra_congr hQ W s p b rfl hBrane.symm rfl hSpec⟩
  obtain ⟨gapPlus,hWeightPlus,hSpecPlus⟩ := hSpectra input'
  obtain ⟨gapMinus,hWeightMinus,hSpecMinus⟩ := hSpectra output'
  have hEnd := movingRelativeContinuation_fullEndJets_of_retainedRates hQ W s p b
    outgoing incoming Kplus Kminus bplus bminus p₀.1 p₀.2 u
  exact exists_actualRelativeMovingSection_fredholm WB forward hSymp
    Kplus.family Kminus.family bplus bminus p₀ lo hi K₀ hlo hSuppLo hSuppHi
    hLagLo hLagHi (retainedData_hamiltonian_zero hQ W s p b) input' output' u
    hWeightPlus hWeightMinus hSpecPlus hSpecMinus hEnd

end JainFirst.Unconditional.RelativeContinuationFredholm
