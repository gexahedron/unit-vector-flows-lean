module

public import JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption
public import JainFirst.Unconditional.ContinuationIdentityFace.Index
public import JainFirst.Unconditional.ContinuationIdentityFace.ExactConjugacy
public import JainFirst.Unconditional.ContinuationIdentityFace.PrescribedNormalizer
public import JainFirst.Unconditional.ContinuationIdentityFace.SameCompactTube

/-!
# The index of the originally supplied native identity section

Every original native packet has the same actual Fredholm index as the
retained cylindrical operator. Its own reference frame and compact tube
construct an auxiliary ordinary section with the certified normalizer.
Equality on the physical core identifies the supplied state derivative;
the exact bounded change of frame then preserves its Fredholm index.

The packet, its section, its derivative and its original weight stay
literal. No stronger replacement selector or numerical index premise is
used. The comparison applies in particular to the existing weak selector.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationIdentityFace

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise
open JainFirst.Unconditional.RelativeIdentityRegularity
open JainFirst.Unconditional.RelativeIdentityRegularity.Adoption

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

section ReferenceComparison

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ}
  {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁}
  (u : Strip A input output)
  (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix)
  (h₀ : ∀ s, u.map (s, chordStart) ∈ range j₀)
  (h₁ : ∀ s, u.map (s, chordFinish) ∈ range j₁)

include hZero in
private theorem actual_reference_fredholm_index
    (C : CobordismFixedBoundarySpatialSectionData A T δ
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁))
    (hFred : C.linearization.IsFredholm) (hδ : 0 ≤ δ)
    (m : C(Square, M)) (hm : m = u.map)
    (G : CobordismFixedBoundaryAmbientFrame i m)
    (T' : CobordismFixedBoundaryCompactTube i j₀ j₁ m G.matrix)
    (lo : ∀ s, m (s, chordStart) ∈ range j₀)
    (hi : ∀ s, m (s, chordFinish) ∈ range j₁)
    (planes : Bool → ℝ → Submodule ℝ E)
    (hPlanes : planes = cobordismFixedBoundaryTracePlanes j₀ j₁ m G.frame lo hi)
    (hFeature : ∃ B ≥ 0, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (cobordismFixedBoundary_physicalFeatures i m G.matrix)
        Floer.closedStrip z‖ ≤ B)
    (S : SpatialStripTube I (M := M) δ planes)
    (hTube : S.compactTube = T'.tube)
    (Ψ : StripW1p δ planes 4 → StripLp (E := E) 4)
    (L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4)
    (hContinuous : ContinuousOn Ψ S.region)
    (hSlice : HasFDerivAt Ψ L 0)
    (hIdentity : ∀ b ∈ S.core, (Ψ b : Point → E) =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.1|) • S.frame b z
        (continuationNativeResidual (ContinuationData.ofStripData A) (S.map b) z)) :
    L.IsFredholm ∧ L.index = C.linearization.index := by
  subst m
  obtain ⟨B, _, hB⟩ := hFeature
  obtain ⟨C', hNormalize, _⟩ :
      ∃ C' : CobordismFixedBoundarySpatialSectionData A T' δ planes,
        C'.normalize = C.normalize ∧ C'.O = C.O := by
    rw [hPlanes]
    exact exists_actualSpatialSection_with_normalizer u hZero G T' lo hi B hB δ hδ
      C.O C.O_open C.ambientInclusion C.normalize C.normalize_smooth C.normalize_left
  have hD : fderiv ℝ Ψ 0 = C'.linearization :=
    identity_fderiv_eq_certifiedLinearization_of_same_compactTube_planes
      u T' lo hi hPlanes hZero C' S hTube Ψ hContinuous hIdentity
  have hL : L = C'.linearization := hSlice.fderiv.symm.trans hD
  rw [hL]
  exact linearizations_fredholm_index_eq_of_same_normalization_planes
    u hZero T T' h₀ h₁ hPlanes C C' hNormalize hδ hFred

end ReferenceComparison

open JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalEndData.Selection
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CylindricalRegularity.Aligned
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)

private local instance retainedComparisonStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

private local instance retainedComparisonStateParameterNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ ((StripW1p weight boundaryPlanes 4) × Parameter) := Prod.normedSpace

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance retainedComparisonTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance retainedComparisonTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : Λ)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "P₀" => originalHeightData hRef Up hUp a (∅, false)

variable {forward : Bool}
  (Kplus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (Kminus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (bplus bminus : HilbertParameters) (c : Λ × Λ)
  {input output : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge
      (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart)
    (upperBrane edge hR s).support}
  (u₀ : ContinuationStrip
    (translatedData Kplus.family Kminus.family bplus bminus 0 c)
    (lowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) a forward 0)
    (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)
  {r η δ : ℝ}
  (sel : RetainedMemberSelection hQ W
    (profile_smooth (NativeCylindricalAdmissible.bufferedWindow W) forward 0 chordStart) p s b r η)
  (hReg : RetainedProfileRegular hQ W
    (profile_smooth (NativeCylindricalAdmissible.bufferedWindow W) forward 0 chordStart) p s b sel δ)
  (P : NativeSectionChosen hQ W s p b Kplus Kminus bplus bminus (0,c) u₀ δ)

local notation "v" => zeroNeckOrdinaryStrip hQ W s p b Kplus Kminus bplus bminus c u₀
local notation "jLo" => lowerEmbedding G φ edge P₀ (profile_smooth WB forward 0 chordStart)
local notation "jHi" => upperEmbedding edge hR s
local notation "hRangeLo" => lowerEmbedding_range G φ edge P₀ (profile_smooth WB forward 0 chordStart)
local notation "hRangeHi" => upperEmbedding_range edge hR s

include hReg

/-- Every originally supplied native packet has the certified full index.
This applies to the existing selected packet without changing any choice. -/
theorem retainedNativeSection_fredholm_index :
    P.stateDerivative.IsFredholm ∧ P.stateDerivative.index =
      CrossBlock.levelIndex RD jLo jHi hRangeLo hRangeHi sel v := by
  let family := CrossBlock.family RD jLo jHi hRangeLo hRangeHi sel v
  let lo := CrossBlock.lower_mem_range RD jLo hRangeLo v
  let hi := CrossBlock.upper_mem_range RD jHi hRangeHi v
  obtain ⟨C, hCertificate, _⟩ := hReg.2.2 v
  have hBase : sectionGaugePhysicalMap WB forward 0 0 u₀.map =
      (zeroNeckOrdinaryStrip hQ W s p b Kplus Kminus bplus bminus c u₀).map :=
    sectionGaugePhysicalMap_reference WB forward 0 u₀.map
  have hTube : P.reference.tube = P.reference.rawTube :=
    P.reference.tube_eq_relative_raw.trans
      (relativeMovingTube_eq_reference WB forward P.reference.rawTube 0)
  have hCompact : P.reference.tube.compactTube = P.reference.referenceCompactTube.tube := by
    rw [hTube]
    exact P.reference.raw_compactTube
  rcases P.properties with ⟨hSmooth, _, hSlice, _, _, _, hCore, _, _⟩
  have hComparison := actual_reference_fredholm_index
    v (retainedData_hamiltonian_zero hQ W s p b) family.tube lo hi
    C hCertificate.fredholm hReg.1.le
    (sectionGaugePhysicalMap WB forward 0 0 u₀.map) hBase
    P.reference.referenceFrame P.reference.referenceCompactTube
    P.reference.referenceLower P.reference.referenceUpper
    P.reference.planes P.reference.planes_eq_reference
    P.reference.referenceFeature_firstJetBound P.reference.tube hCompact
    (fun x ↦ P.sectionMap (x,(0,c))) P.stateDerivative
    (hSmooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx ↦ ⟨hx,mem_univ _⟩)) hSlice
    (fun x hx ↦ moving_identity_readout WB forward Kplus.family Kminus.family
      bplus bminus P.reference.tube P.sectionMap
      (fun y hy q hq ↦ (hCore y hy q hq).2) c hx)
  exact ⟨hComparison.1,hComparison.2.trans hCertificate.index_eq_reference⟩

/-- Translation gives strictly positive index to every nonstationary
zero-neck solution, measured in the originally supplied native packet. -/
theorem retainedNativeSection_index_pos_of_nonstationary
    (hNonstationary :
      (zeroNeckOrdinaryStrip hQ W s p b Kplus Kminus bplus bminus c u₀).Nonstationary) :
    0 < P.stateDerivative.index := by
  rw [(retainedNativeSection_fredholm_index hQ W s p b Kplus Kminus bplus bminus
    c u₀ sel hReg P).2]
  exact CrossBlock.levelIndex_pos_of_regular_nonstationary RD jLo jHi hRangeLo hRangeHi
    sel v (hReg.2.2 v) hNonstationary

/-- Zero actual state index excludes nonstationarity for this original
packet, on every native solution and every retained relative parameter. -/
theorem retainedNativeSection_not_nonstationary_of_index_zero
    (hIndex : P.stateDerivative.index = 0) :
    ¬ (zeroNeckOrdinaryStrip hQ W s p b Kplus Kminus bplus bminus c u₀).Nonstationary := by
  intro hNonstationary
  have hPositive := retainedNativeSection_index_pos_of_nonstationary hQ W s p b
    Kplus Kminus bplus bminus c u₀ sel hReg P hNonstationary
  rw [hIndex] at hPositive
  exact (lt_irrefl (0 : ℤ)) hPositive

end JainFirst.Unconditional.ContinuationIdentityFace
