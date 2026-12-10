module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsInterior
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsFixedBoundary
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsMovingTrack
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Native.BlockF2TraceBound

/-!
# Research draft: completed-zero regularity in the exact moving chart

This file is outside the active implementation manifest and has not been
compiled. It applies existing weak CR, interior and boundary regularity to
the original completed coordinate and physical map. It never equips the
gauged centre with a continuation equation and never manufactures a breaking
frame record. Finite energy, native-to-weighted coverage and a local zero
homeomorphism are separate obligations.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Analysis JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeSelectedContinuationZeroCharts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {E H M Z Λ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable (S : SpatialStripTube I (M := M) δ planes)
  (D : ContinuationData form) (a : Λ)
  (background : Point →ᵇ Z) (U : Set Z)
  (G : Λ × (Z × E) → E →L[ℝ] E) (F : Λ × (Z × E) → E)
  (hG : ContDiffOn ℝ ∞ G (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))
  (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))
  (hBg : background ∈ boundedCompositionDomain U)
  (hGnative : ∀ z ∈ Floer.openStrip, ∀ v ∈ ball (0 : E) S.radius,
    G (a, background z, v) = S.continuationPrincipalInFrame D z v)
  (hFnative : ∀ z ∈ Floer.openStrip, ∀ v ∈ ball (0 : E) S.radius,
    F (a, background z, v) = S.continuationZerothResidualInFrame D z v)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
include hGnative hFnative in
/-- Convert the already proved native weak equation into the exact CR
predicate, retaining the original coordinate and its represented derivative. -/
theorem continuation_weakEquation_isWeakCauchyRiemannOn (hδ : 0 ≤ δ)
    {b : StripW1p δ planes 4} (hb : b ∈ S.region)
    (hWeakNative : ∀ᵐ z ∂ν, let ξ := S.fullBoundedValue b z
      coordinateWeakDerivative b z (1, 0) +
        S.continuationPrincipalInFrame D z ξ (coordinateWeakDerivative b z (0, 1)) +
        S.continuationZerothResidualInFrame D z ξ = 0) :
    IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z v ↦ G (a, background (z.re, z.im), v))
      (fun z v ↦ -F (a, background (z.re, z.im), v))
      (fun z ↦ S.fullBoundedValue b (z.re, z.im)) := by
  apply isWeakCauchyRiemannOn_complexClosedStrip (S.fullBoundedValue b)
    (coordinateWeakDerivative b) (fun z v ↦ G (a, background z, v))
    (fun z v ↦ -F (a, background z, v)) (S.fullBoundedValue b).continuous.continuousOn
    (S.fullBoundedValue_memLp hδ b) (coordinateWeakDerivative_memLp hδ b)
    (S.fullBoundedValue_hasWeakFDeriv hδ b)
  filter_upwards [hWeakNative,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hw hz
  have hx : S.fullBoundedValue b z ∈ ball 0 S.radius :=
    S.value_ball hb (closedStripValuePoint z)
  rw [hGnative z hz _ hx, hFnative z hz _ hx]
  exact eq_neg_of_add_eq_zero_left hw

include hG hF hBg hGnative hFnative in
/-- Interior smoothness for the literal tube at a fixed parameter, using
the full finite G/F representation and the same completed weak equation. -/
theorem continuation_weakEquation_smooth_interior (hδ : 0 ≤ δ)
    (hBgSmooth : ContDiffOn ℝ ∞ (background : Point → Z) Floer.openStrip)
    {b : StripW1p δ planes 4} (hb : b ∈ S.region)
    (hWeakNative : ∀ᵐ z ∂ν, let ξ := S.fullBoundedValue b z
      coordinateWeakDerivative b z (1, 0) +
        S.continuationPrincipalInFrame D z ξ (coordinateWeakDerivative b z (0, 1)) +
        S.continuationZerothResidualInFrame D z ξ = 0) :
    ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → E) Floer.openStrip ∧
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map b)) Floer.openStrip := by
  let e : ℂ ≃L[ℝ] Point := Complex.equivRealProdCLM
  let Ω : Opens ℂ := ⟨{z | (z.re, z.im) ∈ Floer.openStrip},
    isOpen_Ioo.preimage Complex.continuous_im⟩
  let V : Set (ℂ × E) := (Ω : Set ℂ) ×ˢ ball 0 S.radius
  let feature (q : ℂ × E) : Λ × (Z × E) := (a, background (q.1.re, q.1.im), q.2)
  have hbg : ContDiffOn ℝ ∞ (fun z : ℂ ↦ background (z.re, z.im)) (Ω : Set ℂ) :=
    hBgSmooth.comp e.toContinuousLinearMap.contDiff.contDiffOn (fun _ hz ↦ hz)
  have hfeature : ContDiffOn ℝ ∞ feature V :=
    contDiffOn_const.prodMk
      ((hbg.comp contDiff_fst.contDiffOn (fun (q : ℂ × E) (hq : q ∈ V) ↦ hq.1)).prodMk
        contDiff_snd.contDiffOn)
  have hmaps : MapsTo feature V (univ ×ˢ (U ×ˢ ball 0 S.radius)) := fun q hq ↦
    ⟨mem_univ _, hBg (subset_closure (mem_range_self (q.1.re, q.1.im))), hq.2⟩
  have hgraph : ∀ z ∈ (Ω : Set ℂ), (z, S.fullBoundedValue b (z.re, z.im)) ∈ V :=
    fun z hz ↦ ⟨hz, S.value_ball hb (closedStripValuePoint (z.re, z.im))⟩
  have hJ2 : ∀ᵐ z ∂volume.restrict (Ω : Set ℂ),
      G (a, background (z.re, z.im), S.fullBoundedValue b (z.re, z.im)) *
        G (a, background (z.re, z.im), S.fullBoundedValue b (z.re, z.im)) = -1 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    have hx : S.fullBoundedValue b (z.re, z.im) ∈ ball 0 S.radius := (hgraph z hz).2
    rw [hGnative _ hz _ hx]
    exact S.continuationPrincipalInFrame_mul_self D (z.re, z.im) hx
  have hweak := (S.continuation_weakEquation_isWeakCauchyRiemannOn D a background
    G F hGnative hFnative hδ hb hWeakNative).mono
      (show (Ω : Set ℂ) ⊆ complexClosedStrip from fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hc : ContDiffOn ℝ ∞ (fun z : ℂ ↦ S.fullBoundedValue b (z.re, z.im)) (Ω : Set ℂ) :=
    TauCeti.contDiffOn_of_isWeakCauchyRiemannOn (p := 4) (Ω := Ω) (W := V)
      (J := fun z v ↦ G (a, background (z.re, z.im), v))
      (η := fun z v ↦ -F (a, background (z.re, z.im), v))
      (by norm_num) (Ω.isOpen.prod isOpen_ball) (hG.comp hfeature hmaps)
      (hF.comp hfeature hmaps).neg hgraph hJ2 hweak
  have hback : MapsTo e.symm Floer.openStrip (Ω : Set ℂ) := by
    intro w hw
    change e (e.symm w) ∈ Floer.openStrip
    simpa only [e.apply_symm_apply] using hw
  have hp := hc.comp e.symm.toContinuousLinearMap.contDiff.contDiffOn hback
  change ContDiffOn ℝ ∞ (fun w ↦ S.fullBoundedValue b (e (e.symm w))) Floer.openStrip at hp
  have hval : ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → E) Floer.openStrip := by
    simpa only [e.apply_symm_apply] using hp
  refine ⟨hval, ?_⟩
  have htube := S.tube_smooth.comp ((contDiff_id.contDiffOn.prodMk hval).contMDiffOn)
    (show MapsTo (fun w : Point ↦ (w, S.fullBoundedValue b w)) Floer.openStrip
      (Floer.closedStrip ×ˢ ball (0 : E) S.radius) from fun w hw ↦
        ⟨Ioo_subset_Icc_self hw, S.value_ball hb (closedStripValuePoint w)⟩)
  apply htube.congr
  intro w hw
  change stripMap (S.map b) w = S.tube (w, S.fullBoundedValue b w)
  rw [S.stripMap_eq_tube hb (Ioo_subset_Icc_self hw), S.fullBoundedValue_apply]
  exact congrArg (fun x ↦ S.tube (w, S.value b x))
    (Subtype.ext (closedStripValuePoint_coe (Ioo_subset_Icc_self hw))).symm

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

include hG hF hBg hGnative hFnative in
/-- The same completed weak solution is physically smooth on the closed
strip for its actual moving lower track and fixed upper embedding. -/
theorem continuation_weakEquation_smooth_closedStrip_moving (hδ : 0 ≤ δ)
    (hBgSmooth : ContDiffOn ℝ ∞ (background : Point → Z) Floer.openStrip)
    {b : StripW1p δ planes 4} (hb : b ∈ S.region)
    (hWeakNative : ∀ᵐ z ∂ν, let ξ := S.fullBoundedValue b z
      coordinateWeakDerivative b z (1, 0) +
        S.continuationPrincipalInFrame D z ξ (coordinateWeakDerivative b z (0, 1)) +
        S.continuationZerothResidualInFrame D z ξ = 0)
    (hω : form.IsNondegenerate)
    (g : ℝ × N₀ → M) (hg : ContMDiff (𝓘(ℝ).prod I₀) I ∞ g)
    (hEmb : Manifold.IsSmoothEmbedding (𝓘(ℝ).prod I₀)
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) I) ∞ (boundaryTrackGraph g))
    (hLag : ∀ s, hω.IsLagrangianEmbedding I₀ (fun p ↦ g (s, p)))
    (j₁ : SmoothEmbedding I₁ I ∞ N₁ M) (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (hSides : ∀ s, S.map b (stripParameter s, chordStart) ∈ range (fun p ↦ g (s, p)) ∧
      S.map b (stripParameter s, chordFinish) ∈ range j₁) :
    ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map b)) Floer.closedStrip := by
  let principal : Point → E → E →L[ℝ] E := fun z v ↦ G (a, background z, v)
  let zeroth : Point → E → E := fun z v ↦ F (a, background z, v)
  have hCoefficients : ∀ z ∈ Floer.openStrip, ∀ v ∈ ball (0 : E) S.radius,
      principal z v = S.continuationPrincipalInFrame D z v ∧
        zeroth z v = S.continuationZerothResidualInFrame D z v :=
    fun z hz v hv ↦ ⟨hGnative z hz v hv, hFnative z hz v hv⟩
  have hWeak := S.continuation_weakEquation_isWeakCauchyRiemannOn D a background
    G F hGnative hFnative hδ hb hWeakNative
  have hLowerTrace (s : ℝ) :
      ((s : ℂ), stripMap (S.map b) (stripBoundaryPoint false (s : ℂ))) ∈
        range (boundaryTrackGraph g) := by
    obtain ⟨p, hp⟩ := (hSides s).1
    refine ⟨(s, p), Prod.ext rfl ?_⟩
    rw [stripBoundaryPoint_ofReal]
    have h₀ : chordParameter 0 = chordStart := projIcc_of_mem zero_le_one chordStart.property
    change g (s, p) = S.map b (stripParameter (1 * s), chordParameter 0)
    simpa only [one_mul, h₀] using hp
  have hUpperTrace (s : ℝ) :
      stripMap (S.map b) (stripBoundaryPoint true (s : ℂ)) ∈ range j₁ := by
    rw [stripBoundaryPoint_ofReal]
    have h₁ : chordParameter 1 = chordFinish := projIcc_of_mem zero_le_one chordFinish.property
    change S.map b (stripParameter ((-1) * s), chordParameter 1) ∈ range j₁
    rw [h₁]
    exact (hSides ((-1) * s)).2
  have hInterior := (S.continuation_weakEquation_smooth_interior D a background U G F hG hF
    hBg hGnative hFnative hδ hBgSmooth hb hWeakNative).2
  intro z hz
  rcases z with ⟨s, t⟩
  change 0 ≤ t ∧ t ≤ 1 at hz
  rcases eq_or_lt_of_le hz.1 with h0 | h0
  · subst t
    exact continuation_completed_physicallySmooth_at_track_edge S b hb D hω
      principal zeroth hCoefficients hWeak g hg hEmb hLag false s hLowerTrace
  rcases eq_or_lt_of_le hz.2 with h1 | h1
  · subst t
    exact continuation_completed_physicallySmooth_at_fixed_edge S b hb D hω
      principal zeroth hCoefficients hWeak j₁ hj₁ true s hUpperTrace
  have hi : (s, t) ∈ Floer.openStrip := ⟨h0, h1⟩
  have ho : IsOpen (Floer.openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
  exact ((hInterior (s, t) hi).contMDiffAt (ho.mem_nhds hi)).contMDiffWithinAt

end JainFirst.NativeInterface.V2.SpatialStripTube

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeSelectedContinuationZeroCharts
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 9000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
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
local notation "Lower" => ℝ × (V → TrineLevel)
local notation "IL" => (ModelWithCorners.prod 𝓘(ℝ) (nativeVertexModel V))

local instance movingRegularityTraceAtlas :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingRegularityTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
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
  (Kplus : Family G φ edge hRef Up hUp hR WB s a Datum forward)
  (Kminus : Family G φ edge hRef Up hUp hR WB s a Datum (!forward))
  (bplus bminus : Λ) (p₀ : Parameter)
  {input output : HamiltonianChord Datum
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward chordStart)
    (upperBrane edge hR s).support}
  (u : ContinuationStrip
    (translatedData Kplus.family Kminus.family bplus bminus p₀.1 p₀.2)
    (lowerTrack G edge hRef Up hUp WB a forward p₀.1)
    (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)
  {δ : ℝ}
  (C : RetainedMovingReferenceReadout hQ W s p b Kplus Kminus bplus bminus p₀ u δ)

/-- The actual retained first-jet background is smooth; this follows from
the existing feature and exact first-jet identity, with no new regularity input. -/
theorem RetainedMovingReferenceReadout.background_smooth :
    ContDiffOn ℝ ∞ (C.background : Point → ReferenceJet RD) Floer.closedStrip :=
  (C.feature_smooth.prodMk
    (C.feature_smooth.fderivWithin (m := ∞) uniqueDiffOn_closedStrip (by simp))).congr
      C.background_jet

/-- Construction-time provenance for the same moving section and its
literal state linearization. The full G/F, weight, background, domain,
radius and actual native data are retained together. This record is not
inferred from an unrelated section or from the erased outer existential. -/
structure RetainedMovingSectionCoefficients
    (Ψ : StripW1p δ C.planes 4 × Parameter → TargetLp)
    (L : StripW1p δ C.planes 4 →L[ℝ] TargetLp) where
  principal : Parameter × (ReferenceJet RD × Fibre) → Fibre →L[ℝ] Fibre
  zeroth : Parameter × (ReferenceJet RD × Fibre) → Fibre
  principal_smooth : ContDiffOn ℝ ∞ principal
    (univ ×ˢ (C.backgroundDomain ×ˢ ball (0 : Fibre) C.tube.radius))
  zeroth_smooth : ContDiffOn ℝ ∞ zeroth
    (univ ×ˢ (C.backgroundDomain ×ˢ ball (0 : Fibre) C.tube.radius))
  principal_native : ∀ q ∈ movingNeckNeighborhood p₀.1, ∀ z ∈ Floer.openStrip,
    ∀ v ∈ ball (0 : Fibre) C.tube.radius,
      principal (q, C.background z, v) =
        (relativeMovingTube WB forward C.tube p₀.1 q.1).continuationPrincipalInFrame
          (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2) z v
  zeroth_native : ∀ q ∈ movingNeckNeighborhood p₀.1, ∀ z ∈ Floer.openStrip,
    ∀ v ∈ ball (0 : Fibre) C.tube.radius,
      zeroth (q, C.background z, v) =
        (relativeMovingTube WB forward C.tube p₀.1 q.1).continuationZerothResidualInFrame
          (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2) z v
  section_eq : Ψ = C.tube.spatialRelativeSection C.background C.backgroundDomain
    C.backgroundDomain_open p₀ principal zeroth principal_smooth zeroth_smooth (|p₀.1| + 3)
  linearization_eq : L = C.tube.spatialLinearization C.background C.backgroundDomain
    C.backgroundDomain_open (fun x ↦ principal (p₀, x)) (fun x ↦ zeroth (p₀, x))
    (contDiffOn_coeff_freeze p₀ principal_smooth) (contDiffOn_coeff_freeze p₀ zeroth_smooth)

/-- Retain the exact G/F already chosen by the construction. Both section
and derivative equalities are definitional; no new choice is performed. -/
def RetainedMovingSectionCoefficients.ofCoefficients
    (Gcoef : Parameter × (ReferenceJet RD × Fibre) → Fibre →L[ℝ] Fibre)
    (Fcoef : Parameter × (ReferenceJet RD × Fibre) → Fibre)
    (hG : ContDiffOn ℝ ∞ Gcoef
      (univ ×ˢ (C.backgroundDomain ×ˢ ball (0 : Fibre) C.tube.radius)))
    (hF : ContDiffOn ℝ ∞ Fcoef
      (univ ×ˢ (C.backgroundDomain ×ˢ ball (0 : Fibre) C.tube.radius)))
    (hGn : ∀ q ∈ movingNeckNeighborhood p₀.1, ∀ z ∈ Floer.openStrip,
      ∀ v ∈ ball (0 : Fibre) C.tube.radius,
        Gcoef (q, C.background z, v) =
          (relativeMovingTube WB forward C.tube p₀.1 q.1).continuationPrincipalInFrame
            (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2) z v)
    (hFn : ∀ q ∈ movingNeckNeighborhood p₀.1, ∀ z ∈ Floer.openStrip,
      ∀ v ∈ ball (0 : Fibre) C.tube.radius,
        Fcoef (q, C.background z, v) =
          (relativeMovingTube WB forward C.tube p₀.1 q.1).continuationZerothResidualInFrame
            (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2) z v) :
    RetainedMovingSectionCoefficients hQ W s p b Kplus Kminus bplus bminus p₀ u C
      (C.tube.spatialRelativeSection C.background C.backgroundDomain
        C.backgroundDomain_open p₀ Gcoef Fcoef hG hF (|p₀.1| + 3))
      (C.tube.spatialLinearization C.background C.backgroundDomain C.backgroundDomain_open
        (fun x ↦ Gcoef (p₀, x)) (fun x ↦ Fcoef (p₀, x))
        (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)) where
  principal := Gcoef
  zeroth := Fcoef
  principal_smooth := hG
  zeroth_smooth := hF
  principal_native := hGn
  zeroth_native := hFn
  section_eq := rfl
  linearization_eq := rfl

variable {Ψ : StripW1p δ C.planes 4 × Parameter → StripLp
    (E := ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (RemainingDart edge → EuclideanSpace ℝ (Fin 2)))) 4}
  {L : StripW1p δ C.planes 4 →L[ℝ] StripLp
    (E := ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (RemainingDart edge → EuclideanSpace ℝ (Fin 2)))) 4}
  (A : RetainedMovingSectionCoefficients hQ W s p b Kplus Kminus bplus bminus p₀ u C Ψ L)

/-- Every regional completed zero of the exact attached section is smooth
on the full closed strip at its own parameter. The original moving lower
track and unchanged upper embedding discharge all boundary-geometry inputs. -/
theorem RetainedMovingSectionCoefficients.completed_zero_smooth_closedStrip
    (hδ : 0 ≤ δ) {v : StripW1p δ C.planes 4} (hv : v ∈ C.tube.region)
    (q : Parameter) (hq : q ∈ movingNeckNeighborhood p₀.1) (hZero : Ψ (v, q) = 0) :
    ContMDiffOn 𝓘(ℝ, Point) Model ∞
      (stripMap ((relativeMovingTube WB forward C.tube p₀.1 q.1).map v)) Floer.closedStrip := by
  let Sq := relativeMovingTube WB forward C.tube p₀.1 q.1
  let Dq := translatedData Kplus.family Kminus.family bplus bminus q.1 q.2
  have hFreeze := moving_coefficient_freeze WB forward Kplus.family Kminus.family
    bplus bminus C.tube p₀ C.background A.zeroth A.zeroth_native
  have hMap : (C.tube.postcomposeContinuationGauge
      (relativeContinuationTubeGauge WB forward p₀.1 p₀.1)).map 0 = u.map := by
    change (relativeMovingTube WB forward C.tube p₀.1 p₀.1).map 0 = u.map
    rw [relativeMovingTube_map_reference]
    exact C.map_zero
  have hZero' : C.tube.spatialRelativeSection C.background C.backgroundDomain
      C.backgroundDomain_open p₀ A.principal A.zeroth A.principal_smooth A.zeroth_smooth
        (|p₀.1| + 3) (v, q) = 0 := by
    rw [← A.section_eq]
    exact hZero
  have hWeak : ∀ᵐ z ∂ν, let ξ := Sq.fullBoundedValue v z
      SpatialStripTube.coordinateWeakDerivative v z (1, 0) +
        Sq.continuationPrincipalInFrame Dq z ξ
          (SpatialStripTube.coordinateWeakDerivative v z (0, 1)) +
        Sq.continuationZerothResidualInFrame Dq z ξ = 0 :=
    C.tube.nativeRelativeContinuation_gauge_completed_zero_weakEquation
      (fun r : Parameter ↦ translatedData Kplus.family Kminus.family bplus bminus r.1 r.2)
      p₀ (fun r : Parameter ↦ relativeContinuationTubeGauge WB forward p₀.1 r.1)
      u hMap C.background C.backgroundDomain C.backgroundDomain_open A.principal A.zeroth
      A.principal_smooth A.zeroth_smooth C.background_mem
      (movingNeckNeighborhood p₀.1) (movingNeckNeighborhood_mem_nhds p₀)
      A.principal_native A.zeroth_native (|p₀.1| + 3) hFreeze hv q hq hZero'
  let hω : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic RD)).isNondegenerate
  let j₀ := lowerEmbedding G φ edge P₀ (profile_smooth WB forward 0 chordStart)
  let k : ℝ → ℝ := fun r ↦ compactClock forward q.1 (stripParameter r) -
    compactClock forward 0 (stripParameter r)
  let g : ℝ × Lower → Target := fun x ↦ planarGaugeMotion WB (k x.1) (j₀ x.2)
  have hk : ContDiff ℝ ∞ k :=
    ((contDiff_compactClock_stripParameter forward).comp
      (contDiff_const.prodMk contDiff_id)).sub
      ((contDiff_compactClock_stripParameter forward).comp
        (contDiff_const.prodMk contDiff_id))
  have hg : ContMDiff (𝓘(ℝ).prod IL) Model ∞ g :=
    (contMDiff_planarGaugeMotion WB).comp
      ((hk.contMDiff.comp contMDiff_fst).prodMk (j₀.contMDiff.comp contMDiff_snd))
  have hEmb := movingTrackGraph_isSmoothEmbedding WB k hk j₀
  have hLag (r : ℝ) : hω.IsLagrangianEmbedding IL (fun x ↦ g (r, x)) := by
    have h := lowerSlice_isLagrangian G φ edge hRef Up hUp WB a forward q.1 (stripParameter r)
    change hω.IsLagrangianEmbedding
      (lowerBrane G φ edge P₀ (profile_smooth WB forward q.1 (stripParameter r))).model
      (lowerBrane G φ edge P₀ (profile_smooth WB forward q.1 (stripParameter r))).embedding at h
    rw [← retainedReferenceLowerGauge_eq_actualLower (G := G) (φ := φ) (edge := edge)
      (a := a) W forward q.1 (stripParameter r)] at h
    change hω.IsLagrangianEmbedding IL (fun x : Lower ↦
      planarGaugeMotion WB (sectionGaugeClock forward 0 q.1 (stripParameter r, chordStart))
        (j₀ x)) at h
    simpa only [sectionGaugeClock, chordStart, sub_zero, one_mul] using h
  have hTrack (r : ℝ) : range (fun x ↦ g (r, x)) =
      cobordismFixedBoundaryLower (profile WB forward q.1 (stripParameter r)) K₀ := by
    have h := congrArg (fun B : BraneData Model Target ↦ B.support)
      (retainedReferenceLowerGauge_eq_actualLower (G := G) (φ := φ) (edge := edge)
        (a := a) W forward q.1 (stripParameter r))
    change range (fun x : Lower ↦
      planarGaugeMotion WB (sectionGaugeClock forward 0 q.1 (stripParameter r, chordStart))
        (j₀ x)) = (lowerBrane G φ edge P₀
          (profile_smooth WB forward q.1 (stripParameter r))).support at h
    rw [lowerBrane_support] at h
    simpa only [sectionGaugeClock, chordStart, sub_zero, one_mul] using h
  have hSides (r : ℝ) : Sq.map v (stripParameter r, chordStart) ∈ range (fun x ↦ g (r, x)) ∧
      Sq.map v (stripParameter r, chordFinish) ∈ range (upperEmbedding edge hR s) := by
    rw [hTrack]
    exact C.relativeTube_sides WB forward q.1 v hv r
  have hBgSmooth := RetainedMovingReferenceReadout.background_smooth
    hQ W s p b Kplus Kminus bplus bminus p₀ u C
  exact Sq.continuation_weakEquation_smooth_closedStrip_moving Dq q
    C.background C.backgroundDomain A.principal A.zeroth A.principal_smooth A.zeroth_smooth
    C.background_mem (A.principal_native q hq) (A.zeroth_native q hq) hδ
    (hBgSmooth.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)) hv hWeak hω g hg hEmb hLag
    (upperEmbedding edge hR s) (upperEmbedding_isLagrangian edge hR s) hSides

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
