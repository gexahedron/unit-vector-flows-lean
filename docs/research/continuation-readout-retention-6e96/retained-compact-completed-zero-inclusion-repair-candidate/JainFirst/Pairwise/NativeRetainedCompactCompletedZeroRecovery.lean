module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactGeometryAttachment
public import JainFirst.NativePairedCompletedZeroRegularity
public import JainFirst.Pairwise.HamiltonianImageContinuationAmbientCoefficients
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsAnchoredLongitudinal
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsSelectedRecovery
public import JainFirst.Floer.V4.PairExistence.SphereProductStripLongitudinalL2
public import JainFirst.Floer.V4.PairExistence.SphereProductStripFiniteEnergy
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2TraceBound
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Every completed zero of the retained autonomous endpoint is a native strip

The supplied P, its tube, coefficient functions, full original chords and
weight are fixed throughout. At the original reference parameter, its own
completed equation gives weak Cauchy--Riemann regularity on both original
Lagrangian sides. The actual finite readout and normalization supply the
geometric data of the existing closed-strip regularity engine.

Positive original weight and subtraction at the original finite-energy
centre then give finite physical energy. No independent section is chosen,
and no native representability, desired smoothness, energy or index is
assumed for the unknown completed zero.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 NativeRelativeContinuation
  NativeSelectedContinuationSection JainFirst.NativePairedCompletedZero
  JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

private local instance retainedZeroFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

private local instance retainedZeroStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (planes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight planes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight planes 4)

section OriginalReadout

variable {D : Type} [Fintype D]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere)}
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form}
  {input output : C(ChordInterval, D → UnitSphere)}
  {v : ContinuationStrip K (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output}
  {δ cutoff : ℝ}

local notation "Fibre" => D → R²
local notation "Ambient" => D → Vec3
local notation "Target" => D → UnitSphere
local notation "Model" => sphereProductModel D
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

private theorem retainedReadout_background_smooth
    (C : FixedSphereProductReadout j₀ j₁ v δ cutoff) :
    ContDiffOn ℝ ∞ (C.background : Point → CompactReadoutJet D) Floer.closedStrip := by
  have hUD : UniqueDiffOn ℝ Floer.closedStrip := by
    have he : Floer.closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
      Set.ext (fun z ↦ by simp [Floer.closedStrip])
    rw [he]
    exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have hJet := C.feature_smooth.prodMk
    (C.feature_smooth.fderivWithin (m := ∞) hUD (by simp))
  exact hJet.congr C.background_jet

/-- The actual ambient extension uses this readout's original inclusion and
normalization; the original Hamiltonian is retained. -/
private def retainedReadout_autonomousGeometry
    (C : FixedSphereProductReadout j₀ j₁ v δ cutoff)
    (A : StripData form) (hform : form.IsNondegenerate) :
    AmbientGeometry (A := Ambient) A := by
  let Ka := ContinuationData.ofStripData A
  have hClock : ContDiff ℝ ∞
      (fun q : ℝ × Ambient ↦ (((0 : ℝ), q.1), q.2)) :=
    (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  refine
    { inclusion := incl
      inclusion_smooth := incl.contMDiff
      domain := C.ambientDomain
      domain_open := C.ambientDomain_open
      inclusion_mem := fun y ↦ C.inclusion_mem (mem_univ y)
      normalize := C.normalize
      normalize_smooth := C.normalize_smooth
      normalize_inclusion := C.normalize_leftInverse
      ambientJ := fun q ↦ continuationSpatialAmbientStructure incl C.normalize
        Ka.complexStructure ((0, q.1), q.2)
      ambientJ_smooth := ?_
      ambientJ_inclusion := ?_
      ambientX := fun q ↦ continuationSpatialAmbientHamiltonian (form := form)
        incl C.normalize Ka.hamiltonian ((0, q.1), q.2)
      ambientX_smooth := ?_
      ambientX_inclusion := ?_ }
  · exact (contDiffOn_continuationSpatialAmbientStructure incl C.normalize
      Ka.complexStructure C.ambientDomain_open incl.contMDiff C.normalize_smooth).comp
      hClock.contDiffOn (fun _ h ↦ ⟨mem_univ _, h.2⟩)
  · intro t y a
    have h := continuationSpatialAmbientStructure_apply_inclusion incl C.normalize
      Ka.complexStructure C.ambientDomain_open incl.contMDiff C.normalize_smooth
      C.inclusion_mem C.normalize_leftInverse (0, t) y a
    simpa only [Ka, ContinuationData.ofStripData,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp,
      ContMDiffAlmostComplexStructureFamily.ofContMDiff,
      ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk] using h
  · exact (contDiffOn_continuationSpatialAmbientHamiltonian incl C.normalize hform
      incl.contMDiff C.normalize_smooth Ka.hamiltonian).comp
      hClock.contDiffOn (fun _ h ↦ ⟨mem_univ _, h.2⟩)
  · intro t y
    exact continuationSpatialAmbientHamiltonian_apply_inclusion
      (form := form) incl C.normalize Ka.hamiltonian C.normalize_leftInverse (0, t) y

private def retainedReadout_physicalReadout
    (C : FixedSphereProductReadout j₀ j₁ v δ cutoff)
    (A : StripData form) (hform : form.IsNondegenerate)
    (b : StripW1p δ C.planes 4) (hb : b ∈ C.tube.region) :
    PhysicalReadout (retainedReadout_autonomousGeometry C A hform)
      C.tube b (CompactReadoutFeature D) where
  feature := C.feature
  feature_smooth := C.feature_smooth
  formula := C.readout
  formula_smooth := C.readout_smooth
  readback w hw := by
    change incl (stripMap (C.tube.map b) w) =
      C.readout (C.feature w, C.tube.fullBoundedValue b w)
    have hx : C.tube.fullBoundedValue b w ∈ ball 0 C.tube.radius :=
      C.tube.value_ball hb (closedStripValuePoint w)
    exact (congrArg incl (C.tube.stripMap_eq_tube_fullBoundedValue hb hw)).trans
      (C.readout_eq w hw _ hx).symm
  inverse w hw := by
    let x := C.tube.fullBoundedValue b w
    have hx : x ∈ ball (0 : Fibre) C.tube.radius :=
      C.tube.value_ball hb (closedStripValuePoint w)
    have hbg : C.background w ∈ C.backgroundDomain :=
      C.background_mem (subset_closure (mem_range_self w))
    have hdom := C.coefficientDomain
      (show (C.background w, x) ∈ C.backgroundDomain ×ˢ ball (0 : Fibre) C.tube.radius
        from ⟨hbg, hx⟩)
    change Injective (vertical C.readout ((C.background w).1, x)) ∧ _ at hdom
    have hI : Injective (vertical C.readout (C.feature w, x)) := by
      simpa only [C.background_jet w hw] using hdom.1
    refine ⟨cobordismFixedBoundary_smoothLeftInverse
      (vertical C.readout (C.feature w, x)), ?_⟩
    intro a
    change cobordismFixedBoundary_smoothLeftInverse
      (vertical C.readout (C.feature w, x))
        (vertical C.readout (C.feature w, x) a) = a
    exact cobordismFixedBoundary_smoothLeftInverse_left _ hI a

end OriginalReadout

section OriginalPacket

variable {Edge : Type} [Fintype Edge]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {A B H : StripData (sphereProductForm (Dart Edge))}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : HilbertParameters} {p₀ : ℝ × HilbertParameters}
  {L₀ L₁ : Set (Dart Edge → UnitSphere)}
  {input output : HamiltonianChord H L₀ L₁}
  {v : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val}
  {δ : ℝ}

local notation "Fibre" => Dart Edge → R²
local notation "Target" => Dart Edge → UnitSphere
local notation "Model" => sphereProductModel (Dart Edge)
local notation "Parameter" => ℝ × HilbertParameters
local notation "Jet" => CompactReadoutJet (Dart Edge)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion (Dart Edge)
local notation "hσ" => (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate

/-- Every regional zero of the supplied P, at its original autonomous
reference parameter, is smooth on both full Lagrangian edges and satisfies
the true original strip equation. The carrier, raw jet and core are unchanged. -/
theorem RetainedCompactSectionConstruction.completedZero_regular_at_autonomous
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ v δ)
    (hData : selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2 =
      ContinuationData.ofStripData H)
    (hLag₀ : hσ.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : hσ.IsLagrangianEmbedding I₁ j₁)
    (hδ : 0 ≤ δ)
    (b : StripW1p δ P.reference.planes 4) (hb : b ∈ P.reference.tube.region)
    (hz : P.sectionMap (b, p₀) = 0) :
    ContDiffOn ℝ ∞ (P.reference.tube.fullBoundedValue b : Point → Fibre) Floer.closedStrip ∧
      ContMDiffOn 𝓘(ℝ, Point) Model ∞
        (stripMap (P.reference.tube.map b)) Floer.closedStrip ∧
      (b.val : Point → Fibre × Fibre × Fibre) =ᵐ[μStrip]
        stripJet δ (P.reference.tube.fullBoundedValue b : Point → Fibre) ∧
      b ∈ P.reference.tube.core ∧
      (∀ z ∈ Floer.openStrip, stripResidual H (P.reference.tube.map b) z = 0) := by
  let C := P.reference
  have hp₀ : p₀ ∈ compactNeckNeighborhood p₀.1 :=
    mem_of_mem_nhds (compactNeckNeighborhood_mem_nhds p₀)
  have hbg := retainedReadout_background_smooth C
  let Φ : Point × Fibre → Parameter × (Jet × Fibre) :=
    fun q ↦ (p₀, C.background q.1, q.2)
  have hΦ : ContDiffOn ℝ ∞ Φ (Floer.closedStrip ×ˢ ball (0 : Fibre) C.tube.radius) :=
    contDiffOn_const.prodMk
      ((hbg.comp contDiff_fst.contDiffOn (fun _ h ↦ h.1)).prodMk contDiff_snd.contDiffOn)
  have hΦdom : MapsTo Φ (Floer.closedStrip ×ˢ ball (0 : Fibre) C.tube.radius)
      (univ ×ˢ (C.backgroundDomain ×ˢ ball (0 : Fibre) C.tube.radius)) :=
    fun q hq ↦ ⟨mem_univ _, C.background_mem (subset_closure (mem_range_self q.1)), hq.2⟩
  have hG := P.principal_smooth.comp hΦ hΦdom
  have hF := P.zeroth_smooth.comp hΦ hΦdom
  have hCoefficients (z : Point) (hz : z ∈ Floer.openStrip)
      (x : Fibre) (hx : x ∈ ball 0 C.tube.radius) :
      P.principal (p₀, C.background z, x) = C.tube.pairPrincipalInFrame H z x ∧
      P.zeroth (p₀, C.background z, x) = C.tube.pairZerothResidualInFrame H z x := by
    rw [P.principal_native p₀ hp₀ z hz x hx, P.zeroth_native p₀ hp₀ z hz x hx, hData]
    simp only [SpatialStripTube.continuationPrincipalInFrame,
      SpatialStripTube.pairPrincipalInFrame, SpatialStripTube.continuationZerothResidualInFrame,
      SpatialStripTube.pairZerothResidualInFrame, ContinuationData.ofStripData,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp,
      ContMDiffAlmostComplexStructureFamily.ofContMDiff,
      ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk, and_self]
  have hWeak : IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z x ↦ P.principal (p₀, C.background (z.re, z.im), x))
      (fun z x ↦ -P.zeroth (p₀, C.background (z.re, z.im), x))
      (fun z ↦ C.tube.fullBoundedValue b (z.re, z.im)) := by
    apply isWeakCauchyRiemannOn_complexClosedStrip (C.tube.fullBoundedValue b)
      (SpatialStripTube.coordinateWeakDerivative b)
      (fun z x ↦ P.principal (p₀, C.background z, x))
      (fun z x ↦ -P.zeroth (p₀, C.background z, x))
      (C.tube.fullBoundedValue b).continuous.continuousOn
      (C.tube.fullBoundedValue_memLp hδ b)
      (SpatialStripTube.coordinateWeakDerivative_memLp hδ b)
      (C.tube.fullBoundedValue_hasWeakFDeriv hδ b)
    obtain ⟨_, _, _, _, _, _, _, _, _, hWeakNative⟩ := P.nativeSection
    filter_upwards [hWeakNative b hb p₀ hp₀ hz,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z he hz
    have hx : C.tube.fullBoundedValue b z ∈ ball 0 C.tube.radius :=
      C.tube.value_ball hb (closedStripValuePoint z)
    rw [P.principal_native p₀ hp₀ z hz _ hx, P.zeroth_native p₀ hp₀ z hz _ hx]
    exact eq_neg_of_add_eq_zero_left he
  have hsmall : ‖C.tube.fullBoundedValue b‖ < C.tube.radius := by
    have h : b ∈ C.tube.region := hb
    rw [C.tube.region_eq_fullBoundedValue_preimage, mem_preimage, mem_ball_zero_iff] at h
    exact h
  have hLower (s : ℝ) : stripMap (C.tube.map b) (s, 0) ∈ range j₀ := by
    have h₀ : chordParameter 0 = chordStart := projIcc_of_mem zero_le_one chordStart.property
    change C.tube.map b (stripParameter s, chordParameter 0) ∈ _
    rw [h₀]
    exact (C.sides b hb s).1
  have hUpper (s : ℝ) : stripMap (C.tube.map b) (s, 1) ∈ range j₁ := by
    have h₁ : chordParameter 1 = chordFinish := projIcc_of_mem zero_le_one chordFinish.property
    change C.tube.map b (stripParameter s, chordParameter 1) ∈ _
    rw [h₁]
    exact (C.sides b hb s).2
  obtain ⟨y₀, _⟩ := v.atLower chordStart
  obtain ⟨y₁, _⟩ := v.atUpper chordStart
  have hdim₀ := hLag₀.isLagrangianMap.two_mul_finrank
    (hLag₀.isImmersion.mfderiv_injective (by simp) y₀)
  have hdim₁ := hLag₁.isLagrangianMap.two_mul_finrank
    (hLag₁.isImmersion.mfderiv_injective (by simp) y₁)
  exact completedWeakZero_regular
    (retainedReadout_autonomousGeometry C H hσ) C.tube hσ j₀ j₁ hLag₀ hLag₁
    hdim₀ hdim₁ (fun z x ↦ P.principal (p₀, C.background z, x))
    (fun z x ↦ P.zeroth (p₀, C.background z, x))
    C.tube.radius C.tube.radius_pos le_rfl hG hF hCoefficients hδ b hb hsmall
    hWeak hLower hUpper (retainedReadout_physicalReadout C H hσ b hb)

/-- Positive original weight makes every completed zero have finite
physical energy, by subtracting the readout at its original finite-energy
centre. The feature derivative bound comes from the retained background. -/
theorem RetainedCompactSectionConstruction.completedZero_finiteEnergy_at_autonomous
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ v δ)
    (g : FixedSphereProductReadoutGeometry P.reference)
    (hData : selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2 =
      ContinuationData.ofStripData H)
    (hLag₀ : hσ.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : hσ.IsLagrangianEmbedding I₁ j₁)
    (hδ : 0 < δ) (u : Strip H input output) (hPhysical : v.map = u.map)
    (b : StripW1p δ P.reference.planes 4) (hb : b ∈ P.reference.tube.region)
    (hz : P.sectionMap (b, p₀) = 0) :
    IntegrableOn (stripDensity H (P.reference.tube.map b)) Floer.openStrip := by
  let C := P.reference
  obtain ⟨hξ, hSmooth, _, _, hEq⟩ :=
    P.completedZero_regular_at_autonomous hData hLag₀ hLag₁ hδ.le b hb hz
  have hFeature : ContDiffOn ℝ ∞ (stripMap g.compactFeature) Floer.closedStrip := by
    simpa only [g.feature_eq_stripMap] using C.feature_smooth
  have hRead (z : Point) (hz : z ∈ Floer.closedStrip)
      (x : Fibre) (hx : x ∈ ball 0 C.tube.radius) :
      C.readout (stripMap g.compactFeature z, x) = incl (C.tube.tube (z, x)) := by
    rw [← g.feature_eq_stripMap]
    exact C.readout_eq z hz x hx
  have hFeatureBound (z : Point) (hz : z ∈ Floer.closedStrip) :
      ‖fderivWithin ℝ (stripMap g.compactFeature) Floer.closedStrip z‖ ≤ ‖C.background‖ := by
    have he := congrArg Prod.snd (C.background_jet z hz)
    change (C.background z).2 = fderivWithin ℝ C.feature Floer.closedStrip z at he
    rw [← g.feature_eq_stripMap, ← he]
    exact (norm_snd_le (C.background z)).trans (C.background.norm_coe_le_norm z)
  have hIncl : ⇑(cobordismFixedBoundary_sphereProductInclusion (Dart Edge)) =
      sphereProductInclusion (Dart Edge) := by
    rw [cobordismFixedBoundary_sphereProductInclusion,
      SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hCentre : MemLp
      (fun z ↦ fderiv ℝ (incl ∘ stripMap (C.tube.map 0)) z (1, 0)) 2 μStrip := by
    rw [C.map_zero, hPhysical]
    simpa only [hIncl] using
      sphereProduct_strip_longitudinal_memLp_two (Dart Edge) H u
  have hds := C.tube.continuation_memLp_physicalLongitudinal_anchored_two hδ b hb hξ
    g.compactFeature hFeature C.readout C.readout_smooth incl hRead
    ‖C.background‖ (norm_nonneg _) hFeatureBound hCentre
  exact sphereProduct_stripFiniteEnergy_of_longitudinal_memLp (Dart Edge) H
    (C.tube.map b) hSmooth hEq (by simpa only [hIncl] using hds)

/-- The literal map of every regional zero is a genuine native strip with
the original complete ordered chords and boundary supports. The support
inclusions describe the supplied original embeddings; no native solution
or zero-recovery conclusion is assumed. -/
theorem RetainedCompactSectionConstruction.exists_native_of_completedZero_at_autonomous
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ v δ)
    (g : FixedSphereProductReadoutGeometry P.reference)
    (hData : selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2 =
      ContinuationData.ofStripData H)
    (hLag₀ : hσ.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : hσ.IsLagrangianEmbedding I₁ j₁)
    (hLower : range j₀ ⊆ L₀) (hUpper : range j₁ ⊆ L₁)
    (hδ : 0 < δ) (u : Strip H input output) (hPhysical : v.map = u.map)
    (b : StripW1p δ P.reference.planes 4) (hb : b ∈ P.reference.tube.region)
    (hz : P.sectionMap (b, p₀) = 0) :
    ∃ w : Strip H input output, w.map = P.reference.tube.map b := by
  obtain ⟨_, hSmooth, _, _, hEq⟩ :=
    P.completedZero_regular_at_autonomous hData hLag₀ hLag₁ hδ.le b hb hz
  have hEnergy := P.completedZero_finiteEnergy_at_autonomous g hData hLag₀ hLag₁
    hδ u hPhysical b hb hz
  have hSides := NativeSelectedContinuationZeroCharts.continuation_selected_compactified_sides
    v P.reference.ends P.reference.sides b hb
  refine ⟨{
    map := P.reference.tube.map b
    atOutput := fun t ↦ (P.reference.ends b t).1
    atInput := fun t ↦ (P.reference.ends b t).2
    atLower := fun t ↦ hLower (hSides t).1
    atUpper := fun t ↦ hUpper (hSides t).2
    smooth := hSmooth
    equation := hEq
    finiteEnergy := hEnergy }, rfl⟩

end OriginalPacket
end JainFirst.Pairwise.NativeRelativeContinuationSection
