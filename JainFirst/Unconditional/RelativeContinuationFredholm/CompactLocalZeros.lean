module

public import JainFirst.Unconditional.RelativeContinuationFredholm.CompactSelected
public import JainFirst.Unconditional.RelativeHomotopyChartCover.NativeTransitions
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeRecovery
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeCoverage
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingHomeomorph
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsRelativeFactor
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsPhysicalReadout
import all JainFirst.Floer.ContinuationCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral

/-!
# Native zero charts for compact round trips

Use the section, geometry and Fredholm derivative of one retained construction.
Bounded values can be read continuously from its physical maps. A completed
zero recovers a genuine finite-energy solution, and a nearby native solution
lifts into the same tube. This yields a joint homeomorphism even at zero neck.

The recovery and value-factorization arguments adapt the compact chart work
in dc0622104da5c7c87f05c5b869f4b43d0650fbe2. The selected graph applications
below obtain the two operator properties from this very section.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeContinuationFredholm

open JainFirst.Pairwise
open Pairwise.NativeRelativeContinuationMoving
open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  Unconditional.ContinuationNearbyCoordinates Pairwise.NativeSelectedContinuationSection
  Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 10000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)

private local instance compactLocalStateNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

section Compact

variable {Edge : Type} [Fintype Edge]
local notation "Target" => Dart Edge → UnitSphere
local notation "Model" => sphereProductModel (Dart Edge)
local notation "Form" => sphereProductForm (Dart Edge)
local notation "hω" => sphereProductForm_isSymplectic (Dart Edge)
local notation "Square" => ChordInterval × ChordInterval
local notation "Parameter" => ℝ × HilbertParameters

section Retained

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData (sphereProductForm (Dart Edge))}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : HilbertParameters} {p₀ : Parameter}
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {input output : C(ChordInterval, Dart Edge → UnitSphere)}
  {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output}
  {δ : ℝ}
  (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ)

/-- Both coordinates of the parameter and the whole strip are read out by
the homeomorphism. Its source lies inside the region of the original tube. -/
def CompactJointZeroChart (L₀ L₁ : Set Target) (centre : C(Square, Target)) : Prop :=
  ∃ (N : Set (StripW1p δ P.reference.planes 4 × Parameter))
    (O : Set (Parameter × C(Square, Target))),
    IsOpen N ∧ (0,p₀) ∈ N ∧
    N ⊆ P.reference.tube.region ×ˢ compactNeckNeighborhood p₀.1 ∧
    IsOpen O ∧ (p₀, centre) ∈ O ∧
    ∃ e : {x : StripW1p δ P.reference.planes 4 × Parameter //
        x ∈ N ∧ P.sectionMap x = 0} ≃ₜ
      {y : Parameter × C(Square, Target) //
        y ∈ O ∧ ∃ v : ContinuationStrip
          (selectedCompactRelativeData Qf Qr bf br y.1.1 y.1.2)
          (fun _ ↦ L₀) (fun _ ↦ L₁) input output, v.map = y.2},
      ∀ x, (e x).val = (x.val.2, P.reference.tube.map x.val.1)

/-- Works with any retained chart at this solution. All inverse estimates
and the recovered equation use this chart's own state derivative. -/
theorem compactJointZeroChart_of_retained
    (H : FixedSphereProductReadoutGeometry P.reference)
    (hFred : P.linearization.IsFredholm)
    (hj₀ : (hω).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : (hω).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hδ : 0 < δ)
    (hIn : ContMDiffOn 𝓘(ℝ) Model ∞ (input ∘ chordParameter) (Icc (0 : ℝ) 1))
    (hOut : ContMDiffOn 𝓘(ℝ) Model ∞ (output ∘ chordParameter) (Icc (0 : ℝ) 1))
    (hEnd : ∀ q : Parameter, ∀ v : ContinuationStrip
      (selectedCompactRelativeData Qf Qr bf br q.1 q.2)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output,
      ContinuationStripFullEndJets v δ) :
    CompactJointZeroChart P (range j₀) (range j₁) u.map := by
  have hCoverage := P.exists_joint_native_coverage H hIn hOut hEnd
  let : CompleteSpace (StripW1p δ P.reference.planes 4) :=
    Submodule.topologicalClosure.completeSpace _
  obtain ⟨Bop, Fop, hBop, hFop, hBL, hFactor⟩ :=
    P.reference.tube.exists_relativeSection_value_factorization
      P.reference.background P.reference.backgroundDomain P.reference.backgroundDomain_open
      p₀ P.principal P.zeroth P.principal_smooth P.zeroth_smooth
      P.reference.background_mem (|p₀.1| + 2)
  have hBL' : Bop (0, p₀) = P.linearization := by
    simpa only [RetainedCompactSectionConstruction.linearization] using hBL
  have hFactor' : ∀ x : StripW1p δ P.reference.planes 4 × (ℝ × HilbertParameters),
      P.sectionMap x =
        Bop (P.reference.tube.fullBoundedValue x.1, x.2) x.1 +
          Fop (P.reference.tube.fullBoundedValue x.1, x.2) := by
    intro x
    simpa only [RetainedCompactSectionConstruction.sectionMap] using hFactor x
  have hQOpen : IsOpen (compactNeckNeighborhood p₀.1) := by
    change IsOpen (Prod.fst ⁻¹' Ioo (p₀.1 - 1) (p₀.1 + 1))
    exact isOpen_Ioo.preimage continuous_fst
  have hQCenter : p₀ ∈ compactNeckNeighborhood p₀.1 :=
    mem_of_mem_nhds (compactNeckNeighborhood_mem_nhds p₀)
  let physicalMap (_ : ℝ × HilbertParameters) (x : StripW1p δ P.reference.planes 4) :
      C(ChordInterval × ChordInterval, Dart Edge → UnitSphere) :=
    P.reference.tube.map x
  have hMap0 : physicalMap p₀ 0 = u.map := P.reference.map_zero
  have hPhysical : ContinuousOn
      (fun x : StripW1p δ P.reference.planes 4 × (ℝ × HilbertParameters) ↦
        (x.2, physicalMap x.2 x.1))
      (P.reference.tube.region ×ˢ compactNeckNeighborhood p₀.1) :=
    continuous_snd.continuousOn.prodMk
      (P.reference.tube.continuousOn_map.comp continuous_fst.continuousOn
        (fun _ hx ↦ hx.1))
  let native (q : (ℝ × HilbertParameters) ×
      C(ChordInterval × ChordInterval, Dart Edge → UnitSphere)) : Prop :=
    ∃ v : ContinuationStrip
      (selectedCompactRelativeData Qf Qr bf br q.1.1 q.1.2)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output, v.map = q.2
  have hNative : ∀ x ∈ P.reference.tube.region,
      ∀ q ∈ compactNeckNeighborhood p₀.1,
        P.sectionMap (x, q) = 0 → native (q, physicalMap q x) := by
    intro x hx q hq hZero
    exact (P.native_of_completed_zero H hj₀ hj₁ hδ (hEnd p₀ u)
      hIn hOut hx q hq hZero).2
  have hJointCoverage : ∀ r > (0 : ℝ),
      ∃ O : Set ((ℝ × HilbertParameters) ×
          C(ChordInterval × ChordInterval, Dart Edge → UnitSphere)),
        IsOpen O ∧ (p₀, u.map) ∈ O ∧ ∀ y ∈ O, native y →
          ∃ x ∈ P.reference.tube.region, ‖P.reference.tube.fullBoundedValue x‖ < r ∧
            (y.1, physicalMap y.1 x) = y ∧ P.sectionMap (x, y.1) = 0 := by
    intro r hr
    obtain ⟨O, hO, hCenter, _, hCover⟩ := hCoverage r hr
    refine ⟨O, hO, hCenter, ?_⟩
    intro y hy hNativeY
    obtain ⟨v, hv⟩ := hNativeY
    have hvNear : (y.1, v.map) ∈ O := by
      simpa only [hv, Prod.mk.eta] using hy
    obtain ⟨x, hx, _, hValue, hMap, hZero⟩ := hCover y.1 v hvNear
    exact ⟨x, hx, hValue, Prod.ext rfl (hMap.trans hv), hZero⟩
  have hRead : ∃ (r : ℝ)
      (O : Set ((ℝ × HilbertParameters) ×
        C(ChordInterval × ChordInterval, Dart Edge → UnitSphere))),
      0 < r ∧ IsOpen O ∧ (p₀, u.map) ∈ O ∧
      ∃ read : O → ((ℝ × ℝ) →ᵇ (Dart Edge → EuclideanSpace ℝ (Fin 2))),
        Continuous read ∧
        ∀ q x, x ∈ P.reference.tube.region →
          ‖P.reference.tube.fullBoundedValue x‖ < r →
          ∀ hx : (q, physicalMap q x) ∈ O,
            read ⟨(q, physicalMap q x), hx⟩ = P.reference.tube.fullBoundedValue x := by
    obtain ⟨r, Omap, hr, hOmap, hCenter, readMap, hReadMap, hReadback⟩ :=
      H.physicalCompactTube.exists_continuation_continuous_valueReadout
        P.reference.tube H.tube_compact_eq
    let O : Set ((ℝ × HilbertParameters) ×
        C(ChordInterval × ChordInterval, Dart Edge → UnitSphere)) :=
      Prod.snd ⁻¹' Omap
    let toMaps (y : O) : Omap := ⟨y.val.2, y.property⟩
    have hToMaps : Continuous toMaps :=
      (continuous_snd.comp continuous_subtype_val).subtype_mk _
    have hCenter' : (p₀, u.map) ∈ O := by
      change u.map ∈ Omap
      exact hCenter
    refine ⟨r, O, hr, hOmap.preimage continuous_snd, hCenter',
      readMap ∘ toMaps, hReadMap.comp hToMaps, ?_⟩
    intro q x hx hrx hm
    exact hReadback x hx hrx hm
  exact exists_joint_nativeZero_homeomorph_of_value_factorization
    P.linearization P.reference.tube.fullBoundedValue hFred.isClosed_range hFred.finite_ker
    (P.reference.tube.fullBoundedValue_injective hδ.le).injOn
    P.sectionMap Bop Fop hFactor' p₀
    (ball (0 : (ℝ × ℝ) →ᵇ (Dart Edge → EuclideanSpace ℝ (Fin 2)))
      P.reference.tube.radius ×ˢ (univ : Set (ℝ × HilbertParameters)))
    (isOpen_ball.prod isOpen_univ)
    ⟨mem_ball_self P.reference.tube.radius_pos, mem_univ _⟩
    hBop hFop hBL' P.reference.tube.region P.reference.tube.region_isOpen
    P.reference.tube.zero_mem_region (compactNeckNeighborhood p₀.1)
    hQOpen hQCenter physicalMap u.map hMap0 hPhysical native hNative hJointCoverage hRead

open JainFirst.Unconditional.RelativeHomotopyChartCover in
omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- Put the very same joint chart into the original weighted interface.
This retains every solution over the supplied centre and the exact domain
on which the local section was constructed. -/
theorem CompactJointZeroChart.original {L₀ L₁ : Set Target} {centre : C(Square, Target)}
    (h : CompactJointZeroChart P L₀ L₁ centre) :
    let family := fun q : Parameter ↦ selectedCompactRelativeData Qf Qr bf br q.1 q.2
    let lo := fun (_ : Parameter) (_ : ChordInterval) ↦ L₀
    let hi := fun (_ : Parameter) (_ : ChordInterval) ↦ L₁
    ∃ (N : Set (StripW1p δ P.reference.planes 4 × Parameter)),
      (0,p₀) ∈ N ∧ N ⊆ P.reference.tube.region ×ˢ compactNeckNeighborhood p₀.1 ∧
      ∃ C : OriginalZeroChart (nativeTime family lo hi input output)
          (nativeParameter family lo hi input output) (nativeMap family lo hi input output)
          P.sectionMap (fun x ↦ P.reference.tube.map x.1) N,
        ∀ z, z.val = (p₀, centre) → z ∈ C.nativeDomain := by
  intro family lo hi
  obtain ⟨N,O,hN,h0,hSub,hO,hCentre,e,he⟩ := h
  obtain ⟨C,hC⟩ := exists_originalZeroChart_of_open_map_space
    (read := fun x ↦ P.reference.tube.map x.1) hN hO e he
  refine ⟨N,h0,hSub,C,fun z hz ↦ ?_⟩
  rw [hC]
  exact show z.val ∈ O from hz.symm ▸ hCentre

end Retained

/-- The selected embedded branes, state Fredholm operator, neck index
and physical zero chart are retained in a single choice of coordinates. -/
def OriginalCompactLocalZerosAt
    (low high : BraneData Model Target)
    {A B : StripData Form}
    (Qf : CompactContinuationFamily (E := Edge) A B)
    (Qr : CompactContinuationFamily (E := Edge) B A)
    (bf br : HilbertParameters) (p₀ : Parameter) (δ : ℝ)
    (L₀ L₁ : Set Target) (u : C(Square, Target)) (input output : C(ChordInterval, Target)) : Prop :=
  ∃ (j₀ : SmoothEmbedding low.model Model ∞ low.carrier Target)
    (j₁ : SmoothEmbedding high.model Model ∞ high.carrier Target)
    (u' : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output)
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u' δ),
    (j₀ : low.carrier → Target) = low.embedding ∧
    (j₁ : high.carrier → Target) = high.embedding ∧
    u'.map = u ∧
    Nonempty (FixedSphereProductReadoutGeometry P.reference) ∧
    P.linearization.IsFredholm ∧
    (fderiv ℝ (fun q : StripW1p δ P.reference.planes 4 × ℝ ↦
      P.sectionMap (q.1, (q.2, p₀.2))) (0, p₀.1)).IsFredholm ∧
    (fderiv ℝ (fun q : StripW1p δ P.reference.planes 4 × ℝ ↦
      P.sectionMap (q.1, (q.2, p₀.2))) (0, p₀.1)).index = P.linearization.index + 1 ∧
    CompactJointZeroChart P L₀ L₁ u

/-- Apply the local construction to the actual section witnessing the
Fredholm theorem. The endpoint supplier covers candidates at their own
necks, with no smallness requirement on their weighted norms. -/
theorem exists_originalCompactLocalZeros_of_endpointSupplier
    (low high : BraneData Model Target)
    [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hLow : (hω).isNondegenerate.IsLagrangianEmbedding low.model low.embedding)
    (hHigh : (hω).isNondegenerate.IsLagrangianEmbedding high.model high.embedding)
    {A B : StripData Form}
    (Qf : CompactContinuationFamily (E := Edge) A B)
    (Qr : CompactContinuationFamily (E := Edge) B A)
    (bf br : HilbertParameters) (p₀ : Parameter)
    {L₀ L₁ : Set Target} (hlow : low.support = L₀) (hhigh : high.support = L₁)
    {input output : HamiltonianChord A L₀ L₁}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
    {δ gapPlus gapMinus : ℝ}
    (hWeightPlus : AdmissibleWeight δ gapPlus)
    (hWeightMinus : AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization A low high (chordFlow A 0) input gapPlus)
    (hSpecMinus : EndSpectralRealization A low high (chordFlow A 0) output gapMinus)
    (hEndpoint : EndpointEndJets A L₀ L₁ δ) :
    OriginalCompactLocalZerosAt low high Qf Qr bf br p₀ δ
      L₀ L₁ u.map input.val output.val := by
  obtain ⟨j₀,j₁,u',P,hj₀,hj₁,hu,⟨H⟩,hState,hNeck,hIndex⟩ :=
    exists_originalCompactRelativeFredholm_of_endpointSupplier low high hLow hHigh
      Qf Qr bf br p₀ hlow hhigh u hWeightPlus hWeightMinus hSpecPlus hSpecMinus hEndpoint
  refine ⟨j₀,j₁,u',P,hj₀,hj₁,hu,⟨H⟩,hState,hNeck,hIndex,?_⟩
  have hL : range ⇑j₀ = L₀ := by
    rw [hj₀]
    exact hlow
  have hU : range ⇑j₁ = L₁ := by
    rw [hj₁]
    exact hhigh
  have hjLow : (hω).isNondegenerate.IsLagrangianEmbedding low.model
      (j₀ : low.carrier → Target) := by
    rw [hj₀]
    exact hLow
  have hjHigh : (hω).isNondegenerate.IsLagrangianEmbedding high.model
      (j₁ : high.carrier → Target) := by
    rw [hj₁]
    exact hHigh
  have hJets : EndpointEndJets A (range j₀) (range j₁) δ := by
    rw [hL,hU]
    exact hEndpoint
  let input' : HamiltonianChord A (range j₀) (range j₁) :=
    ⟨input.val, hL.symm ▸ input.property.1,
      hU.symm ▸ input.property.2.1, input.property.2.2⟩
  let output' : HamiltonianChord A (range j₀) (range j₁) :=
    ⟨output.val, hL.symm ▸ output.property.1,
      hU.symm ▸ output.property.2.1, output.property.2.2⟩
  have chart := compactJointZeroChart_of_retained P H hState hjLow hjHigh hWeightPlus.1
    input.property.2.2.1 output.property.2.2.1
    (fun q v ↦ compactRelative_fullEndJets_of_endpointSupplier Qf Qr bf br q hJets
      (input := input') (output := output') v)
  -- Keep the dependent chord types and the section packet fixed.
  have heq : (range ⇑j₀, range ⇑j₁, u'.map) = (L₀, L₁, u.map) :=
    Prod.ext hL (Prod.ext hU hu)
  exact (congrArg (fun z : Set Target × Set Target × C(Square, Target) ↦
    CompactJointZeroChart P z.1 z.2.1 z.2.2) heq).mp chart

end Compact

section Graph

open _root_.JainFirst.Pairwise Pairwise.GraphTrace Pairwise.CylindricalGraphBraneAttachment
  Pairwise.NativeCylindricalGraph Pairwise.NativeCylindricalOriginalEnds
  Pairwise.NativeCylindricalReindex Pairwise.NativeCylindricalMemberCapAssembly
  Unconditional.ContinuationWeight Unconditional.OrdinaryStage
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Vertex" => graphBranes G φ Floer.V2.Label.vertex
local notation "VertexModel" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

/-- The actual selected compact endpoint member supplies both spectra
and rates. The forward and reverse families may pass through any original
middle datum; both outer endpoints stay equal to this same `Q.data p i`.
There is no full-end-jet or Fredholm assumption. -/
theorem exists_selectedCompactRelative_localZeros
    (edge : E) {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
    {δ : ℝ}
    (hSpec : CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (hRate : CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (p : HilbertParameters) (i : Finset E × Bool)
    {B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) (Q.data p i) B)
    (Qr : CompactContinuationFamily (E := E) B (Q.data p i))
    (bf br : HilbertParameters) (p₀ : ℝ × HilbertParameters)
    {input output : nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge
      (Q.data p i) i}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support)
      input.val output.val) :
    OriginalCompactLocalZerosAt Vertex
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
      Qf Qr bf br p₀ δ G.vertexConstraint
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support
      u.map input.val output.val := by
  let _ : (Vertex).model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : IsManifold (Vertex).model ∞ (Vertex).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).model.Boundaryless :=
    inferInstanceAs (nativeStageModel i.1).Boundaryless
  let _ : IsManifold (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).model ∞
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).carrier :=
    (nativeTraceEndStageBrane_valid hR (Fact.out (p := R < 1 / 8)) edge i).1
  obtain ⟨gap, hGap⟩ := hSpec p
  exact exists_originalCompactLocalZeros_of_endpointSupplier
    Vertex (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
    (Floer.V4.graphBranes_valid G φ _).2.1
    (nativeTraceEndStageBrane_valid hR (Fact.out (p := R < 1 / 8)) edge i).2.1
    Qf Qr bf br p₀ (graphBranes_support G φ Floer.V2.Label.vertex) rfl u
    (hGap i input).1 (hGap i output).1 (hGap i input).2.1 (hGap i output).2.1
    (selectedCompactEndpointEndJets G φ edge hRate p i)

/-- Every ordinary original stage, including the protected empty stage,
uses the same retained common-weight packet. A full-stage chordless case
is discharged by the original chord-carrier theorem. -/
theorem exists_ordinaryRelative_localZeros
    {a : D → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {δ : ℝ}
    (P₀ : OrdinaryStageFamily G φ a F aL)
    (hWeight : OrdinaryStageAllStagesAdmissible G φ P₀ δ) (s : Finset E)
    {B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) (P₀.data s) B)
    (Qr : CompactContinuationFamily (E := E) B (P₀.data s))
    (bf br : HilbertParameters) (p₀ : ℝ × HilbertParameters)
    {input output : mixedStageChord G (P₀.data s) s}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ edgeStage s) input.val output.val) :
    OriginalCompactLocalZerosAt Vertex (nativeStageBrane s)
      Qf Qr bf br p₀ δ G.vertexConstraint (edgeStage s) u.map input.val output.val := by
  let _ : (Vertex).model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : IsManifold (Vertex).model ∞ (Vertex).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : (nativeStageBrane s).model.Boundaryless := inferInstanceAs (nativeStageModel s).Boundaryless
  let _ : IsManifold (nativeStageBrane s).model ∞ (nativeStageBrane s).carrier :=
    (nativeStageBrane_valid s).1
  obtain ⟨gPlus, hWeightPlus, hSPlus⟩ :=
    ordinaryCompactSpectra_at_retainedWeight G φ P₀ hWeight s
      (ordinaryStage_is_base_or_height_of_chord G φ P₀ s input) input
  obtain ⟨gMinus, hWeightMinus, hSMinus⟩ :=
    ordinaryCompactSpectra_at_retainedWeight G φ P₀ hWeight s
      (ordinaryStage_is_base_or_height_of_chord G φ P₀ s output) output
  exact exists_originalCompactLocalZeros_of_endpointSupplier
    Vertex (nativeStageBrane s) (Floer.V4.graphBranes_valid G φ _).2.1
    (nativeStageBrane_valid s).2.1 Qf Qr bf br p₀
    (graphBranes_support G φ Floer.V2.Label.vertex) (nativeStageBrane_support s) u
    hWeightPlus hWeightMinus hSPlus hSMinus (ordinaryEndpointEndJets G φ P₀ s hWeight)

end Graph

end JainFirst.Unconditional.RelativeContinuationFredholm
