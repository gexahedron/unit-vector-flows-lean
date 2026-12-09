module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualSigned
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalSelected
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalFilled
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadChartShapes
import all JainFirst.Unconditional.ContinuationBubbles.CylindricalMixedIntermediaryFootprint

/-! True comparable discs carry native closed jets of the same original
prelimit physical maps, not just trimmed area convergence. -/

@[expose] public noncomputable section

open Complex ENNReal Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "SO" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

section RetainedCylinder

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward


local notation "IR" => 𝓘(ℝ,R2)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Ig" => ModelWithCorners.prod IR Iret
local notation "Gmove" => (physicalGraphGauge (F := RD) WB forward)
local notation "Gfixed" => (Diffeomorph.refl Ig (R2 × Target) ∞)
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "hΩ" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))
local notation "hω" => (hΩ).isNondegenerate
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "embedNative" => (cobordismFixedBoundary_fullAmbientInclusion RD)
local notation "eG" => (Prod.map (id : R2 → R2) (embedNative : Target → Y))
local notation "Lout" =>
  (cobordismFixedBoundaryLower (WB).outgoingProfile
    (compactSupport edge (originalMovedLower G hRef upper hUpper a)))

local notation "en" => (cylindricalNeckEuclideanReadback (edge := edge))
local notation "Gauge" => ((R2 × Target) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × Target))

open StableExtraction

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane
local notation "aff" => StableExtraction.planeRescale

/-- For either genuine signed boundary and every finite trimming set,
the actual raw comparable graph gives all canonical physical jets of
the existing filled terminal. The fill is used through agreement off
its actual exceptional set, not through equality of area alone. -/
theorem CylindricalComparableDiscCandidate.native_shape_and_actual_map
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    {u : ℕ → ContinuationStrip D lo hi i o} {σ : ℕ → ℕ} {s : ℕ → ℝ}
    {D' : ContinuationData Ω} {g : Gauge} {top : Bool} {q : R2}
    {lo' hi' K' : Set Target} {c : ℕ → ℂ} {d : ℕ → ℝ} {Z : Finset ℂ}
    {Γ : ℂ → R2 × Target} {B : ℝ} (hd : ∀ n, 0 < d n)
    (hGraph : CylindricalComparableGraph u σ s D' g top c d Z Γ)
    (C : CylindricalComparableDiscCandidate u σ s D' top q lo' hi' K' c d Z
      (fun z ↦ (g (Γ z)).2) B) :
    Nonempty (NativePhysicalChartShape C.chart.center C.chart.scale C.chart.domain) ∧
      NativePhysicalAffineMapReadback u σ C.chart.center C.chart.scale C.chart.map
        C.chart.domain C.chart.exceptional := by
  let cp := fun n ↦ compactRootPhysicalCenter (some top) (s n) (c n)
  let rp := fun n ↦ compactRootSignedScale (some top) (d n)
  have hcEq : C.chart.center = cp := by
    rw [C.physical_centre]
    funext n
    cases top <;> simp [cp,cylindricalComparableCentre,compactRootPhysicalCenter,
      compactRootLocalAnchor,descendantBoundaryAnchor]
  have hrEq : C.chart.scale = rp := by
    rw [C.physical_scale]
    funext n
    cases top <;> simp [rp,cylindricalComparableScale,compactRootSignedScale]
  have hAff (n : ℕ) : boundaryAffine top (c n).re (d n) =
      aff (compactRootLocalAnchor (some top) (c n)) (compactRootSignedScale (some top) (d n)) := by
    cases top <;> simp [boundaryAffine_eq_signed_planeRescale,compactRootLocalAnchor,
      descendantBoundaryAnchor,compactRootSignedScale]
  have hTest := C.chart.tests
  rw [hcEq,hrEq,C.domain,C.exceptional] at hTest
  have hRawTest := cylindrical_comparable_filled_trimmed_tests C.agrees_off.symm hTest
  have he : IsEmbedding eG := (retained_cylindrical_bubble_graph_embedding (edge := edge)).isEmbedding
  have hMap : NativePhysicalAffineMapReadback u σ cp rp (fun z ↦ (g (Γ z)).2) HP Z := by
    apply native_selected_chart_actual_map_readback g he u σ s c d (some top) Z (Γ := Γ) hRawTest
    · exact hGraph.smooth
    · simpa only [compactRootDomain,hAff] using hGraph.values
    · intro p k
      simpa only [compactRootDomain,hAff] using hGraph.jets p k
  rw [hcEq,hrEq,C.domain,C.exceptional]
  exact ⟨⟨native_fixed_signed_edge_shape top (a := s) (c := c) hd⟩,
    hMap.congr_limit C.agrees_off.symm⟩

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalComparableDiscCandidate.native_shape_and_actual_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalComparableDiscCandidate.native_shape_and_actual_map
