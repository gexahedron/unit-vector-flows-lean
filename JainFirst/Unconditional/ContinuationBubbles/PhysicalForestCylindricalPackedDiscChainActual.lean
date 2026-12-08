module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedDiscChain
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedDiscChainMassInput
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedDiscRays
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedDiscConfinement

/-! Actual packed cylindrical disc to nearest disc: all rays and
radial bands come from the same original selection. The analytic
input is original clean fixed-test mass on that physical packing. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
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

local notation "Gauge" => ((R2 × Target) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × Target))

open StableExtraction

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane
local notation "aff" => StableExtraction.planeRescale



theorem native_cylindrical_packed_disc_attachment_of_clean_mass
    {D : ContinuationData Ω} {lower upper : ChordInterval → Set Target}
    {i o : C(ChordInterval,Target)}
    {u : ℕ → ContinuationStrip D lower upper i o} {δ : ℝ} {N : ℕ}
    (P : PhysicalAffinePacking u δ N) (shift : ℕ → ℝ) (inner outer : Fin N)
    (hNear : immediateNativeAncestor P inner outer)
    (shape : ∀ i, NativePhysicalChartShape (P.center i) (P.scale i) (P.domain i))
    (top : Bool) (hEdgeIn : (shape inner).edge = some top) (hEdgeOut : (shape outer).edge = some top)
    {q : R2} (hAnchorIn : NativeAffineRootAnchor shift (P.center inner) (P.scale inner) q)
    (hAnchorOut : NativeAffineRootAnchor shift (P.center outer) (P.scale outer) q)
    {z : ℂ} (hz : z.im = 0)
    (hRel : Tendsto (fun n ↦ (P.center inner n-P.center outer n)/(P.scale outer n:ℂ)) atTop (𝓝 z))
    (D' : ContinuationData Ω) (g : Gauge)
    (hFirst : ∀ p : R2 × Target, (g p).1 = p.1)
    (hHoriz : ∀ p (v : TangentSpace Ig p),
      (SmoothAlmostComplexStructure.pullback g (continuationPhysicalGraphACS hω D') p v).1 =
        (-v.1.2,v.1.1))
    (hVert : ∀ (p : R2 × Target) (v : TangentSpace Iret p.2), v ≠ 0 →
      0 < (Ω).eval₂ p.2 v
        (SmoothAlmostComplexStructure.pullback g (continuationPhysicalGraphACS hω D') p (0,v)).2)
    {F H N' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {I' : ModelWithCorners ℝ F H} [I'.Boundaryless]
    [TopologicalSpace N'] [ChartedSpace H N'] [IsManifold I' ∞ N']
    {j : N' → Target} (hLag : (hω).IsLagrangianEmbedding I' j) (hClosed : IsClosed (range j))
    {K lo hi : Set Target} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence shift n) Floer.closedStrip K)
    (hData : SelectedBubbleGraphInput hω D' g u P.subsequence shift (closedBall q 1) K)
    (hTrace : ∀ᶠ n in atTop, ∀ p ∈ closedBall q 1, p.2 = q.2 →
      (g.symm (p,selectedBubbleWindowMap u P.subsequence shift n p)).2 ∈ range j)
    (hLabel : ∀ v ∈ (if top then hi else lo), (g.symm (q,v)).2 ∈ range j)
    (Tin : FrozenPayloadOnChart D' q lo hi K (P.map inner) (P.domain inner))
    (Tout : FrozenPayloadOnChart D' q lo hi K (P.map outer) (P.domain outer))
    (hInMap : NativePhysicalAffineMapReadback u P.subsequence (P.center inner) (P.scale inner)
      (P.map inner) (P.domain inner) (P.attachment inner))
    (hOutMap : NativePhysicalAffineMapReadback u P.subsequence (P.center outer) (P.scale outer)
      (P.map outer) (P.domain outer) (P.attachment outer))
    (hMass : NativePackedDiscFixedCleanMass P shift inner top q) :
    P.map outer z = Tin.payload.attachmentValue := by
  classical
  have hSIn : P.domain inner = HP := (shape inner).domain_eq.trans (congrArg compactRootDomain hEdgeIn)
  have hSOut : P.domain outer = HP := (shape outer).domain_eq.trans (congrArg compactRootDomain hEdgeOut)
  have hq := (shape inner).literal_edge_root_coordinate hAnchorIn hEdgeIn
  obtain ⟨C⟩ := P.exists_cylindrical_packed_disc_ordered_native_fences inner outer hNear shape
    top hEdgeIn hEdgeOut q shift hAnchorIn hAnchorOut
  let T (k : ℕ) := C.select k
  let c (n : ℕ) := compactSignedNeckCenter top q (P.center inner n-(shift n:ℂ))
  let pRay (t : ℝ) := P.map outer (z+(t:ℂ))
  let cRay (t : ℝ) := P.map inner (t:ℂ)
  let Tin' : FrozenPayloadOnChart D' q lo hi K (P.map inner) HP :=
    ⟨Tin.payload,Tin.confined,hSIn.symm.trans Tin.domain,hSIn ▸ Tin.readback,
      hSIn ▸ Tin.area,Tin.mark⟩
  let Tout' : FrozenPayloadOnChart D' q lo hi K (P.map outer) HP :=
    ⟨Tout.payload,Tout.confined,hSOut.symm.trans Tout.domain,hSOut ▸ Tout.readback,
      hSOut ▸ Tout.area,Tout.mark⟩
  let SIn : NativePhysicalChartShape (P.center inner) (P.scale inner) HP :=
    ⟨(shape inner).edge,hSIn.symm.trans (shape inner).domain_eq,(shape inner).planeClearance,
      (shape inner).literalEdge,(shape inner).signedEdge⟩
  let SOut : NativePhysicalChartShape (P.center outer) (P.scale outer) HP :=
    ⟨(shape outer).edge,hSOut.symm.trans (shape outer).domain_eq,(shape outer).planeClearance,
      (shape outer).literalEdge,(shape outer).signedEdge⟩
  obtain ⟨hc,hcR,hxLabel,hParent,hChild,rParent,hrParent,rChild,hOut,hIn⟩ :=
    native_cylindrical_packed_disc_same_edge_actual_rays shift top Tin' Tout'
      (hSIn ▸ hInMap) (hSOut ▸ hOutMap)
      SIn SOut hEdgeIn hEdgeOut hAnchorIn hz hRel
  obtain ⟨hPK,hCK,hx,hy⟩ := native_cylindrical_packed_disc_real_rays_confined Tin' Tout' hz
  have hT := C.strict.tendsto_atTop
  obtain ⟨hVoid,hGap⟩ := C.clean_tests_and_rings hMass
  have hOut' (t : ℝ) (ht : t ∈ Ioo 0 rParent) :
      Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ T) (shift ∘ T) n
        (boundarySourceAffine top q (c (T n)+(C.width (Fin.last C.m) n*t:ℝ)))) atTop (𝓝 (pRay t)) := by
    refine ((hOut t ht).comp hT).congr' ?_
    filter_upwards [C.last_abs] with n hn
    simp only [selectedBubbleWindowMap_eq,Function.comp_def,T,c,hn]
  have hIn' (t : ℝ) (ht : rChild ≤ t) :
      Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ T) (shift ∘ T) n
        (boundarySourceAffine top q (c (T n)+(C.width 0 n*t:ℝ)))) atTop (𝓝 (cRay t)) := by
    refine ((hIn t ht).comp hT).congr' ?_
    filter_upwards [C.first_abs] with n hn
    simp only [selectedBubbleWindowMap_eq,Function.comp_def,T,c,hn]
  obtain ⟨_,_,_,_,hEq⟩ := cylindrical_selected_boundary_radial_mark_chain_of_zero_clean_mass
    u (P.subsequence ∘ T) C.original_strict (shift ∘ T) D' g hFirst hHoriz hVert hLag hClosed
    top hq hK (fun n ↦ hConf (T n)) (hData.refineOriginalForPackedPlane C.strict) (hT.eventually hTrace)
    hx hy (hLabel _ hxLabel) (hc.comp hT) (fun n ↦ hcR (T n)) C.positive C.width C.width_pos
    C.width_zero C.ordered C.F hVoid hGap hPK hCK hParent hChild hrParent hOut' hIn'
  exact hEq

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_cylindrical_packed_disc_attachment_of_clean_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_cylindrical_packed_disc_attachment_of_clean_mass
