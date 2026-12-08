module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedBoundaryFinish













/-! Assembled signed original first-root match on the selected filled level
and actual old disc, with its own moving gauge and original brane label. -/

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



theorem NativeSelectedBubbleWindows.original_cylindrical_disc_root_mark_match
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    {u : ℕ → ContinuationStrip D lo hi i o} {η : ℝ} {nCharts : ℕ}
    {P : PhysicalAffinePacking u η nCharts} {inner : Fin nCharts} {shift : ℕ → ℝ}
    (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0)
    {K : Set Target}
    (D' : ContinuationData Ω) (g : Gauge)
    (hFirst : ∀ x : R2 × Target, (g x).1 = x.1)
    (hHoriz : ∀ q (v : TangentSpace Ig q),
      (SmoothAlmostComplexStructure.pullback g (continuationPhysicalGraphACS hω D') q v).1 =
        (-v.1.2,v.1.1))
    (hVert : ∀ (q : R2 × Target) (v : TangentSpace Iret q.2), v ≠ 0 →
      0 < (Ω).eval₂ q.2 v
        (SmoothAlmostComplexStructure.pullback g (continuationPhysicalGraphACS hω D') q (0,v)).2)
    {F H N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {I' : ModelWithCorners ℝ F H} [I'.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I' ∞ N]
    {j : N → Target} (hLag : (hω).IsLagrangianEmbedding I' j) (hClosed : IsClosed (range j))
    (hK : IsCompact K)
    (hRoot : ¬∃ j,NativeAffineParent P.center P.scale P.attachment inner j)
    (hShape : NativePhysicalChartShape (P.center inner) (P.scale inner) (P.domain inner))
    (hEdge : hShape.edge = some top)
    (hAnchor : NativeAffineRootAnchor shift (P.center inner) (P.scale inner) q)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence shift n) Floer.closedStrip K)
    (hData : SelectedBubbleGraphInput hω D' g u P.subsequence shift (closedBall q 1) K)
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ closedBall q 1, z.2 = q.2 →
      (g.symm (z,selectedBubbleWindowMap u P.subsequence shift n z)).2 ∈ range j)
    (hMass : OriginalMovingRootBoundaryCompactMassExclusion P inner shift top q)
    {δ : ℝ} {Z : Finset R2} {v₀ w : R2 → Target}
    (hW : NativeSelectedBubbleWindows u P.subsequence shift δ K Z v₀)
    {lo₀ hi₀ : ℝ → Set Target}
    (fill : NativePunctureRemovalOutcome D' lo₀ hi₀ K Z v₀ w)
    (hqZ : q ∈ Z) (hxTr : (g.symm (q,w q)).2 ∈ range j)
    {l h : Set Target} {v : ℂ → Target} {F' : Finset ℂ}
    (T : FrozenPayloadOnChart D' q l h K v HP)
    (hMap : NativePhysicalAffineMapReadback u P.subsequence (P.center inner) (P.scale inner) v HP F') :
    T.payload.attachmentValue = w q := by
  have hDom : P.domain inner = HP := by
    simpa only [hEdge,compactRootDomain] using hShape.domain_eq
  let hShape' : NativePhysicalChartShape (P.center inner) (P.scale inner) HP :=
    ⟨hShape.edge,hDom.symm.trans hShape.domain_eq,hShape.planeClearance,hShape.literalEdge,hShape.signedEdge⟩
  obtain ⟨C,_,_⟩ := hW.exists_original_cylindrical_disc_root_ordered_telescope
    fill hqZ top hRoot hAnchor hShape' hEdge T hMap
  obtain ⟨_,_,_,_,hMark⟩ := C.boundary_marks_of_native_maximal_tests top hq D' g hFirst hHoriz hVert
    hLag hClosed hK hxTr hRoot hShape hEdge hAnchor hConf hData hTrace hMass
  exact hMark

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.original_cylindrical_disc_root_mark_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.original_cylindrical_disc_root_mark_match
