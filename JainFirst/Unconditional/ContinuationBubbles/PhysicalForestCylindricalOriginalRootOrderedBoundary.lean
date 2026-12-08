module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedDiscChain
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedRays
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedSignedTests





/-! The exact signed first-root telescope follows the actual moving gauge and
selected boundary label. Middle lenses and vacant rings are separate
native compact tests, not a global residual-mass assumption. -/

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



theorem OriginalMovingRootOrderedTelescope.boundary_marks_of_clean_tests
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    {u : ℕ → ContinuationStrip D lo hi i o} {η : ℝ} {nCharts : ℕ}
    {P : PhysicalAffinePacking u η nCharts} {inner : Fin nCharts} {shift : ℕ → ℝ}
    (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0)
    {K : Set Target} {x y : Target} {f : ℝ → Target}
    (C : OriginalMovingRootOrderedTelescope P inner shift (boundarySourceAffine top q)
      (fun n ↦ compactSignedNeckCenter top q (P.center inner n-(shift n:ℂ))) K x y f)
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
    (hxTr : (g.symm (q,x)).2 ∈ range j)
    (hc : Tendsto ((fun n ↦ compactSignedNeckCenter top q (P.center inner n-(shift n:ℂ))) ∘
      C.preselect ∘ C.bands.select) atTop (𝓝 0))
    (hcR : ∀ n, (compactSignedNeckCenter top q
      (P.center inner (C.preselect (C.bands.select n))-(shift (C.preselect (C.bands.select n)):ℂ))).im = 0) :
    let sel := C.preselect ∘ C.bands.select
    let B := C.bands
    let s := shift ∘ sel
    let c n := compactSignedNeckCenter top q (P.center inner (sel n)-(s n:ℂ))
    let σ := P.subsequence ∘ sel
    let A := boundarySourceAffine top q
    (∀ n, MapsTo (selectedBubbleWindowMap u σ s n) Floer.closedStrip K) →
    SelectedBubbleGraphInput hω D' g u σ s (closedBall q 1) K →
    (∀ᶠ n in atTop, ∀ z ∈ closedBall q 1, z.2 = q.2 →
      (g.symm (z,selectedBubbleWindowMap u σ s n z)).2 ∈ range j) →
    (∀ i T, IsCompact T → T ⊆ HP \ (↑(B.signed_exception top i) : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in originalNeckProbeFootprint A (s n)
        (planeRescale (c n) (B.width i.1 n) '' T),
          continuationDensity D (u (σ n)).map z) atTop (𝓝 0)) →
    (∀ (i : Fin B.m) (ψ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono ψ → (∀ n,0 < d n) →
      Tendsto d atTop (𝓝 0) → RadialBelow (B.width i.castSucc ∘ ψ) d → RadialBelow d (B.width i.succ ∘ ψ) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        let W n := originalNeckProbeFootprint A (s (ψ (κ n)))
          (planeRescale (c (ψ (κ n))) (d (κ n)) '' nativeBoundaryProbeRing)
        (∀ᶠ n in atTop,W n ⊆ Floer.closedStrip) ∧ Tendsto (fun n ↦
          ∫ z in W n,continuationDensity D (u (σ (ψ (κ n)))).map z) atTop (𝓝 0)) →
    ∃ (τ : ℕ → ℕ), StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      Nonempty (NativeSignedBoundaryOrderedMarkReadout A (selectedBubbleWindowMap u σ s ∘ τ) (c ∘ τ)
        (fun i ↦ B.width i ∘ τ) K {v | (g.symm (q,v)).2 ∈ range j} x y (B.signed_exception top)) ∧ y = x := by
  dsimp only
  intro hConf hData hTrace hMass hGap
  let sel := C.preselect ∘ C.bands.select
  let B := C.bands
  let s := shift ∘ sel
  let σ := P.subsequence ∘ sel
  have hσ : StrictMono σ := P.strict.comp (C.prestrict.comp B.strict)
  obtain ⟨b,hb⟩ := C.rays.inner
  obtain ⟨τ,hτ,hOrigin,hRead,hEq⟩ := cylindrical_selected_boundary_radial_mark_chain_of_zero_clean_mass
    u σ hσ s D' g hFirst hHoriz hVert hLag hClosed top hq hK hConf hData hTrace
    C.rays.outer_mem C.rays.mark_mem hxTr hc hcR B.positive B.width B.width_pos B.width_zero
      B.separated (B.signed_exception top) hMass hGap
      (parent := fun _ ↦ x) (child := f) (fun _ _ ↦ C.rays.outer_mem) C.rays.inner_mem
      tendsto_const_nhds C.rays.mark_limit (rParent := 1) (rChild := b) one_pos
      (fun t ht ↦ C.rays.outer t ⟨ht.1,ht.2.le⟩) hb
  exact ⟨τ,hτ,hOrigin,hRead,hEq.symm⟩

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedTelescope.boundary_marks_of_clean_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedTelescope.boundary_marks_of_clean_tests
