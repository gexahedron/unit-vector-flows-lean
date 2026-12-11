module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootInteriorReadout
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootBoundaryReadout
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedInteriorFinish
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedBoundaryFinish

/-! The single original native maximality test supplies every occupied
and vacant input of the retained root readouts. No separate mass or
target-image assertion is added to either original native interface. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy ContinuationRemovable StableExtraction
  Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000


section Interior

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "IR" => 𝓘(ℝ,R2)
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0:ℝ) 1)

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {η : ℝ} {N : ℕ}
  {P : PhysicalAffinePacking u η N} {inner : Fin N}
  {a : ℕ → ℝ} {q : R2} {K : Set M} {x y : M} {f : ℝ → M}

local notation "IG" => ModelWithCorners.prod IR I
local notation "Gauge" => ((R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))


/-- Retain the actual plane readout and all its equal marks from the
single original native fixed-test contract. -/
theorem OriginalMovingRootOrderedTelescope.interior_readout_of_native_maximal_tests
    (C : OriginalMovingRootOrderedTelescope P inner a L (fun n ↦ P.center inner n-(a n:ℂ)) K x y f)
    (hRoot : ¬∃ j,NativeAffineParent P.center P.scale P.attachment inner j)
    (hq : q ∈ openStrip)
    (hAnchor : NativeAffineRootAnchor a (P.center inner) (P.scale inner) q)
    (hω : form.IsSymplectic) (D' : ContinuationData form) {G : Gauge}
    (hK : IsCompact K)
    (hData : SelectedBubbleGraphInput hω.isNondegenerate D' G u P.subsequence a (closedBall q 1) K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence a n) Floer.closedStrip K)
    {e : R2 × M → W} (he : IsSmoothEmbedding IG 𝓘(ℝ,W) ∞ e)
    (hMass : NativePackedPlaneFixedCleanMass P a inner) :
    let sel := C.preselect ∘ C.bands.select
    let B := C.bands
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (P.subsequence ∘ sel ∘ τ) ∧
      (∀ i, ∀ᶠ n in atTop, MapsTo L
        (ball (P.center inner (sel (τ n))-(a (sel (τ n)):ℂ)) (B.width i (τ n)))
        (openStrip ∩ ball q 1)) ∧
      (∀ i T, IsCompact T → T ⊆ (↑(B.F i) : Set ℂ)ᶜ →
        Tendsto (fun n ↦ ∫ z in T,(B.width i.1 (τ n))^2*
          selectedShiftedBubbleDensity u (P.subsequence ∘ sel ∘ τ) (a ∘ sel ∘ τ) n
            (planeRescale (P.center inner (sel (τ n))-(a (sel (τ n)):ℂ))
              (B.width i.1 (τ n)) z)) atTop (𝓝 0)) ∧
      ∃ (R : NativeInteriorOrderedMarkReadout
        (selectedBubbleWindowMap u (P.subsequence ∘ sel ∘ τ) (a ∘ sel ∘ τ))
        (fun n ↦ P.center inner (sel (τ n))-(a (sel (τ n)):ℂ))
        (fun i ↦ B.width i ∘ τ) K x y B.F),
        ∀ i, R.mark i = x := by
  dsimp only
  let P' := P.refineOriginal C.preselect C.prestrict
  let sel := C.preselect ∘ C.bands.select
  have hSel : StrictMono sel := C.prestrict.comp C.bands.strict
  have hRoot' : ¬∃ j,NativeAffineParent P'.center P'.scale P'.attachment inner j := by
    rintro ⟨j,hj⟩
    exact hRoot ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) C.prestrict hj⟩
  have hAnchor' : NativeAffineRootAnchor (a ∘ C.preselect) (P'.center inner) (P'.scale inner) q :=
    ⟨hAnchor.1.comp C.prestrict.tendsto_atTop,hAnchor.2.comp C.prestrict.tendsto_atTop⟩
  obtain ⟨hOcc,hGap⟩ := C.bands.interior_compact_tests_of_mass_exclusion hRoot'
    (Eventually.of_forall fun _ ↦ rfl) hq hAnchor'
    (hMass.refine C.prestrict).original_root_physical_tests
  have hc := hAnchor.1.comp hSel.tendsto_atTop
  have hClear := compact_original_shrinking_interior_ball_eventually_clear hq hc
    (C.bands.width_zero (Fin.last C.bands.m))
  exact C.interior_readout_of_clean_tests hω D' hK (hData.refineOriginalForPackedPlane hSel)
    (fun n ↦ hConf (sel n)) he hc hClear hOcc hGap

end Interior

section Boundary

variable {E : Type} [Fintype E] [DecidableEq E] {edge : E}

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "SO" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "IR" => 𝓘(ℝ,R2)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Ig" => ModelWithCorners.prod IR Iret
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "hΩ" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))
local notation "hω" => (hΩ).isNondegenerate
local notation "Gauge" => ((R2 × Target) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × Target))
local notation "HP" => boundaryHalfPlane


/-- Retain the same signed readout and all its equal marks from the
original native boundary compact-test exclusion. -/
theorem OriginalMovingRootOrderedTelescope.boundary_readout_of_native_maximal_tests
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
    (hRoot : ¬∃ j,NativeAffineParent P.center P.scale P.attachment inner j)
    (hShape : NativePhysicalChartShape (P.center inner) (P.scale inner) (P.domain inner))
    (hEdge : hShape.edge = some top)
    (hAnchor : NativeAffineRootAnchor shift (P.center inner) (P.scale inner) q)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence shift n) Floer.closedStrip K)
    (hData : SelectedBubbleGraphInput hω D' g u P.subsequence shift (closedBall q 1) K)
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ closedBall q 1, z.2 = q.2 →
      (g.symm (z,selectedBubbleWindowMap u P.subsequence shift n z)).2 ∈ range j)
    (hMass : OriginalMovingRootBoundaryCompactMassExclusion P inner shift top q) :
    let sel := C.preselect ∘ C.bands.select
    let B := C.bands
    let s := shift ∘ sel
    let c n := compactSignedNeckCenter top q (P.center inner (sel n)-(s n:ℂ))
    let σ := P.subsequence ∘ sel
    let A := boundarySourceAffine top q
    ∃ (τ : ℕ → ℕ), StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      ∃ (Rmark : NativeSignedBoundaryOrderedMarkReadout A
        (selectedBubbleWindowMap u (σ ∘ τ) (s ∘ τ)) (c ∘ τ)
        (fun i ↦ B.width i ∘ τ) K {v | (g.symm (q,v)).2 ∈ range j}
        x y (B.signed_exception top)),
        ∀ i, Rmark.mark i = x := by
  dsimp only
  let P' := P.refineOriginal C.preselect C.prestrict
  let sel := C.preselect ∘ C.bands.select
  let B := C.bands
  have hSel : StrictMono sel := C.prestrict.comp B.strict
  have hRoot' : ¬∃ j,NativeAffineParent P'.center P'.scale P'.attachment inner j := by
    rintro ⟨j,hj⟩
    exact hRoot ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) C.prestrict hj⟩
  have hMass' : OriginalMovingRootBoundaryCompactMassExclusion P' inner (shift ∘ C.preselect) top q := by
    intro ν hν d hd hd₀ hInner hAd hDrift F₀ F hF hSign hLens T hT hTF
    exact hMass (C.preselect ∘ ν) (C.prestrict.comp hν) d hd hd₀ hInner hAd hDrift F₀ F hF hSign hLens T hT hTF
  obtain ⟨hOcc,hGap⟩ := B.boundary_compact_tests_of_mass_exclusion hRoot'
    (Eventually.of_forall fun _ ↦ rfl) (hShape.refine C.prestrict) top hEdge q hq (shift ∘ C.preselect) hMass'
  obtain ⟨_,hc,hReal,_,_,_,_⟩ := hShape.signed_neck_anchor hEdge hAnchor
  exact C.boundary_readout_of_clean_tests top hq D' g hFirst hHoriz hVert hLag hClosed hK hxTr
    (hc.comp hSel.tendsto_atTop) (fun n ↦ hReal (sel n))
    (fun n ↦ hConf (sel n)) (hData.refineOriginalForPackedPlane hSel) (hSel.tendsto_atTop.eventually hTrace)
    hOcc hGap

end Boundary

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedTelescope.interior_readout_of_native_maximal_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedTelescope.interior_readout_of_native_maximal_tests

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedTelescope.boundary_readout_of_native_maximal_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedTelescope.boundary_readout_of_native_maximal_tests
