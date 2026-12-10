module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedBoundary
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingDiscReadoutMarks
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedDiscChainPaper

/-! Keep the same original boundary-root readout and every one of its
marks. Original occupied tests and refinable clean rings remain the
unchanged analytic inputs, later supplied by actual maximality. -/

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

/-- No replacement readout is selected when every original root-band
mark is identified with the same filled outer endpoint. -/
theorem OriginalMovingRootOrderedTelescope.boundary_readout_of_clean_tests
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
      ∃ (Rmark : NativeSignedBoundaryOrderedMarkReadout A
        (selectedBubbleWindowMap u (σ ∘ τ) (s ∘ τ)) (c ∘ τ)
        (fun i ↦ B.width i ∘ τ) K {v | (g.symm (q,v)).2 ∈ range j}
        x y (B.signed_exception top)),
        ∀ i, Rmark.mark i = x := by
  dsimp only
  intro hConf hData hTrace hMass hGap
  let sel := C.preselect ∘ C.bands.select
  let B := C.bands
  let s := shift ∘ sel
  let σ := P.subsequence ∘ sel
  obtain ⟨τ,hτ,hOrigin,⟨Rmark⟩,_hEq⟩ :=
    C.boundary_marks_of_clean_tests top hq D' g hFirst hHoriz hVert hLag hClosed hK hxTr
      hc hcR hConf hData hTrace hMass hGap
  refine ⟨τ,hτ,hOrigin,Rmark,?_⟩
  apply cylindrical_selected_boundary_readout_all_marks_of_zero_clean_rings
    u (σ ∘ τ) (s ∘ τ) D' g hFirst hHoriz hVert hLag hClosed top hq hK
    (fun n ↦ hConf (τ n)) (hData.refineOriginalForPackedPlane hτ)
    (hτ.tendsto_atTop.eventually hTrace) (hc.comp hτ.tendsto_atTop)
    (fun n ↦ hcR (τ n)) (fun i ↦ B.width i ∘ τ)
    (fun i n ↦ B.width_pos i (τ n)) (fun i ↦ (B.width_zero i).comp hτ.tendsto_atTop)
    (fun i j hij ↦ (B.separated i j hij).comp hτ.tendsto_atTop)
    (B.signed_exception top) Rmark
  intro k ψ d hψ hd hd₀ hLo hHi
  obtain ⟨κ,hκ,hStrip,hZero⟩ := hGap k (τ ∘ ψ) d (hτ.comp hψ) hd hd₀ hLo hHi
  exact ⟨κ,hκ,hStrip,hZero⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedTelescope.boundary_readout_of_clean_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedTelescope.boundary_readout_of_clean_tests
