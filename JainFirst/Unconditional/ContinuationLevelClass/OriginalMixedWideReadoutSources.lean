module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideBandSources
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingDiscReadoutMarks
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedMixedZeroBands
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedDiscOrderedZero
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootMixedWideGeometry
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered

/-! The retained mixed wide readout and every actual original mark.

The original band constructor keeps its exact physical sources. The
readout is selected once, and its own clean rings identify every mark
with the supplied outer endpoint. This records the signed wide packet; the separate comparable-clearance
probe theorem handles that scale. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction ContinuationCentralEquationPassage
  ContinuationEndWindowPassage ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

local notation "R2" => (ℝ × ℝ)
local notation "HP" => boundaryHalfPlane
local notation "LInv" => Complex.equivRealProdCLM.symm

section RetainedCylinder

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {E : Type} [Fintype E] [DecidableEq E] {edge : E}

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

/-- The selected wide mixed packet retains the constructor's exact
old-chart sources and its own readout. Universally refinable clean rings
identify all marks of that same readout with its actual outer endpoint. -/
theorem cylindrical_packed_mixed_wide_readout_with_sources_of_native_tests
    {D : ContinuationData Ω} {lower upper : ChordInterval → Set Target}
    {i o : C(ChordInterval,Target)} {u : ℕ → ContinuationStrip D lower upper i o} {η : ℝ} {N : ℕ}
    (P : PhysicalAffinePacking u η N) (inner : Fin N) (s : ℕ → ℝ)
    (top : Bool) {q : R2} (hSide : q.2 = if top then 1 else 0)
    {d ρ : ℕ → ℝ}
    (hHierarchy : (¬ ∃ j,NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P inner j ∧
        ∃ C : ℝ, ∀ᶠ n in atTop,ρ n ≤ C*|P.scale j n|)
    (hd : ∀ n,0 < d n) (hρ : ∀ n,0 < ρ n)
    (hd₀ : Tendsto d atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hClear : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (P.center inner n))
    (hSmall : Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0)) (hSep : RadialBelow d ρ)
    (hc : Tendsto (fun n ↦ P.center inner n-(s n:ℂ)) atTop (𝓝 (LInv q)))
    (D' : ContinuationData Ω) (gauge : Gauge)
    (hFirst : ∀ X : R2 × Target, (gauge X).1 = X.1)
    (hHoriz : ∀ q (v : TangentSpace Ig q),
      (SmoothAlmostComplexStructure.pullback gauge (continuationPhysicalGraphACS hω D') q v).1 =
        (-v.1.2,v.1.1))
    (hVert : ∀ (q : R2 × Target) (v : TangentSpace Iret q.2), v ≠ 0 →
      0 < (Ω).eval₂ q.2 v
        (SmoothAlmostComplexStructure.pullback gauge (continuationPhysicalGraphACS hω D') q (0,v)).2)
    {Fₑ Hₑ Bₑ : Type}
    [NormedAddCommGroup Fₑ] [NormedSpace ℝ Fₑ] [FiniteDimensional ℝ Fₑ]
    [TopologicalSpace Hₑ] {Iₑ : ModelWithCorners ℝ Fₑ Hₑ} [Iₑ.Boundaryless]
    [TopologicalSpace Bₑ] [ChartedSpace Hₑ Bₑ] [IsManifold Iₑ ∞ Bₑ]
    {jₑ : Bₑ → Target} (hLag : (hω).IsLagrangianEmbedding Iₑ jₑ) (hClosed : IsClosed (range jₑ))
    {K : Set Target} (hK : IsCompact K)
    (hConf : ∀ n,MapsTo (selectedBubbleWindowMap u P.subsequence s n) Floer.closedStrip K)
    (hData : SelectedBubbleGraphInput hω D' gauge u P.subsequence s (closedBall q 1) K)
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ closedBall q 1, z.2 = q.2 →
      (gauge.symm (z,selectedBubbleWindowMap u P.subsequence s n z)).2 ∈ range jₑ)
    (hMass : OriginalMovingRootBoundaryCompactMassExclusion P inner s top q)
    {x y : Target} (hx : x ∈ K) (hy : y ∈ K) (hxTr : (gauge.symm (q,x)).2 ∈ range jₑ)
    {parent child : ℝ → Target} (hPK : MapsTo parent univ K) (hCK : MapsTo child univ K)
    (hParent : Tendsto parent (𝓝[>] (0:ℝ)) (𝓝 x)) (hChild : Tendsto child atTop (𝓝 y))
    {rParent rChild : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo 0 rParent,Tendsto (fun n ↦ selectedBubbleWindowMap u P.subsequence s n
      (boundarySourceAffine top q (compactSignedNeckCenter top q (P.center inner n-(s n:ℂ))+
        ((ρ n*t:ℝ):ℂ)))) atTop (𝓝 (parent t)))
    (hIn : ∀ t ≥ rChild,Tendsto (fun n ↦ selectedBubbleWindowMap u P.subsequence s n
      (boundarySourceAffine top q (compactSignedNeckCenter top q (P.center inner n-(s n:ℂ))+
        ((d n*t:ℝ):ℂ)))) atTop (𝓝 (child t))) :
    ∃ (B : OriginalMovingRootOrderedBands P inner d ρ)
      (points : InteriorNeckMiddleIndex B.m → Fin N → Option ℂ),
      (∀ i j, IntermediateLensOldChart (P.center inner ∘ B.select) (P.center j ∘ B.select)
        (B.width i.1) (P.scale j ∘ B.select) (P.attachment j) (points i j)) ∧
      (∀ i z, z ∈ B.F i ↔ z = 0 ∨ ∃ j, points i j = some z) ∧
      ∃ (τ : ℕ → ℕ), StrictMono τ ∧ StrictMono (P.subsequence ∘ (B.select ∘ τ)) ∧
        ∃ (mark : NativeSignedBoundaryOrderedMarkReadout (boundarySourceAffine top q)
          (selectedBubbleWindowMap u (P.subsequence ∘ (B.select ∘ τ)) (s ∘ (B.select ∘ τ)))
          (fun n ↦ compactSignedNeckCenter top q
            (P.center inner (B.select (τ n))-(s (B.select (τ n)):ℂ)))
          (fun i ↦ B.width i ∘ τ) K {v | (gauge.symm (q,v)).2 ∈ range jₑ}
          x y (B.signed_exception top)),
          ∀ i, mark.mark i = x := by
  obtain ⟨B,points,hSources,hFmem⟩ :=
    P.exists_packed_mixed_ordered_bands_with_sources_of_dominating_floor
    inner hHierarchy hd hρ hd₀ hρ₀ hSmall hSep
  let c (n : ℕ) := compactSignedNeckCenter top q (P.center inner n-(s n:ℂ))
  have hc₀ : Tendsto c atTop (𝓝 0) := compactSignedNeckCenter_tendsto top hc
  have hcR (n : ℕ) : (c n).im = 0 := compactSignedNeckCenter_real top q _
  obtain ⟨hOcc,hGap⟩ := B.packed_mixed_wide_boundary_compact_tests_of_mass_exclusion
    hHierarchy top q hSide s hd hClear hSmall hMass
  have hOut' : ∀ t ∈ Ioo 0 rParent,Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ B.select)
      (s ∘ B.select) n (boundarySourceAffine top q
        (c (B.select n)+((B.width (Fin.last B.m) n*t:ℝ):ℂ)))) atTop (𝓝 (parent t)) := by
    rw [B.last]
    intro t ht
    exact (hOut t ht).comp B.strict.tendsto_atTop
  have hIn' : ∀ t ≥ rChild,Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ B.select)
      (s ∘ B.select) n (boundarySourceAffine top q
        (c (B.select n)+((B.width 0 n*t:ℝ):ℂ)))) atTop (𝓝 (child t)) := by
    rw [B.first]
    intro t ht
    exact (hIn t ht).comp B.strict.tendsto_atTop
  obtain ⟨τ,hτ,hOriginal,⟨mark⟩⟩ :=
    cylindrical_selected_boundary_ordered_readout_of_zero_clean_mass
      u (P.subsequence ∘ B.select) (P.strict.comp B.strict) (s ∘ B.select) D' gauge
      hFirst hLag hClosed top hSide hK (fun n ↦ hConf (B.select n))
      (hData.refineOriginalForPackedPlane B.strict) (B.strict.tendsto_atTop.eventually hTrace)
      hx hy hxTr (hc₀.comp B.strict.tendsto_atTop) (fun n ↦ hcR (B.select n))
      B.positive B.width B.width_pos B.width_zero B.separated (B.signed_exception top)
      hOcc hPK hCK hParent hChild hrParent hOut' hIn'
  let ν := B.select ∘ τ
  have hν : StrictMono ν := B.strict.comp hτ
  refine ⟨B,points,hSources,hFmem,τ,hτ,hOriginal,mark,?_⟩
  exact cylindrical_selected_boundary_readout_all_marks_of_zero_clean_rings
    u (P.subsequence ∘ ν) (s ∘ ν) D' gauge hFirst hHoriz hVert hLag hClosed top hSide hK
    (fun n ↦ hConf (ν n)) (hData.refineOriginalForPackedPlane hν)
    (hν.tendsto_atTop.eventually hTrace) (hc₀.comp hν.tendsto_atTop)
    (fun n ↦ hcR (ν n)) (fun i ↦ B.width i ∘ τ)
    (fun i n ↦ B.width_pos i (τ n)) (fun i ↦ (B.width_zero i).comp hτ.tendsto_atTop)
    (fun i j hij ↦ (B.separated i j hij).comp hτ.tendsto_atTop)
    (B.signed_exception top) mark
    (fun k ψ d' hψ hd' hd'₀ hLo hHi ↦
      hGap k (τ ∘ ψ) d' (hτ.comp hψ) hd' hd'₀ hLo hHi)

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_packed_mixed_wide_readout_with_sources_of_native_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_packed_mixed_wide_readout_with_sources_of_native_tests
