module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalMixedWideChain
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootWideSources
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingDiscReadoutMarks
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered

/-! Retain the true-root wide telescope, its actual old-point sources
and the SAME native readout. The floor is actual normal clearance.
Every mark is identified using the original occupied tests and all
strictly refinable vacant rings from the existing native producer. -/

@[expose] public noncomputable section
open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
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

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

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

/-- Keep the actual wide fence packet and source points while returning
one readout with every mark equal to the original outer endpoint. -/
theorem cylindrical_mixed_wide_root_readout_with_sources_of_native_tests
    {D : ContinuationData Ω} {lower upper : ChordInterval → Set Target}
    {i o : C(ChordInterval,Target)} {u : ℕ → ContinuationStrip D lower upper i o} {η : ℝ} {N : ℕ}
    (P : PhysicalAffinePacking u η N) (inner : Fin N) (s : ℕ → ℝ)
    (hRoot : ¬∃ j,NativeAffineParent P.center P.scale P.attachment inner j)
    (top : Bool) {q : R2} (hSide : q.2 = if top then 1 else 0)
    {d ρ : ℕ → ℝ} (hd : ∀ n,0 < d n) (hρ : ∀ n,0 < ρ n)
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
      (∀ i j,IntermediateLensOldChart (P.center inner ∘ B.select) (P.center j ∘ B.select)
        (B.width i.1) (P.scale j ∘ B.select) (P.attachment j) (points i j)) ∧
      (∀ i z,z ∈ B.F i ↔ z = 0 ∨ ∃ j,points i j = some z) ∧
      ∃ (τ : ℕ → ℕ),StrictMono τ ∧ StrictMono (P.subsequence ∘ B.select ∘ τ) ∧
        ∃ (Rmark : NativeSignedBoundaryOrderedMarkReadout (boundarySourceAffine top q)
          (selectedBubbleWindowMap u (P.subsequence ∘ B.select ∘ τ) (s ∘ B.select ∘ τ))
          (fun n ↦ compactSignedNeckCenter top q
            (P.center inner (B.select (τ n))-(s (B.select (τ n)):ℂ)))
          (fun i ↦ B.width i ∘ τ) K {v | (gauge.symm (q,v)).2 ∈ range jₑ}
          x y (B.signed_exception top)),
          ∀ i,Rmark.mark i = x := by
  obtain ⟨B,points,hSources,hSourcesF⟩ := P.exists_original_moving_root_ordered_bands_of_dominating_floor_with_sources
    inner hRoot hd hρ hd₀ hρ₀ hSmall hSep
  let c (n : ℕ) := compactSignedNeckCenter top q (P.center inner n-(s n:ℂ))
  have hc₀ : Tendsto c atTop (𝓝 0) := compactSignedNeckCenter_tendsto top hc
  have hcR (n : ℕ) : (c n).im = 0 := compactSignedNeckCenter_real top q _
  obtain ⟨hOcc,hGap⟩ := B.mixed_wide_boundary_compact_tests_of_mass_exclusion
    hRoot top q hSide s hd hClear hSmall hMass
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
  obtain ⟨τ,hτ,hOriginal,⟨Rmark⟩⟩ :=
    cylindrical_selected_boundary_ordered_readout_of_zero_clean_mass
      u (P.subsequence ∘ B.select) (P.strict.comp B.strict) (s ∘ B.select) D' gauge
      hFirst hLag hClosed top hSide hK (fun n ↦ hConf (B.select n))
      (hData.refineOriginalForPackedPlane B.strict) (B.strict.tendsto_atTop.eventually hTrace)
      hx hy hxTr (hc₀.comp B.strict.tendsto_atTop) (fun n ↦ hcR (B.select n))
      B.positive B.width B.width_pos B.width_zero B.separated (B.signed_exception top)
      hOcc hPK hCK hParent hChild hrParent hOut' hIn'
  refine ⟨B,points,hSources,hSourcesF,τ,hτ,hOriginal,Rmark,?_⟩
  apply cylindrical_selected_boundary_readout_all_marks_of_zero_clean_rings
    u (P.subsequence ∘ B.select ∘ τ) (s ∘ B.select ∘ τ) D' gauge
    hFirst hHoriz hVert hLag hClosed top hSide hK
    (fun n ↦ hConf (B.select (τ n))) (hData.refineOriginalForPackedPlane (B.strict.comp hτ))
    ((B.strict.comp hτ).tendsto_atTop.eventually hTrace)
    (hc₀.comp (B.strict.comp hτ).tendsto_atTop) (fun n ↦ hcR (B.select (τ n)))
    (fun i ↦ B.width i ∘ τ) (fun i n ↦ B.width_pos i (τ n))
    (fun i ↦ (B.width_zero i).comp hτ.tendsto_atTop)
    (fun i j hij ↦ (B.separated i j hij).comp hτ.tendsto_atTop)
    (B.signed_exception top) Rmark
  intro k ψ r hψ hr hr₀ hLo hHi
  obtain ⟨κ,hκ,hStrip,hZero⟩ := hGap k (τ ∘ ψ) r (hτ.comp hψ) hr hr₀ hLo hHi
  exact ⟨κ,hκ,hStrip,hZero⟩

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_wide_root_readout_with_sources_of_native_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_wide_root_readout_with_sources_of_native_tests
