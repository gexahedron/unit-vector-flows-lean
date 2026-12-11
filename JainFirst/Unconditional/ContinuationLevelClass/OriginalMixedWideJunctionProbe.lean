module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideOccupiedLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideVacantLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeSelection
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeRadialClassification

/-! Every nearest original probe strictly between the mixed wide
endpoint widths converges to the same parent mark. Radial alternatives
and direction extractions are internal; the supplied packet, readout
and original clock are preserved. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction StripCompactness ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

private theorem tendsto_of_strict_refinement
    {X : Type*} [TopologicalSpace X] (f : ℕ → X) {x : X}
    (h : ∀ τ : ℕ → ℕ, StrictMono τ →
      ∃ ν : ℕ → ℕ, StrictMono ν ∧ Tendsto (f ∘ τ ∘ ν) atTop (𝓝 x)) :
    Tendsto f atTop (𝓝 x) := by
  by_contra hn
  obtain ⟨U,hU,hBad⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.1 hn
  obtain ⟨τ,hτ,hAvoid⟩ := extraction_of_frequently_atTop hBad
  obtain ⟨ν,_,hLimit⟩ := h τ hτ
  obtain ⟨n,hn⟩ := (hLimit.eventually_mem hU).exists
  exact hAvoid (ν n) hn

private def refine_signed_readout
    {M : Type} [MetricSpace M] {m : ℕ} {B : ℂ → R2}
    {v : ℕ → R2 → M} {c : ℕ → ℂ} {w : Fin (m+1) → ℕ → ℝ}
    {K Label : Set M} {p q : M} {F : SignedBoundaryNeckMiddleIndex m → Finset ℂ}
    (R : NativeSignedBoundaryOrderedMarkReadout B v c w K Label p q F)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    NativeSignedBoundaryOrderedMarkReadout B (v ∘ τ) (c ∘ τ)
      (fun i ↦ w i ∘ τ) K Label p q F where
  mark := R.mark
  first := R.first
  last := R.last
  confined := R.confined
  label := R.label
  ghost := fun i z hz ↦ (R.ghost i z hz).comp hτ.tendsto_atTop
  outer := by
    intro i hi
    obtain ⟨f,hK,hf,b,hb,hRead⟩ := R.outer i hi
    exact ⟨f,hK,hf,b,hb,fun t ht ↦ (hRead t ht).comp hτ.tendsto_atTop⟩
  inner := by
    intro i hi
    obtain ⟨f,hK,hf,a,hRead⟩ := R.inner i hi
    exact ⟨f,hK,hf,a,fun t ht ↦ (hRead t ht).comp hτ.tendsto_atTop⟩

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

/-- Resolve all wide occupied and vacant alternatives on the supplied
original clock, retaining nearest comparison against every direct child
at the same mark and the exact chosen signed readout. -/
theorem cylindrical_packed_mixed_wide_nearest_probe_limit_of_endpoint_ratios
    {D : ContinuationData Ω} {lower upper : ChordInterval → Set Target}
    {i o : C(ChordInterval,Target)} {u : ℕ → ContinuationStrip D lower upper i o} {η : ℝ} {N : ℕ}
    (P : PhysicalAffinePacking u η N) (inner : Fin N) (s : ℕ → ℝ)
    (top : Bool) {q : R2} (hSide : q.2 = if top then 1 else 0)
    {d ρ : ℕ → ℝ}
    (hHierarchy : (¬ ∃ j,NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P inner j ∧
        ∃ C : ℝ, ∀ᶠ n in atTop,ρ n ≤ C*|P.scale j n|)
    (hd : ∀ n,0 < d n)
    (hClear : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (P.center inner n))
    (hSmall : Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0))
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
    (B : OriginalMovingRootOrderedBands P inner d ρ)
    (points : InteriorNeckMiddleIndex B.m → Fin N → Option ℂ)
    (hSources : ∀ i j, IntermediateLensOldChart (P.center inner ∘ B.select) (P.center j ∘ B.select)
      (B.width i.1) (P.scale j ∘ B.select) (P.attachment j) (points i j))
    (hF : ∀ i z, z ∈ B.F i ↔ z = 0 ∨ ∃ j, points i j = some z)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {ρTree : Type} {roots : ρTree → NativeBubbleRootDatum Ω}
    (forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows forest)
    {parent : Fin N} {zParent : ℂ} (hParent : forest.parent inner = some (parent,zParent))
    {y : Target}
    (Rmark : NativeSignedBoundaryOrderedMarkReadout (boundarySourceAffine top q)
      (selectedBubbleWindowMap u (P.subsequence ∘ (B.select ∘ τ)) (s ∘ (B.select ∘ τ)))
      (fun n ↦ compactSignedNeckCenter top q
        (P.center inner (B.select (τ n))-(s (B.select (τ n)):ℂ)))
      (fun i ↦ B.width i ∘ τ) K {v | (gauge.symm (q,v)).2 ∈ range jₑ}
      (P.map parent zParent) y (B.signed_exception top))
    (x : ℕ → ℂ)
    (hStrip : ∀ᶠ n in atTop, x n ∈ complexStrip)
    (hPos : ∀ᶠ n in atTop,0 < dist (x n) (P.center inner (B.select (τ n))))
    (hLow : RadialBelow (B.width 0 ∘ τ)
      (fun n ↦ dist (x n) (P.center inner (B.select (τ n)))))
    (hHigh : RadialBelow (fun n ↦ dist (x n) (P.center inner (B.select (τ n))))
      (B.width (Fin.last B.m) ∘ τ))
    (hClosest : ∀ j, forest.parent j = some (parent,zParent) → ∀ᶠ n in atTop,
      dist (x n) (P.center inner (B.select (τ n))) ≤
        dist (x n) (P.center j (B.select (τ n)))) :
    Tendsto (fun n ↦ stripMap (u (P.subsequence (B.select (τ n)))).map (L (x n)))
      atTop (𝓝 (P.map parent zParent)) := by
  let distance (n : ℕ) := dist (x n) (P.center inner (B.select (τ n)))
  apply tendsto_of_strict_refinement
  intro ψ hψ
  obtain ⟨ν,hν,hCase⟩ := exists_strict_radial_probe_band_or_gap
    (fun j ↦ B.width j ∘ (τ ∘ ψ)) (distance ∘ ψ)
    (fun j ↦ Eventually.of_forall fun n ↦ B.width_pos j (τ (ψ n)))
    (hψ.tendsto_atTop.eventually hPos)
    (hLow.comp hψ.tendsto_atTop) (hHigh.comp hψ.tendsto_atTop)
  rcases hCase with ⟨j,hj0,hjm,hComparable⟩ | ⟨j,hBelow,hAbove⟩
  · let σ := ψ ∘ ν
    have hσ : StrictMono σ := hψ.comp hν
    obtain ⟨χ,hχ,v,hv,hProbe⟩ := exists_strict_occupied_complex_probe_limit
      (x ∘ σ) (P.center inner ∘ (B.select ∘ (τ ∘ σ))) (B.width j ∘ (τ ∘ σ))
      (Eventually.of_forall fun n ↦ B.width_pos j (τ (σ n))) hComparable
    let ξ := σ ∘ χ
    have hξ : StrictMono ξ := hσ.comp hχ
    have hLimit := cylindrical_packed_mixed_wide_nearest_occupied_probe_limit
      P inner s top hSide hHierarchy hd hClear hSmall hc D' gauge hFirst hHoriz hVert
      hLag hClosed hK hConf hData hTrace hMass B points hSources hF
      (τ ∘ ξ) (hτ.comp hξ) forest hNearest hParent
      (refine_signed_readout Rmark hξ) ⟨j,hj0,hjm⟩ hv
      (hξ.tendsto_atTop.eventually hStrip) hProbe
      (fun k hk ↦ hξ.tendsto_atTop.eventually (hClosest k hk))
    exact ⟨ν ∘ χ,hν.comp hχ,hLimit⟩
  · let ξ := ψ ∘ ν
    have hξ : StrictMono ξ := hψ.comp hν
    have hLimit := cylindrical_packed_mixed_wide_vacant_probe_limit
      P inner s top hSide hHierarchy hd hClear hSmall hc D' gauge hFirst hHoriz hVert
      hLag hClosed hK hConf hData hTrace hMass B
      (τ ∘ ξ) (hτ.comp hξ) (refine_signed_readout Rmark hξ) j (x ∘ ξ)
      (hξ.tendsto_atTop.eventually hStrip) (hξ.tendsto_atTop.eventually hPos)
      hBelow hAbove
    exact ⟨ν,hν,hLimit⟩

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_packed_mixed_wide_nearest_probe_limit_of_endpoint_ratios' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_packed_mixed_wide_nearest_probe_limit_of_endpoint_ratios
