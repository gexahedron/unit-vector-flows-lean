module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscOccupiedLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscVacantLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalGrowingCutProbeGeometry
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeSelection
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeRadialClassification
import all JainFirst.StripCompactnessRescaling

/-! Original same-edge disc junction probes outside growing child cuts.

The actual source-retaining packet, its chosen readout and all-child
nearest inequalities are kept. Finite radial classification and a
nonzero occupied direction are internal to the proof; convergence is
on the initially supplied original clock. This is the same-edge disc
branch, not the complete junction statement for plane children. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction StripCompactness StripPrism

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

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

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy ContinuationRemovable StableExtraction
  Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {E : Type} [Fintype E] [DecidableEq E] {edge : E}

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

/-- A nearest same-edge disc probe outside its full growing cut
converges to the literal original parent mark. All finite occupied and
vacant radial alternatives are discharged internally while the chosen
readout and the original output clock are unchanged. -/
theorem cylindrical_actual_packed_disc_nearest_probe_limit_from_growing_cuts
    {D : ContinuationData Ω} {lower upper : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    {ι : Type} {D' : ι → ContinuationData Ω} {p : ι → R2} {lo hi K' : ι → Set Target}
    {u : ℕ → ContinuationStrip D lower upper i o}
    {δ₀ : ℝ} {N₀ N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
    {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K' P₀}
    (gap : FrozenPayloadRootGap D' p lo hi K')
    {P : PhysicalAffinePacking u gap.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K' P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ gap level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (inner outer : Fin N) (top : Bool)
    (hEdge : (oldActual.shapes.shape inner).edge = some top)
    (hK : IsCompact (K' (Q.root inner)))
    {gauge : Gauge}
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select) n)
      Floer.closedStrip (K' (Q.root inner)))
    (hData : SelectedBubbleGraphInput hω (D' (Q.root inner)) gauge u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (closedBall (p (Q.root inner)) 1) (K' (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    {V₀ W₀ : Type} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [FiniteDimensional ℝ W₀]
    {e₀ : Target → V₀} (he₀ : IsEmbedding e₀) (he₀' : IsImmersion Iret 𝓘(ℝ,V₀) ∞ e₀)
    {e : R2 × Target → W₀} (he : Isometry e) (he' : IsImmersion Ig 𝓘(ℝ,W₀) ∞ e)
    {read : W₀ → V₀} (hReadS : ContDiff ℝ 1 read)
    {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
    [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
    [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
    {j₀ : N₀ → Target} {j₁ : N₁ → Target}
    (hLag₀ : (hω).IsLagrangianEmbedding I₀ j₀) (hLag₁ : (hω).IsLagrangianEmbedding I₁ j₁)
    (hClosed₀ : IsClosed (range j₀)) (hClosed₁ : IsClosed (range j₁))
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x))
    (hFirst : ∀ X : R2 × Target, (gauge X).1 = X.1)
    (hHoriz : ∀ q (v : TangentSpace Ig q),
      (SmoothAlmostComplexStructure.pullback gauge
        (continuationPhysicalGraphACS hω (D' (Q.root inner))) q v).1 = (-v.1.2,v.1.1))
    (hVert : ∀ (q : R2 × Target) (v : TangentSpace Iret q.2), v ≠ 0 →
      0 < (Ω).eval₂ q.2 v (SmoothAlmostComplexStructure.pullback gauge
        (continuationPhysicalGraphACS hω (D' (Q.root inner))) q (0,v)).2)
    {Fₑ Hₑ Nₑ : Type}
    [NormedAddCommGroup Fₑ] [NormedSpace ℝ Fₑ] [FiniteDimensional ℝ Fₑ]
    [TopologicalSpace Hₑ] {Iₑ : ModelWithCorners ℝ Fₑ Hₑ} [Iₑ.Boundaryless]
    [TopologicalSpace Nₑ] [ChartedSpace Hₑ Nₑ] [IsManifold Iₑ ∞ Nₑ]
    {jₑ : Nₑ → Target} (hLagₑ : (hω).IsLagrangianEmbedding Iₑ jₑ) (hClosedₑ : IsClosed (range jₑ))
    (hLabelₑ : range jₑ = if top then range j₁ else range j₀)
    (hTraceₑ : ∀ᶠ n in atTop, ∀ z ∈ closedBall (p (Q.root inner)) 1, z.2 = (p (Q.root inner)).2 →
      (gauge.symm (z,selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select) n z)).2 ∈ range jₑ)
    (hRead : ∀ᶠ n in atTop, EqOn
      (read ∘ (e ∘ selectedWindowGaugedComplexGraph gauge u P.subsequence (a (level (Q.root inner)) ∘ R.select) n))
      ((e₀ ∘ selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select) n) ∘ L)
      (complexStrip ∩ L ⁻¹' ball (p (Q.root inner)) 1))
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ L ⁻¹' ball (p (Q.root inner)) 1,
      let w := selectedWindowGaugedComplexGraph gauge u P.subsequence (a (level (Q.root inner)) ∘ R.select) n
      (z.im = 0 → (w z).2 ∈ range j₀) ∧ (z.im = 1 → (w z).2 ∈ range j₁))
    (hFinish : ∀ top, SelectedDiscClosure hω (D' (Q.root inner)) gauge (L (LInv (p (Q.root inner))))
      (K' (Q.root inner)) top (if top then range j₁ else range j₀) (if top then hi (Q.root inner) else lo (Q.root inner)))
    (C : CylindricalPackedDiscOrderedFences P inner outer top (p (Q.root inner))
      (a (level (Q.root inner)) ∘ R.select))
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {ρTree : Type} {roots : ρTree → NativeBubbleRootDatum Ω}
    (Forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows Forest)
    {zParent : ℂ} (hParent : Forest.parent inner = some (outer,zParent))
    (points : SignedBoundaryNeckMiddleIndex C.m → Fin N → Option ℂ)
    (hSources : ∀ i j, IntermediateLensOldChart (P.center inner ∘ C.select)
      (P.center j ∘ C.select) (C.width i.1) (P.scale j ∘ C.select)
      (P.attachment j) (points i j))
    (hF : ∀ i z, z ∈ C.F i ↔ z = 0 ∨
      ∃ j, points i j = some (compactBoundaryPhysicalOffset top z)) :
    let root := Q.root inner
    let shift := a (level root) ∘ R.select
    let sel := C.select ∘ τ
    let c (n : ℕ) := compactSignedNeckCenter top (p root)
      (P.center inner (sel n)-(shift (sel n):ℂ))
    ∀ (_Rmark : NativeSignedBoundaryOrderedMarkReadout (boundarySourceAffine top (p root))
      (selectedBubbleWindowMap u (P.subsequence ∘ sel) (shift ∘ sel)) c
      (fun i ↦ C.width i ∘ τ) (K' root)
      {v | (gauge.symm (p root,v)).2 ∈ range jₑ}
      (P.map outer zParent) (Q.terminal inner).payload.attachmentValue C.F)
      (x : ℕ → ℂ) (rad : ℕ → ℝ),
      Tendsto rad atTop atTop →
      Tendsto (fun n ↦
        (rad n * |P.scale inner (sel n)|) / |P.scale outer (sel n)|) atTop (𝓝 0) →
      Tendsto (fun n ↦
        (x n-P.center outer (sel n))/(P.scale outer (sel n):ℂ)) atTop (𝓝 zParent) →
      (∀ᶠ n in atTop, x n ∈ complexStrip) →
      (∀ᶠ n in atTop, (stripParameter (x n).re,chordParameter (x n).im) ∈
        if top then nativeUpperDiscExterior (P.center inner (sel n)).re
          |P.scale inner (sel n)| (rad n)
        else nativeLowerDiscExterior (P.center inner (sel n)).re
          |P.scale inner (sel n)| (rad n)) →
      (∀ j, Forest.parent j = some (outer,zParent) → ∀ᶠ n in atTop,
        dist (x n) (P.center inner (sel n)) ≤ dist (x n) (P.center j (sel n))) →
      Tendsto (fun n ↦ stripMap (u (P.subsequence (sel n))).map (L (x n)))
        atTop (𝓝 (P.map outer zParent)) := by
  dsimp only
  intro Rmark x rad hRad hSlow hAt hStrip hOutside hClosest
  let sel := C.select ∘ τ
  let distance (n : ℕ) := dist (x n) (P.center inner (sel n))
  have hRatios := ContinuationLevelClass.original_boundary_probe_endpoint_ratios_from_slow_cuts
    oldActual Forest hParent hEdge sel (C.strict.comp hτ) rad hRad hSlow x hAt hStrip hOutside
  have hPositive : ∀ᶠ n in atTop, 0 < distance n := hRatios.1
  have hInner : RadialBelow (C.width 0 ∘ τ) distance := by
    refine hRatios.2.1.congr' ?_
    filter_upwards [hτ.tendsto_atTop.eventually C.first_abs] with n hn
    simp only [Function.comp_apply,hn,distance,sel]
  have hOuter : RadialBelow distance (C.width (Fin.last C.m) ∘ τ) := by
    refine hRatios.2.2.congr' ?_
    filter_upwards [hτ.tendsto_atTop.eventually C.last_abs] with n hn
    simp only [Function.comp_apply,hn,distance,sel]
  apply tendsto_of_strict_refinement
  intro ψ hψ
  obtain ⟨ν,hν,hCase⟩ := exists_strict_radial_probe_band_or_gap
    (fun j ↦ C.width j ∘ (τ ∘ ψ)) (distance ∘ ψ)
    (fun j ↦ Eventually.of_forall fun n ↦ C.width_pos j (τ (ψ n)))
    (hψ.tendsto_atTop.eventually hPositive)
    (hInner.comp hψ.tendsto_atTop) (hOuter.comp hψ.tendsto_atTop)
  rcases hCase with ⟨j,hj0,hjm,hComparable⟩ | ⟨j,hSmall,hLarge⟩
  · let σ := ψ ∘ ν
    have hσ : StrictMono σ := hψ.comp hν
    obtain ⟨χ,hχ,v,hv,hProbe⟩ := exists_strict_occupied_complex_probe_limit
      (x ∘ σ) (P.center inner ∘ (C.select ∘ (τ ∘ σ))) (C.width j ∘ (τ ∘ σ))
      (Eventually.of_forall fun n ↦ C.width_pos j (τ (σ n))) hComparable
    let λ := σ ∘ χ
    have hλ : StrictMono λ := hσ.comp hχ
    have hContinuous : Continuous (compactBoundaryPhysicalOffset top) := by
      cases top
      · exact continuous_id
      · exact continuous_neg
    have hZero : compactBoundaryPhysicalOffset top 0 = 0 := by
      cases top <;> simp [compactBoundaryPhysicalOffset]
    have hvSigned : compactBoundaryPhysicalOffset top v ≠ 0 := by
      intro heq
      exact hv (compact_boundary_physical_offset_injective top (heq.trans hZero.symm))
    have hSigned : Tendsto (fun n ↦ compactBoundaryPhysicalOffset top
        ((x (λ n)-P.center inner (C.select (τ (λ n))))/(C.width j (τ (λ n)):ℂ)))
        atTop (𝓝 (compactBoundaryPhysicalOffset top v)) :=
      (hContinuous.tendsto v).comp hProbe
    have hLimit := cylindrical_actual_packed_disc_nearest_occupied_probe_limit
      gap Q R hMax oldActual inner outer top hEdge hK hConf hData hB
      he₀ he₀' he he' hReadS hLag₀ hLag₁ hClosed₀ hClosed₁
      hClamp hFirst hHoriz hVert hLagₑ hClosedₑ hLabelₑ hTraceₑ hRead hTrace hFinish
      C (τ ∘ λ) (hτ.comp hλ) Forest hNearest hParent points hSources hF
      (refine_signed_readout Rmark hλ) ⟨j,hj0,hjm⟩ hvSigned
      (hλ.tendsto_atTop.eventually hStrip) hSigned
      (fun k hk ↦ hλ.tendsto_atTop.eventually (hClosest k hk))
    exact ⟨ν ∘ χ,hν.comp hχ,hLimit⟩
  · let λ := ψ ∘ ν
    have hλ : StrictMono λ := hψ.comp hν
    have hLimit := cylindrical_actual_packed_disc_vacant_probe_limit
      gap Q R hMax oldActual inner outer top hEdge hK hConf hData hB
      he₀ he₀' he he' hReadS hLag₀ hLag₁ hClosed₀ hClosed₁
      hClamp hFirst hHoriz hVert hLagₑ hClosedₑ hLabelₑ hTraceₑ hRead hTrace hFinish
      C (τ ∘ λ) (hτ.comp hλ) (refine_signed_readout Rmark hλ) j
      (hλ.tendsto_atTop.eventually hStrip) (hλ.tendsto_atTop.eventually hPositive)
      hSmall hLarge
    exact ⟨ν,hν,hLimit⟩

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_disc_nearest_probe_limit_from_growing_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_disc_nearest_probe_limit_from_growing_cuts
