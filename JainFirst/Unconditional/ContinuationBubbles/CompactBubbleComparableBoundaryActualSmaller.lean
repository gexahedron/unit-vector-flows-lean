module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryActualSmallerProbe
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryActualSmallerTerminal
public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatGrowingSmallerActual

/-! Materialize a true compact signed smaller bubble on its *given*
lens and original subsequence. Separation from the paid charts is proved
only when the lens has the original finite clean-core property. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane
local notation "aff" => StableExtraction.planeRescale

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input output : C(ChordInterval,Dart E → UnitSphere)}

/-- Both normalized source branches of the same original charge give
an actual smaller native terminal at the literal signed lens offset.
The terminal is not asserted to be fresh merely from its charge. -/
theorem compact_smaller_signed_probe_actual_terminal
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (s : ℕ → ℝ)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (D' : ContinuationData Ω) (top : Bool) (p : R2)
    (hData : CompactBubbleLocalDatum u σ s D' p)
    {c y : ℕ → ℂ} {d r : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    {q : ℂ} (hy : Tendsto y atTop (𝓝 q)) (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η)
    (hCharge : ∀ᶠ n in atTop,
      let W := originalNeckProbeFootprint (boundarySourceAffine top p) (s n)
        (aff (c n) (d n) '' (HP ∩ closedBall (y n) (r n/2)))
      W ⊆ closedStrip ∧ η ≤ ∫ z in W, continuationDensity D (u (σ n)).map z)
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (σ n)).energy ≤ B) :
    let b n := (s n : ℂ) + LInv (boundarySourceAffine top p (c n))
    ∃ (ρ : ℕ → ℕ) (C : NativeTrimmedPayloadChart u (σ ∘ ρ) D' p L₀ L₁ univ),
      StrictMono ρ ∧ NativeAffineSourceFence C.center C.scale C.domain ∧
      Nonempty (NativePhysicalChartShape C.center C.scale C.domain) ∧
      NativePhysicalAffineMapReadback u (σ ∘ ρ) C.center C.scale C.map C.domain C.exceptional ∧
      NativeAffineRootAnchor (s ∘ ρ) C.center C.scale p ∧
      Tendsto (fun n ↦ (C.center n - b (ρ n))/(d (ρ n) : ℂ)) atTop (𝓝 (compactBoundaryPhysicalOffset top q)) ∧
      Tendsto (fun n ↦ C.scale n / d (ρ n)) atTop (𝓝 0) := by
  dsimp only
  let b n := (s n : ℂ) + LInv (boundarySourceAffine top p (c n))
  obtain ⟨τ,c',ε,R,hτ,hcS,hε,hc',hε₀,hRel,hSmall,hR,hShrink,hScale⟩ :=
    compact_normalized_smaller_signed_lens_from_original_charge u σ hσ s hCut hNeg hPos
      top p hc hd hd₀ hy hr hr₀ hη hCharge
  obtain ⟨κ,hκ,hCases⟩ := compact_selected_graph_cases_of_supplied_normalization
    u hL hU (σ ∘ τ) (s ∘ τ) D' p (hτ.tendsto_atTop.eventually hData) hcS hc'
    hε hε₀ hR hShrink hScale
  let ρ := τ ∘ κ
  have hρ : StrictMono ρ := hτ.comp hκ
  have hData' := hρ.tendsto_atTop.eventually hData
  have hε' (n : ℕ) := hε (κ n)
  have hcρ := hc'.comp hκ.tendsto_atTop
  have hερ := hε₀.comp hκ.tendsto_atTop
  have hBudget : ∀ᶠ n in atTop, (∫ z in (univ : Set ℂ), selectedShiftedBubbleDensity u (σ ∘ ρ) (s ∘ ρ) n z) ≤ B :=
    (hρ.tendsto_atTop.eventually hB).mono fun n hn ↦
      ((selected_shifted_bubble_density_control u σ s (ρ n)).2.2 univ).trans hn
  have hBranches := compact_supplied_physical_branches_of_graph
    u hL hU (σ ∘ ρ) (s ∘ ρ) D' p hData' hε' hcρ hερ
    (by exact hCases) MeasurableSet.univ univ_mem hBudget
  obtain ⟨K,hKc,hKr,⟨k,hCorr⟩,⟨term⟩,hMap⟩ :=
    compact_actual_map_payload_chart_at_supplied_scale u (σ ∘ ρ) (s ∘ ρ) D' p hData'
      hε' hcρ hερ hBranches
  let x (n : ℕ) := compactRootPhysicalCenter K.edge (s (ρ n)) (K.center n)
  let t (n : ℕ) := compactRootSignedScale K.edge (K.radius n)
  have hNZ (n : ℕ) : t n ≠ 0 := by
    have hn := (K.radius_pos n).ne'
    cases hE : K.edge with
    | none => simpa only [t,hE,compactRootSignedScale,reduceCtorEq,ite_false] using hn
    | some e => cases e <;> simp [t,hE,compactRootSignedScale,hn]
  have hTests : NativeTrimmedFootprintReadback u (σ ∘ ρ) x t K.physicalMap (compactRootDomain K.edge) ∅ :=
    NativeTrimmedFootprintReadback.of_full fun T hT hTS ↦ K.physical_mass hT hTS
  have hDomain : compactRootDomain K.edge = univ ∨ compactRootDomain K.edge = HP := by
    cases K.edge <;> simp [compactRootDomain]
  let C : NativeTrimmedPayloadChart u (σ ∘ ρ) D' p L₀ L₁ univ :=
    ⟨x,t,compactRootDomain K.edge,∅,K.physicalMap,hDomain,
      Eventually.of_forall hNZ,K.area_integrable,term,hTests⟩
  have hFence : NativeAffineSourceFence C.center C.scale C.domain :=
    native_signed_root_source_fence K.edge K.radius_pos
  have hShape : Nonempty (NativePhysicalChartShape C.center C.scale C.domain) := by
    change Nonempty (NativePhysicalChartShape x t (compactRootDomain K.edge))
    cases hE : K.edge with
    | none =>
      have hTest' := hTests
      rw [hE] at hTest'
      exact ⟨hTest'.planeShape (Eventually.of_forall hNZ)⟩
    | some e =>
      change Nonempty (NativePhysicalChartShape
        (fun n ↦ compactRootPhysicalCenter K.edge (s (ρ n)) (K.center n))
        (fun n ↦ compactRootSignedScale K.edge (K.radius n)) (compactRootDomain (some e)))
      rw [hE]
      exact ⟨native_fixed_signed_edge_shape e K.radius_pos⟩
  have hAnchor : NativeAffineRootAnchor (s ∘ ρ) C.center C.scale p :=
    native_signed_root_anchor K.edge K.center_tendsto K.radius_tendsto K.correct_edge
  have hSmall' : Tendsto (fun n ↦ ε (κ n) / d (ρ n)) atTop (𝓝 0) := hSmall.comp hκ.tendsto_atTop
  have hSmallC : Tendsto (fun n ↦ ((ε (κ n) / d (ρ n) : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero,Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hSmall'
  have hCorr' : Tendsto (fun n ↦
      (C.center n - ((s (ρ n) : ℂ) + c' (κ n))) / (d (ρ n) : ℂ)) atTop (𝓝 0) := by
    have h := hCorr.mul hSmallC
    simp only [mul_zero] at h
    refine h.congr fun n ↦ ?_
    change ((compactRootLocalAnchor K.edge (c' (κ n)) - c' (κ n)) / (ε (κ n) : ℂ)) *
      ((ε (κ n)/d (ρ n) : ℝ) : ℂ) =
      ((s (ρ n) : ℂ) + compactRootLocalAnchor K.edge (K.center n) -
        ((s (ρ n) : ℂ) + c' (κ n))) / (d (ρ n) : ℂ)
    rw [hKc,Function.comp_apply,Complex.ofReal_div,add_sub_add_left_eq_sub]
    field_simp [Complex.ofReal_ne_zero.2 (hε (κ n)).ne',Complex.ofReal_ne_zero.2 (hd (ρ n)).ne']
  have hOffset : Tendsto (fun n ↦ (C.center n-b (ρ n))/(d (ρ n) : ℂ)) atTop
      (𝓝 (compactBoundaryPhysicalOffset top q)) := by
    have h := hCorr'.add (hRel.comp hκ.tendsto_atTop)
    rw [zero_add] at h
    refine h.congr fun n ↦ ?_
    change (C.center n - ((s (ρ n) : ℂ) + c' (κ n))) / (d (ρ n) : ℂ) +
      ((s (ρ n) : ℂ) + c' (κ n) - b (ρ n)) / (d (ρ n) : ℂ) = _
    rw [← add_div]
    congr 1
    abel
  have hRelative : Tendsto (fun n ↦ C.scale n / d (ρ n)) atTop (𝓝 0) := by
    change Tendsto (fun n ↦ compactRootSignedScale K.edge (K.radius n) / d (ρ n)) atTop (𝓝 0)
    rw [hKr]
    cases hE : K.edge with
    | none => exact hSmall'
    | some e =>
      cases e
      · exact hSmall'
      · simpa only [compactRootSignedScale,ite_true,neg_div,neg_zero,Function.comp_apply] using hSmall'.neg
  exact ⟨ρ,C,hρ,hFence,hShape,hMap,hAnchor,hOffset,hRelative⟩

section ActualMaximum

variable {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {δ₀ : ℝ} {N₀ N nLevels : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

/-- A smaller probe is impossible only with the actual geometric
separation of surviving lens tests from every paid packed chart. On
the upper edge the excluded sites are reflected before testing. -/
theorem no_compact_actual_smaller_signed_off_finite_probe
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (inner : Fin N) (top : Bool)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {c y : ℕ → ℂ} {d r : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (hCentre : P.center inner = fun n ↦ (a (level (Q.root inner)) (R.select n) : ℂ) +
      LInv (boundarySourceAffine top (p (Q.root inner)) (c n)))
    {q : ℂ} (hy : Tendsto y atTop (𝓝 q)) (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0))
    (F : Finset ℂ) (hGood : q ∉ F)
    (hLens : ∀ T : Set ℂ, IsCompact T →
      Disjoint T ((F.map (compactBoundaryPhysicalOffsetEmbedding top) : Finset ℂ) : Set ℂ) →
      ∀ m : ℕ, ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (P.center inner n) (d n) T)
        (oldNativeTrimUnion P.center P.scale P.domain P.attachment n m))
    {η : ℝ} (hη : 0 < η)
    (hCharge : let s := a (level (Q.root inner)) ∘ R.select
      let A := boundarySourceAffine top (p (Q.root inner))
      ∀ᶠ n in atTop,
        let W := originalNeckProbeFootprint A (s n)
          (aff (c n) (d n) '' (HP ∩ closedBall (y n) (r n/2)))
        W ⊆ closedStrip ∧ η ≤ ∫ z in W, continuationDensity D (u (P.subsequence n)).map z)
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B) : False := by
  let root := Q.root inner
  let s := a (level root) ∘ R.select
  obtain ⟨ρ,C,hρ,hFence,⟨hShape⟩,hMap,hAnchor,hOffset,hSmall⟩ :=
    compact_smaller_signed_probe_actual_terminal u hL hU P.subsequence P.strict s hCut hNeg hPos
      (D' root) top (p root) hData hc hd hd₀ hy hr hr₀ hη hCharge hB
  let Qρ := Q.refineOriginal ρ hρ
  let Rρ := R.refineOriginal ρ hρ
  have hOffset' : Tendsto (fun n ↦ (C.center n - P.center inner (ρ n))/(d (ρ n) : ℂ))
      atTop (𝓝 (compactBoundaryPhysicalOffset top q)) := by
    rw [hCentre]
    exact hOffset
  apply FrozenPayloadActualMapPackingCardMaximal.no_smaller_lens_terminal g Qρ Rρ hMax
    (oldActual.refineOriginal hρ) inner (fun n ↦ hd (ρ n))
    (F.map (compactBoundaryPhysicalOffsetEmbedding top)) _ root C hFence hShape hMap hAnchor
    (compact_boundary_physical_offset_not_mem top hGood) hOffset' hSmall
  intro T hT hDis m
  exact hρ.tendsto_atTop.eventually (hLens T hT hDis m)

end ActualMaximum

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_smaller_signed_probe_actual_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_smaller_signed_probe_actual_terminal

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.no_compact_actual_smaller_signed_off_finite_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.no_compact_actual_smaller_signed_off_finite_probe
