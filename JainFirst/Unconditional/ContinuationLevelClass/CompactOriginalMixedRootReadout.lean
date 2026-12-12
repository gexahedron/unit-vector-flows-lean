module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedIntermediary
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalSignedOccupiedUniform
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMixedRootClearanceSources
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestRootLevelOuterRayShape
import all JainFirst.StripCompactnessRescaling

/-! Strengthen the actual compact clearance readout on its same selected
clock. The pointwise constant is the one produced by the original native
bypass, and the original maximality theorem supplies all compact native
mass tests used by the relative half-disc estimate. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10500000

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ : ℝ} {N₀ N nLevels : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

/-- The same actual compact intermediary converges locally uniformly on
the full clean relative half-plane, including its real edge. The supplied
finite set and native clean-lens tests are unchanged. -/
theorem compact_boundary_root_mixed_intermediary_locally_uniform
    (g₀ : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g₀.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g₀ level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (inner : Fin N) (upper : Bool)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (hEdge : (p (Q.root inner)).2 = if upper then 1 else 0)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {c : ℕ → ℂ} {d : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) (hcR : ∀ n, (c n).im = 0)
    (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    {pivot : ℂ}
    (hPivot : let s := a (level (Q.root inner)) ∘ R.select
      Tendsto (fun n ↦ (((s n : ℂ)+LInv (boundarySourceAffine upper (p (Q.root inner)) (c n))) -
        P.center inner n)/(d n:ℂ)) atTop (𝓝 pivot))
    (hInner : Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0))
    (hAdjacent : ∀ j q, q ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center inner n-P.center j n)/(P.scale j n : ℂ)) atTop (𝓝 q) →
      Tendsto (fun n ↦ P.scale inner n/P.scale j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/P.scale j n) atTop (𝓝 0))
    (F : Finset ℂ) (hF : (F : Set ℂ) ⊆ HP)
    (hLens : ∀ S : Set ℂ, IsCompact S →
      Disjoint S ((F.map (compactMixedBoundaryOffsetEmbedding upper pivot) : Finset ℂ) : Set ℂ) →
      ∀ m : ℕ, ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (P.center inner n) (d n) S)
        (oldNativeTrimUnion P.center P.scale P.domain P.attachment n m))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B) :
    let s := a (level (Q.root inner)) ∘ R.select
    let A := boundarySourceAffine upper (p (Q.root inner))
    ∃ (τ : ℕ → ℕ) (m : X), StrictMono τ ∧ StrictMono (P.subsequence ∘ τ) ∧
      m ∈ (if upper then L₁ else L₀) ∧
      TendstoLocallyUniformlyOn
        (fun n z ↦ selectedBubbleWindowMap u (P.subsequence ∘ τ) (s ∘ τ) n
          (A (planeRescale (c (τ n)) (d (τ n)) z)))
        (fun _ ↦ m) atTop (HP \ (F : Set ℂ)) := by
  dsimp only
  obtain ⟨τ,m,hτ,hOriginal,hm,hVal⟩ :=
    compact_boundary_root_mixed_intermediary_values
      g₀ Q R hMax oldActual inner upper hL hU hCut hNeg hPos hEdge hData
      hc hcR hd hd₀ hPivot hInner hAdjacent F hF hLens hB
  refine ⟨τ,m,hτ,hOriginal,hm,?_⟩
  have hBrane : CompactRemovalBraneAt (if upper then L₁ else L₀) := by
    cases upper
    · exact hL
    · exact hU
  apply compact_selected_occupied_boundary_lens_locally_uniform
    u (P.subsequence ∘ τ) ((a (level (Q.root inner)) ∘ R.select) ∘ τ)
    (D' (Q.root inner)) upper hBrane hEdge
    (hτ.tendsto_atTop.eventually hData) (hc.comp hτ.tendsto_atTop)
    (fun n ↦ hcR (τ n)) (fun n ↦ hd (τ n)) (hd₀.comp hτ.tendsto_atTop)
    F ?_ hVal
  intro T hT hTF
  have hMass :=
    (compact_boundary_root_mixed_clean_fixed_lens_mass_tendsto_zero
      g₀ Q R hMax oldActual inner upper hL hU hCut hNeg hPos hEdge hData
      hcR hc hd hd₀ hPivot hInner hAdjacent F hF hLens hB hT hTF).2
  simpa only [Function.comp_def] using hMass.comp hτ.tendsto_atTop

/-- An actual compact root retains its true finite source set and the
same native constant readout. Every ancestor condition needed by the
clean-lens producer is discharged from the original root property. -/
theorem compact_original_mixed_root_clearance_locally_uniform
    (g₀ : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g₀.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g₀ level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (inner : Fin N)
    (hRoot : ¬∃ j,NativeAffineParent P.center P.scale P.attachment inner j)
    (upper : Bool)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (hEdge : (p (Q.root inner)).2 = if upper then 1 else 0)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {d : ℕ → ℝ} (hd : ∀ n,0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (hD : ∀ᶠ n in atTop,d n = cylindricalSphereClearance upper (P.center inner n))
    (hInner : Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B) :
    let s := a (level (Q.root inner)) ∘ R.select
    let q := p (Q.root inner)
    let offset := compactMixedBoundaryOffsetEmbedding upper
      (if upper then Complex.I else -Complex.I)
    ∃ (τ : ℕ → ℕ) (points : Fin N → Option ℂ) (F₀ F : Finset ℂ) (m : X),
      StrictMono τ ∧ StrictMono (P.subsequence ∘ τ) ∧
      (∀ j,IntermediateLensOldChart (P.center inner ∘ τ) (P.center j ∘ τ)
        (d ∘ τ) (P.scale j ∘ τ) (P.attachment j) (points j)) ∧
      (∀ z,z ∈ F₀ ↔ ∃ j,points j = some z) ∧
      (∀ z,z ∈ F ↔ offset z ∈ F₀) ∧
      (F : Set ℂ) ⊆ HP ∧ m ∈ (if upper then L₁ else L₀) ∧
      (∀ T,IsCompact T → Disjoint T (F₀ : Set ℂ) → ∀ k : ℕ,∀ᶠ n in atTop,
        Disjoint (physicalBubbleFootprint (P.center inner (τ n)) (d (τ n)) T)
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (τ n) k)) ∧
      TendstoLocallyUniformlyOn
        (fun n z ↦ selectedBubbleWindowMap u (P.subsequence ∘ τ) (s ∘ τ) n
          (boundarySourceAffine upper q
            (planeRescale (compactSignedNeckCenter upper q
              (P.center inner (τ n)-(s (τ n):ℂ))) (d (τ n)) z)))
        (fun _ ↦ m) atTop (HP \ (F : Set ℂ)) := by
  dsimp only
  let root := Q.root inner
  let q := p root
  let s := a (level root) ∘ R.select
  let c n := P.center inner n-(s n:ℂ)
  let b n := compactSignedNeckCenter upper q (c n)
  have hc : Tendsto c atTop (𝓝 (LInv q)) :=
    (oldActual.shapes.anchors.anchor inner).1
  have hb : Tendsto b atTop (𝓝 0) := compactSignedNeckCenter_tendsto upper hc
  have hD' : ∀ᶠ n in atTop,d n = cylindricalSphereClearance upper (c n) := by
    filter_upwards [hD] with n hn
    cases upper <;> simpa [c,cylindricalSphereClearance] using hn
  have hC (j : Fin N) : ∀ᶠ n in atTop,(P.center j n).im ∈ Icc (0:ℝ) 1 := by
    filter_upwards [(oldActual.shapes.shape j).eventually_local_center_in_strip
      (fun _ ↦ 0) (P.scale_nonzero j)] with n hn
    simpa [StripCompactness.complexStrip] using hn
  have hAncestor (j : Fin N)
      (hj : NativeAffineParent P.center P.scale P.attachment inner j) :
      Tendsto (fun n ↦ d n/P.scale j n) atTop (𝓝 0) := False.elim (hRoot ⟨j,hj⟩)
  obtain ⟨τ,points,F₀,F,hτ,hSources,hPhysical,hSigned,hF,hOld,hLens⟩ :=
    exists_compact_boundary_root_mixed_clearance_lens_with_sources upper
      P.center P.scale P.domain P.attachment inner hd hD hC
      P.scale_nonzero P.domain_closed hInner (P.pair inner) hAncestor
  let Qt := Q.refineOriginal τ hτ
  let Rt := R.refineOriginal τ hτ
  have hAd (j : Fin N) (z : ℂ) (hz : z ∈ P.attachment j)
      (hZ : Tendsto (fun n ↦ (P.center inner (τ n)-P.center j (τ n))/(P.scale j (τ n):ℂ))
        atTop (𝓝 z))
      (hs : Tendsto (fun n ↦ P.scale inner (τ n)/P.scale j (τ n)) atTop (𝓝 0)) :
      Tendsto (fun n ↦ d (τ n)/P.scale j (τ n)) atTop (𝓝 0) := by
    exact (hAncestor j (nativeAffineParent_of_strict_refine P.scale_nonzero
      (P.pair inner j) hτ ⟨z,hz,hZ,hs⟩)).comp hτ.tendsto_atTop
  have hCentre (n : ℕ) : (s n:ℂ)+c n = P.center inner n := by dsimp [c]; abel
  have hPivot := compact_boundary_root_mixed_pivot_at_clearance upper q hEdge s hd hD'
  simp only [hCentre] at hPivot
  obtain ⟨κ,m,hκ,_hOriginal,hm,hUniform⟩ :=
    compact_boundary_root_mixed_intermediary_locally_uniform
      g₀ Qt Rt hMax (oldActual.refineOriginal hτ) inner upper hL hU hCut hNeg hPos hEdge
      (hτ.tendsto_atTop.eventually hData) (c := b ∘ τ) (d := d ∘ τ)
      (hb.comp hτ.tendsto_atTop) (fun n ↦ compactSignedNeckCenter_real upper q (c (τ n)))
      (fun n ↦ hd (τ n)) (hd₀.comp hτ.tendsto_atTop)
      (hPivot.comp hτ.tendsto_atTop) (hInner.comp hτ.tendsto_atTop)
      hAd F hF hLens (hτ.tendsto_atTop.eventually hB)
  refine ⟨τ ∘ κ,points,F₀,F,m,hτ.comp hκ,P.strict.comp (hτ.comp hκ),
    (fun j ↦ (hSources j).refine hκ),hPhysical,hSigned,hF,hm,?_,hUniform⟩
  intro T hT hTF k
  exact hκ.tendsto_atTop.eventually (hOld T hT hTF k)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mixed_intermediary_locally_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mixed_intermediary_locally_uniform

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_original_mixed_root_clearance_locally_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_original_mixed_root_clearance_locally_uniform
