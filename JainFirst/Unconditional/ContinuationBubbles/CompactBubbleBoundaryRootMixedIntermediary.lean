module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryData
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassNative
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassCompactGeometry
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommon
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedCleanMass
import all JainFirst.StripCompactnessRescaling
import all JainFirst.StripBubble2Separation

/-! True clearance-scale compact bridge through the signed boundary lens.
On fixed compact tests avoiding its finite paid sites, maximality supplies
exactly vanishing original measure; the actual native graph bypass reads
a single common physical value on that punctured half-plane. -/

@[expose] public noncomputable section

open Bornology Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralEquationPassage ContinuationCentralSmallEnergy
  StripCompactness StableExtraction
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10500000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "IX" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod IR IX
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}

variable {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ : ℝ} {N₀ N nLevels : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

/-- A fixed compact boundary projection at an actual mixed width has
one native limit away from the genuinely paid sites. That limit lies in
the original fixed brane, even though the old inner chart is a sphere. -/
theorem compact_boundary_root_mixed_intermediary_values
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
      m ∈ (if upper then L₁ else L₀) ∧ ∀ z ∈ HP \ (F : Set ℂ),
        Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ τ) (s ∘ τ) n
          (A (planeRescale (c (τ n)) (d (τ n)) z))) atTop (𝓝 m) := by
  classical
  dsimp only
  let root := Q.root inner
  let q := p root
  let shift := a (level root) ∘ R.select
  let Dlocal := D' root
  let A := closedBall q 1
  let B₀ := boundarySourceAffine upper q
  let w := selectedBubbleWindowMap u P.subsequence shift
  let g (n : ℕ) := selectedShiftedBubbleDensity u P.subsequence shift n ∘ LInv ∘ B₀
  let G := Diffeomorph.refl IG (R2 × X) ∞
  let J := continuationPhysicalGraphACS (hΩ).isNondegenerate Dlocal
  have hA : IsCompact A := isCompact_closedBall _ _
  have hBrane : CompactRemovalBraneAt (if upper then L₁ else L₀) := by
    cases upper
    · exact hL
    · exact hU
  obtain ⟨Br,hM,hBr,hCmp,hLag,hRange⟩ := hBrane
  let _ := hM
  let _ := hBr
  let _ := hCmp
  obtain ⟨V,hV,hVA,hW,hEq,hNative,hTrace,hFull,_⟩ :=
    exists_compact_comparable_boundary_native_windows u P.subsequence shift Dlocal
      upper hEdge hData hc hd hd₀
  obtain ⟨C,hC,U,hKU,hTame⟩ := exists_tame_open_neighborhood_of_confined_graph Ω J
    (physicalGraph_horizontal (hΩ).isNondegenerate Dlocal)
    (physicalGraph_vertical_tame (hΩ).isNondegenerate Dlocal)
    (hA.prod (isCompact_univ : IsCompact (univ : Set X)))
  let formG := (graphPlaneForm C hC.ne').prod Ω
  have hΩG : formG.IsSymplectic := (SymplecticForm.isSymplectic_constSmooth _).prod hΩ
  have hTame' : (U : Set (R2 × X)) ⊆ graphTameLocus formG
      (SmoothAlmostComplexStructure.pullback G J) := by
    intro z hz a ha
    simpa only [G,SmoothAlmostComplexStructure.pullback_refl] using hTame z hz a ha
  let j := Prod.map (graphBoundaryLine q.2) Br.embedding
  have hj : hΩG.isNondegenerate.IsLagrangianEmbedding (𝓘(ℝ).prod Br.model) j :=
    graphProductLabel_isLagrangian C hC.ne' q.2 (hΩ).isNondegenerate hLag
  have hcj : IsClosed (range j) :=
    graphProductLabel_closed q.2 (isCompact_range hLag.isImmersion.contMDiff.continuous).isClosed
  have hrj : range j = {x : R2 | x.2 = q.2} ×ˢ (if upper then L₁ else L₀) := by
    rw [show j = _ from rfl,graphProductLabel_range]
    change _ ×ˢ Br.support = _
    rw [hRange]
  have hTrace' (n : ℕ) (x : R2) (_hx : x ∈ V n) (hx₂ : x.2 = q.2) :
      G.symm (x,w n x) ∈ range j := by
    change (x,w n x) ∈ range j
    rw [hrj]
    exact ⟨hx₂,hTrace n x hx₂⟩
  have hKU' : G.symm '' (A ×ˢ (univ : Set X)) ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact hKU hx
  have hHg : MeasurePreserving (LInv ∘ B₀) :=
    Complex.volume_preserving_equiv_real_prod.symm.comp (measurePreserving_boundarySourceAffine upper q)
  have hHE : MeasurableEmbedding (LInv ∘ B₀) :=
    Complex.measurableEquivRealProd.symm.measurableEmbedding.comp
      (measurableEmbedding_boundarySourceAffine upper q)
  have hg (n : ℕ) : Integrable (g n) :=
    (hHg.integrable_comp_emb hHE).2 (selected_shifted_bubble_density_control u P.subsequence shift n).1
  have hNative' (n : ℕ) (z : ℂ) (hz : B₀ z ∈ openStrip ∩ V n) :
      g n z = localContinuationDensity Dlocal (w n) (B₀ z) := hNative n _ hz
  have hEx (T : Set ℂ) (hT : IsCompact T) (_hTF : T ⊆ HP \ (F : Set ℂ)) :
      ∀ᶠ n in atTop, MapsTo (planeRescale (c n) (d n)) T (ball 0 1 ∩ B₀ ⁻¹' V n) :=
    hFull T hT
  have hVoid (T : Set ℂ) (hT : IsCompact T) (hTF : T ⊆ HP \ (F : Set ℂ)) :
      Tendsto (fun n ↦ ∫ z in StripCompactness.affineFootprint (c n) (d n) T,g n z) atTop (𝓝 0) := by
    obtain ⟨_,hM⟩ := compact_boundary_root_mixed_clean_fixed_lens_mass_tendsto_zero
      g₀ Q R hMax oldActual inner upper hL hU hCut hNeg hPos hEdge hData hcR hc hd hd₀
      hPivot hInner hAdjacent F hF hLens hB hT hTF
    refine hM.congr' ?_
    have hFit : ∀ᶠ n in atTop, MapsTo B₀ (planeRescale (c n) (d n) '' T) closedStrip := by
      filter_upwards [hEx T hT hTF] with n hn
      rintro _ ⟨z,hz,rfl⟩
      have hz' : planeRescale (c n) (d n) z ∈ HP := by
        change 0 ≤ (planeRescale (c n) (d n) z).im
        simpa only [planeRescale,Complex.add_im,hcR,zero_add,Complex.smul_im,smul_eq_mul]
          using mul_nonneg (hd n).le (hTF hz).1
      exact boundarySourceAffine_mem_strip upper hEdge le_rfl ⟨hz',(hn hz).1⟩
    filter_upwards [hFit] with n hn
    have hRead := integral_original_neck_probe u P.subsequence shift n
      (measurePreserving_boundarySourceAffine upper q) (measurableEmbedding_boundarySourceAffine upper q) hn
    simpa only [g,Function.comp_def,StripCompactness.affineFootprint,planeRescale,shift,q,root,B₀] using hRead.symm
  obtain ⟨_,_,t,_,_,ht⟩ := finite_old_lens_clean_positive_real_rays F
  obtain ⟨τ,m,hτ,_,hm,hVal⟩ :=
    exists_common_native_signed_boundary_neck_bypass_value (hΩ).isNondegenerate Dlocal G
      hΩG U hTame' hj hcj (compact_neck_euclidean_smoothEmbedding (E := E))
      hA isCompact_univ hKU' upper hEdge (mem_closedBall_self one_pos.le) (mem_univ (w 0 q))
      hV hVA hW (fun _ ↦ mapsTo_univ _ _) hEq hTrace' hc hcR hd hd₀
      F (x := (t:ℂ)) ⟨(Complex.ofReal_im t).ge,ht t le_rfl⟩ (Complex.ofReal_im t)
      hg hNative' hEx hVoid
  have hm' : m ∈ (if upper then L₁ else L₀) := by
    change (q,m) ∈ range j at hm
    rw [hrj] at hm
    exact hm.2
  exact ⟨τ,m,hτ,P.strict.comp hτ,hm',hVal⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mixed_intermediary_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mixed_intermediary_values
