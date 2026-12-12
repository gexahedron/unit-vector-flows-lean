module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMixedRootReadout
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootEndpoints
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedRays
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedWideChain
import all JainFirst.StripCompactnessRescaling

/-! Retain the actual compact boundary-site sphere's clearance readout,
literal child ray, and full outer annulus on one original clock. The
existing compact wide argument identifies the SAME chosen intermediary
with the original filled value; its extra clock is internal to that
identity proof. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StripCompactness StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "HP" => boundaryHalfPlane

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ δ : ℝ} {N₀ N nLevels : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}


private theorem compact_mixed_cast_domain_mark
    {D₀ : ContinuationData Ω} {q : R2} {low high K : Set X}
    {m : ℂ → X} {S S' : Set ℂ} (h : S = S')
    (T : FrozenPayloadOnChart D₀ q low high K m S) :
    (h ▸ T : FrozenPayloadOnChart D₀ q low high K m S').payload.attachmentValue =
      T.payload.attachmentValue := by
  subst S'
  rfl

/-- Actual maximality produces the true clearance sources and locally
uniform filled-value readout without a separate mass or image premise.
The returned annulus controls every later probe outside its shrinking
hole, not merely one fixed outer ray. -/
theorem compact_original_boundary_sphere_root_clearance_packet
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (inner : Fin N) (top : Bool)
    (hPlane : (oldActual.shapes.shape inner).edge = none)
    (hRoot : ¬∃ j, NativeAffineParent P.center P.scale P.attachment inner j)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (hEdge : (p (Q.root inner)).2 = if top then 1 else 0)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {δw : ℝ} {Z : Finset R2} {v w : R2 → X}
    (hWin : NativeSelectedBubbleWindows u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) δw univ Z v)
    (hpZ : p (Q.root inner) ∈ Z)
    (hFilled : NativePunctureRemovalOutcome (D' (Q.root inner)) (fun _ ↦ L₀) (fun _ ↦ L₁) univ Z v w)
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B) :
    let root := Q.root inner
    let q := p root
    let shift := a (level root) ∘ R.select
    let offset := compactMixedBoundaryOffsetEmbedding top
      (if top then Complex.I else -Complex.I)
    ∃ (sel : ℕ → ℕ) (d ρ hole : ℕ → ℝ)
      (points : Fin N → Option ℂ) (F₀ F : Finset ℂ),
      StrictMono sel ∧ StrictMono (P.subsequence ∘ sel) ∧
      (∀ n,0 < d n) ∧ (∀ n,0 < ρ n) ∧ Tendsto d atTop (𝓝 0) ∧
      Tendsto ρ atTop (𝓝 0) ∧
      (∀ n,0 < |P.scale inner (sel n)|) ∧
      Tendsto (fun n ↦ |P.scale inner (sel n)|) atTop (𝓝 0) ∧
      RadialBelow (fun n ↦ |P.scale inner (sel n)|) (fun n ↦ d n/4) ∧
      Tendsto (fun n ↦ P.scale inner (sel n)/d n) atTop (𝓝 0) ∧ RadialBelow d ρ ∧
      (∀ᶠ n in atTop,d n = cylindricalSphereClearance top (P.center inner (sel n))) ∧
      (∀ᶠ n in atTop,ball (P.center inner (sel n)-(shift (sel n):ℂ)) (d n/4) ⊆ OpenC) ∧
      Tendsto (fun n ↦ dist (P.center inner (sel n)-(shift (sel n):ℂ)) (LInv q)/ρ n)
        atTop (𝓝 0) ∧
      (∀ n,0 < hole n) ∧ Tendsto hole atTop (𝓝 0) ∧
      Tendsto (fun n ↦ hole n/ρ n) atTop (𝓝 0) ∧
      w q ∈ (if top then L₁ else L₀) ∧
      (∀ t ∈ Ioc (0:ℝ) 1,
        Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ sel) (shift ∘ sel) n
          (boundarySourceAffine top q
            (compactSignedNeckCenter top q (P.center inner (sel n)-(shift (sel n):ℂ))+
              (ρ n*t:ℝ)))) atTop (𝓝 (w q))) ∧
      (∀ (ν : ℕ → ℕ),StrictMono ν → ∀ (z : ℕ → ℂ),
        Tendsto z atTop (𝓝 (LInv q)) →
        (∀ᶠ n in atTop,L (z n) ∈ Floer.closedStrip) →
        (∀ᶠ n in atTop,hole (ν n) ≤ dist (z n) (LInv q)) →
        Tendsto (fun n ↦ stripMap (u (P.subsequence (sel (ν n)))).map
          (L (z n)+(shift (sel (ν n)),0))) atTop (𝓝 (w q))) ∧
      (∀ j,IntermediateLensOldChart (P.center inner ∘ sel) (P.center j ∘ sel)
        d (P.scale j ∘ sel) (P.attachment j) (points j)) ∧
      (∀ z,z ∈ F₀ ↔ ∃ j,points j = some z) ∧
      (∀ z,z ∈ F ↔ offset z ∈ F₀) ∧ (F : Set ℂ) ⊆ HP ∧
      (∀ T,IsCompact T → Disjoint T (F₀ : Set ℂ) → ∀ k : ℕ,∀ᶠ n in atTop,
        Disjoint (physicalBubbleFootprint (P.center inner (sel n)) (d n) T)
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (sel n) k)) ∧
      TendstoLocallyUniformlyOn
        (fun n z ↦ selectedBubbleWindowMap u (P.subsequence ∘ sel) (shift ∘ sel) n
          (boundarySourceAffine top q
            (planeRescale (compactSignedNeckCenter top q
              (P.center inner (sel n)-(shift (sel n):ℂ))) (d n) z)))
        (fun _ ↦ w q) atTop (HP \ (F : Set ℂ)) ∧
      ∃ (child : ℝ → X) (R₀ : ℝ),
        Tendsto child atTop (𝓝 (Q.terminal inner).payload.attachmentValue) ∧
        ∀ t ≥ R₀,Tendsto (fun n ↦ selectedBubbleWindowMap u
          (P.subsequence ∘ sel) (shift ∘ sel) n
          (L ((P.center inner (sel n)-(shift (sel n):ℂ))+
            ((|P.scale inner (sel n)| * t:ℝ):ℂ)))) atTop (𝓝 (child t)) := by
  let root := Q.root inner
  let q := p root
  let shift := a (level root) ∘ R.select
  let shape := oldActual.shapes.shape inner
  have hEdgeNone : shape.edge = none := hPlane
  have hDom : P.domain inner = (univ : Set ℂ) := by
    simpa only [hEdgeNone,compactRootDomain] using shape.domain_eq
  let shape' : NativePhysicalChartShape (P.center inner) (P.scale inner) (univ : Set ℂ) :=
    ⟨shape.edge,hDom.symm.trans shape.domain_eq,shape.planeClearance,shape.literalEdge,shape.signedEdge⟩
  let T : FrozenPayloadOnChart (D' root) q L₀ L₁ univ (P.map inner) univ :=
    hDom ▸ Q.terminal inner
  have hMark : T.payload.attachmentValue = (Q.terminal inner).payload.attachmentValue :=
    compact_mixed_cast_domain_mark hDom (Q.terminal inner)
  have hMap : NativePhysicalAffineMapReadback u P.subsequence (P.center inner) (P.scale inner)
      (P.map inner) univ (P.attachment inner) := hDom ▸ oldActual.maps inner
  obtain ⟨τ,d,ρ,hole,hτ,_hOriginal,hd,hρ,hd₀,hρ₀,hε,hε₀,hI,hSep,hClear,hBall,_hb,_hReal,
    hCentre,hHole,hHole₀,hHoleRatio,_hx,hTrace,hOut,hAnnulus,
    child,R₀,_hChildK,_hY,hChild,hIn⟩ :=
    native_cylindrical_original_mixed_root_endpoints_with_annulus hWin hFilled hpZ top hEdge
      (oldActual.shapes.anchors.anchor inner) shape' hEdgeNone T hMap (P.scale_nonzero inner)
  change Tendsto (fun n ↦ |P.scale inner (τ n)|/(d n/4)) atTop (𝓝 0) at hI
  change Tendsto (fun n ↦ d n/ρ n) atTop (𝓝 0) at hSep
  have hR : Tendsto (fun n ↦ |P.scale inner (τ n)|/d n) atTop (𝓝 0) := by
    have hh := hI.div_const (4:ℝ)
    rw [zero_div] at hh
    refine hh.congr fun n ↦ ?_
    have hFour : (d n/4)*4 = d n := by ring
    rw [div_div,hFour]
  have hSmall : Tendsto (fun n ↦ P.scale inner (τ n)/d n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    change Tendsto (fun n ↦ |P.scale inner (τ n)/d n|) atTop (𝓝 0)
    have hAbs (n : ℕ) : |d n| = d n := abs_of_pos (hd n)
    simpa only [abs_div,hAbs] using hR
  let Qt := Q.refineOriginal τ hτ
  let Rt := R.refineOriginal τ hτ
  have hRoot' : ¬∃ j,NativeAffineParent (fun j ↦ P.center j ∘ τ)
      (fun j ↦ P.scale j ∘ τ) P.attachment inner j := by
    rintro ⟨j,hj⟩
    exact hRoot ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hτ hj⟩
  have hClear' : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (P.center inner (τ n)) := by
    filter_upwards [hClear] with n hn
    cases top <;> simpa [cylindricalSphereClearance] using hn
  obtain ⟨κ,points,F₀,F,m,hκ,_hOrig,hSources,hPhysical,hSigned,hF,hm,hOld,hUniform⟩ :=
    compact_original_mixed_root_clearance_locally_uniform
      g Qt Rt hMax (oldActual.refineOriginal hτ) inner hRoot' top hL hU hCut hNeg hPos
      hEdge (hτ.tendsto_atTop.eventually hData) hd hd₀ hClear' hSmall
      (hτ.tendsto_atTop.eventually hB)
  have hVal := fun z hz ↦ hUniform.tendsto_at (a := z) hz
  let c n := P.center inner (τ n)-(shift (τ n):ℂ)
  obtain ⟨ν,_r₀,midChild,hν,_hr₀,hMid,_hNarrow,hWide⟩ :=
    compact_boundary_root_mixed_intermediary_rays
      u ((P.subsequence ∘ τ) ∘ κ) ((shift ∘ τ) ∘ κ) top hEdge
      (c ∘ κ) (hκ.tendsto_atTop.eventually hClear) F hVal
  let ζ := κ ∘ ν
  let ξ := τ ∘ ζ
  have hζ : StrictMono ζ := hκ.comp hν
  have hξ : StrictMono ξ := hτ.comp hζ
  let Qx := Q.refineOriginal ξ hξ
  let Rx := R.refineOriginal ξ hξ
  have hOutBound (j : Fin N)
      (hj : NativeAffineParent (fun j ↦ P.center j ∘ ξ)
        (fun j ↦ P.scale j ∘ ξ) P.attachment inner j) :
      ∃ U : ℝ,∀ᶠ n in atTop,ρ (ζ n) ≤ U*|P.scale j (ξ n)| := by
    exact False.elim (hRoot ⟨j,nativeAffineParent_of_strict_refine
      P.scale_nonzero (P.pair inner j) hξ hj⟩)
  have hMiddle : w q = m :=
    compact_boundary_root_mixed_wide_marks_equal
      g Qx Rx hMax (oldActual.refineOriginal hξ) inner top hL hU hCut hNeg hPos hEdge
      (hξ.tendsto_atTop.eventually hData) (hξ.tendsto_atTop.eventually hB)
      (fun n ↦ hd (ζ n)) (fun n ↦ hρ (ζ n))
      (hd₀.comp hζ.tendsto_atTop) (hρ₀.comp hζ.tendsto_atTop)
      (hSep.comp hζ.tendsto_atTop) hOutBound
      (hζ.tendsto_atTop.eventually hClear') (hSmall.comp hζ.tendsto_atTop)
      hTrace hm (parent := fun _ ↦ w q) (child := midChild)
      tendsto_const_nhds hMid
      (fun t ht ↦ (hOut t ⟨ht.1,ht.2.le⟩).comp hζ.tendsto_atTop) hWide
  rw [← hMiddle] at hUniform
  rw [hMark] at hChild
  let sel := τ ∘ κ
  have hSel : StrictMono sel := hτ.comp hκ
  refine ⟨sel,d ∘ κ,ρ ∘ κ,hole ∘ κ,points,F₀,F,hSel,P.strict.comp hSel,
    (fun n ↦ hd (κ n)),(fun n ↦ hρ (κ n)),hd₀.comp hκ.tendsto_atTop,
    hρ₀.comp hκ.tendsto_atTop,(fun n ↦ hε (κ n)),hε₀.comp hκ.tendsto_atTop,
    hI.comp hκ.tendsto_atTop,hSmall.comp hκ.tendsto_atTop,hSep.comp hκ.tendsto_atTop,
    hκ.tendsto_atTop.eventually hClear',hκ.tendsto_atTop.eventually hBall,
    hCentre.comp hκ.tendsto_atTop,(fun n ↦ hHole (κ n)),hHole₀.comp hκ.tendsto_atTop,
    hHoleRatio.comp hκ.tendsto_atTop,hTrace,?_,?_,hSources,hPhysical,hSigned,hF,hOld,hUniform,
    child,R₀,hChild,?_⟩
  · intro t ht
    exact (hOut t ht).comp hκ.tendsto_atTop
  · intro χ hχ z hz hStrip hAway
    exact hAnnulus (κ ∘ χ) (hκ.comp hχ) z hz hStrip hAway
  · intro t ht
    exact (hIn t ht).comp hκ.tendsto_atTop

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_original_boundary_sphere_root_clearance_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_original_boundary_sphere_root_clearance_packet
