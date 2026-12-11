module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalAncestorReadoutSources
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalSignedRootReadoutSources
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassCompactCleanChain
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassPackedRays
import all JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassCompactNearestClean

/-! The actual compact nearest disc-to-disc packet with its selected
physical finite-fence sources and same complete ordered readout. Each
mark is identified with the original parent value at the retained
attachment point, using the actual ancestor-controlled gap tests. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped Topology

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

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ : ℝ} {N₀ N nLevels : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

theorem compact_packed_signed_disc_nearest_readout_with_sources
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (inner outer : Fin N) (top topOut : Bool)
    (hNear : immediateNativeAncestor P inner outer)
    (hEdgeIn : (oldActual.shapes.shape inner).edge = some top)
    (hEdgeOut : (oldActual.shapes.shape outer).edge = some topOut)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B) :
    let root := Q.root inner
    let s := a (level root) ∘ R.select
    let c (n : ℕ) := compactSignedNeckCenter top (p root) (P.center inner n-(s n:ℂ))
    ∃ q ∈ P.attachment outer,
      Tendsto (fun n ↦ (P.center inner n-P.center outer n)/(P.scale outer n:ℂ)) atTop (𝓝 q) ∧
      ∃ (C : CompactOriginalSignedRootCleanBands P top (p root) s c
          (actualPackedBoundaryWidth (P.scale inner)) (actualPackedBoundaryWidth (P.scale outer)))
        (points : SignedBoundaryNeckMiddleIndex C.m → Fin N → Option ℂ),
        (∀ i j, IntermediateLensOldChart (P.center inner ∘ C.select) (P.center j ∘ C.select)
          (C.width i.1) (P.scale j ∘ C.select) (P.attachment j) (points i j)) ∧
        (∀ i z,z ∈ C.F i ↔ z = 0 ∨
          ∃ j,points i j = some (compactBoundaryPhysicalOffset top z)) ∧
        ∃ (κ : ℕ → ℕ),StrictMono κ ∧ StrictMono (P.subsequence ∘ C.select ∘ κ) ∧
        ∃ Rmark : NativeSignedBoundaryOrderedMarkReadout (boundarySourceAffine top (p root))
          (selectedBubbleWindowMap u (P.subsequence ∘ C.select ∘ κ) (s ∘ C.select ∘ κ))
          (c ∘ C.select ∘ κ) (fun i ↦ C.width i ∘ κ) univ
          (if top then L₁ else L₀) (P.map outer q) (Q.terminal inner).payload.attachmentValue C.F,
          ∀ i,Rmark.mark i = P.map outer q := by
  classical
  dsimp only
  let root := Q.root inner
  let p₀ := p root
  let s := a (level root) ∘ R.select
  let c (n : ℕ) := compactSignedNeckCenter top p₀ (P.center inner n-(s n:ℂ))
  let ε := actualPackedBoundaryWidth (P.scale inner)
  let ρ := actualPackedBoundaryWidth (P.scale outer)
  let SIn := oldActual.shapes.shape inner
  let SOut := oldActual.shapes.shape outer
  obtain ⟨q,hq,hRel,hScale⟩ := hNear.1
  have hEdgeEq : topOut = top := by
    have hr : Tendsto (fun n ↦ (P.scale outer n:ℂ)) atTop (𝓝 0) := by
      simpa only [Complex.ofReal_zero,Function.comp_def] using
        (continuous_ofReal.tendsto (0 : ℝ)).comp (oldActual.shapes.anchors.anchor outer).2
    have hΔ : Tendsto (fun n ↦ P.center inner n-P.center outer n) atTop (𝓝 0) := by
      have hh := hRel.mul hr
      rw [mul_zero] at hh
      refine hh.congr' ?_
      filter_upwards [P.scale_nonzero outer] with n hn
      exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hn)
    have hIm : Tendsto (fun n ↦ (P.center inner n-P.center outer n).im) atTop (𝓝 0) := by
      simpa only [Complex.zero_im,Function.comp_def] using
        (Complex.continuous_im.tendsto (0:ℂ)).comp hΔ
    have hFixed : Tendsto (fun n ↦ (P.center inner n-P.center outer n).im) atTop
        (𝓝 ((if top then 1 else 0)-(if topOut then 1 else 0))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [SIn.literalEdge top hEdgeIn,SOut.literalEdge topOut hEdgeOut] with n hn hm
      rw [Complex.sub_im,hn,hm]
    have hEq := tendsto_nhds_unique hIm hFixed
    cases top <;> cases topOut <;> first | rfl | norm_num at hEq
  subst topOut
  obtain ⟨hp,hc,hReal,_,_,hCentre,hInSign⟩ := SIn.signed_neck_anchor hEdgeIn
    (oldActual.shapes.anchors.anchor inner)
  obtain ⟨hpOut,_,_,hρ,hρ₀,_,hOutSign⟩ := SOut.signed_neck_anchor hEdgeOut
    (oldActual.shapes.anchors.anchor outer)
  have hSame : ∀ᶠ n in atTop, (P.center inner n).im = (P.center outer n).im := by
    filter_upwards [SIn.literalEdge top hEdgeIn,SOut.literalEdge top hEdgeOut] with n hn hm
    exact hn.trans hm.symm
  have hqReal : q.im = 0 := by
    have hlim := (Complex.continuous_im.tendsto q).comp hRel
    have hZero : Tendsto (fun n ↦ ((P.center inner n-P.center outer n)/(P.scale outer n:ℂ)).im)
        atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hSame] with n hn
      simp [Complex.div_im,hn]
    exact tendsto_nhds_unique hlim hZero
  have hDomIn : P.domain inner = HP := by
    exact SIn.domain_eq.trans (congrArg compactRootDomain (show SIn.edge = some top from hEdgeIn))
  have hDomOut : P.domain outer = HP := by
    exact SOut.domain_eq.trans (congrArg compactRootDomain (show SOut.edge = some top from hEdgeOut))
  let Tin := (Q.terminal inner).signedDomainReadback hDomIn
  let Tout := (Q.terminal outer).signedDomainReadback hDomOut
  have hMapIn : NativePhysicalAffineMapReadback u P.subsequence (P.center inner) (P.scale inner)
      (P.map inner) HP (P.attachment inner) := by
    simpa only [hDomIn] using oldActual.maps inner
  have hMapOut : NativePhysicalAffineMapReadback u P.subsequence (P.center outer) (P.scale outer)
      (P.map outer) HP (P.attachment outer) := by
    simpa only [hDomOut] using oldActual.maps outer
  have hConf : P.map outer q ∈ (if top then L₁ else L₀) :=
    Tout.real_affine_value_mem_boundary hpOut hqReal
  let parent (t : ℝ) := P.map outer (q+(t:ℂ))
  let child (t : ℝ) := P.map inner (t:ℂ)
  have hParent : Tendsto parent (𝓝[>] (0:ℝ)) (𝓝 (P.map outer q)) := by
    have hqH : q ∈ HP := by change 0 ≤ q.im; simp [hqReal]
    apply (Tout.continuousOn_affine q hqH).tendsto.comp
    refine tendsto_nhdsWithin_iff.2 ⟨?_,Eventually.of_forall fun t ↦ ?_⟩
    · have hCont : Continuous (fun t : ℝ ↦ q+(t:ℂ)) := continuous_const.add continuous_ofReal
      simpa only [Complex.ofReal_zero,add_zero] using
        (hCont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · change 0 ≤ (q+(t:ℂ)).im
      simp [hqReal]
  obtain ⟨rParent,hrParent,hRay⟩ :=
    packed_boundary_parent_real_ray hMapOut hSame (P.scale_nonzero outer) hqReal hRel
  have hOut (t : ℝ) (ht : t ∈ Ioo 0 rParent) :
      Tendsto (fun n ↦ selectedBubbleWindowMap u P.subsequence s n
        (boundarySourceAffine top p₀ (c n+((ρ n*t:ℝ):ℂ)))) atTop (𝓝 (parent t)) := by
    apply (hRay t ht).congr'
    filter_upwards [hCentre,hOutSign] with n hn hm
    rw [selectedBubbleWindowMap_eq,signed_boundary_sample_window_original,hn,hm.2]
  obtain ⟨hChild,rChild,hIn⟩ := packed_boundary_child_signed_ray_to_infinity
    Tin hMapIn top s hCentre (hInSign.mono fun _ hn ↦ hn.2)
  have hRatio : RadialBelow ε ρ :=
    actualPackedBoundaryWidth_ratio_tendsto (P.scale_nonzero inner) (P.scale_nonzero outer) hScale
  have hOuter := native_ancestor_outer_width_of_nearest_bound (P := P) (ρ := ρ) (i := inner)
    (Or.inr ⟨outer,hNear,1,one_pos,
      hOutSign.mono fun n hn ↦ by simpa only [one_mul] using hn.1.le⟩)
  obtain ⟨C,points,hSources,hF,_hAncestor⟩ :=
    exists_compact_packed_signed_clean_bands_with_sources_of_ancestor_bound
    g Q R hMax oldActual inner top hEdgeIn hL hU hCut hNeg hPos hData hρ hρ₀ hRatio hOuter hB
  have hSel := C.strict.tendsto_atTop
  have hBrane : CompactRemovalBraneAt (if top then L₁ else L₀) := by
    cases top
    · exact hL
    · exact hU
  obtain ⟨κ,hκ,hOriginal,⟨T⟩⟩ := compact_selected_boundary_ordered_readout_of_zero_clean_mass
    u (P.subsequence ∘ C.select) (P.strict.comp C.strict) (s ∘ C.select) (D' root) top hBrane hp
    (hSel.eventually hData) hConf (hc.comp hSel) (fun n ↦ hReal (C.select n))
    C.positive C.width C.width_pos C.width_zero C.separated C.F
    (fun i V hV hVF ↦ (C.tests i V hV hVF).2)
    (parent := parent) (child := child) hParent hChild hrParent
    (fun t ht ↦ by
      rw [C.last]
      exact (hOut t ht).comp hSel)
    (fun t ht ↦ by
      rw [C.first]
      exact (hIn t ht).comp hSel)
  have hMap : selectedBubbleWindowMap u (P.subsequence ∘ C.select) (s ∘ C.select) ∘ κ =
      selectedBubbleWindowMap u (P.subsequence ∘ C.select ∘ κ) (s ∘ C.select ∘ κ) := by
    funext n z
    simp only [Function.comp_apply,selectedBubbleWindowMap_eq]
  rw [hMap] at T
  have hMarks : ∀ i,T.mark i = P.map outer q :=
    C.marks_eq_of_original_gap_mass (D' root) hBrane hp hData hc hReal κ hκ T
  exact ⟨q,hq,hRel,C,points,hSources,hF,κ,hκ,hOriginal,T,hMarks⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_packed_signed_disc_nearest_readout_with_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_packed_signed_disc_nearest_readout_with_sources
