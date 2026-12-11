module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalSignedRootReadoutSources
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalSignedRootProbeLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootRayAnnulus
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRefinement
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalGrowingCutProbeGeometry
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootInteriorJunction
import all JainFirst.StripCompactnessRescaling

/-! The actual compact signed disc-root junction outside its full slow
growing rectangle. The retained original outer annulus supplies arbitrary
outer probes; occupied and vacant inner regimes use the same finite
source packet and readout. No probe-to-outer-width premise is imposed. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StableExtraction StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ : ℝ} {N₀ N nLevels : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

/-- One actual compact root packet controls every later original nearest
probe outside its full signed slow-growing cut. Comparison is with every
original root. The literal filled-level value and original strip maps
are retained. -/
theorem compact_original_signed_root_junction_of_actual_maximality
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
    (inner : Fin N) (top : Bool) (hEdge : (oldActual.shapes.shape inner).edge = some top)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {δ : ℝ} {Z : Finset R2} {v w : R2 → X}
    (hWin : NativeSelectedBubbleWindows u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) δ univ Z v)
    (hpZ : p (Q.root inner) ∈ Z)
    (hFilled : NativePunctureRemovalOutcome (D' (Q.root inner)) (fun _ ↦ L₀) (fun _ ↦ L₁) univ Z v w)
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (Forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows Forest)
    (hRoot : Forest.parent inner = none) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono (P.subsequence ∘ sel) ∧
      ∀ (ψ : ℕ → ℕ),StrictMono ψ → ∀ (probe : ℕ → ℂ) (rad : ℕ → ℝ),
        Tendsto rad atTop atTop →
        Tendsto (fun n ↦ rad n*|P.scale inner (sel (ψ n))|) atTop (𝓝 0) →
        Tendsto (fun n ↦ probe n-
          (a (level (Q.root inner)) (R.select (sel (ψ n))):ℂ))
          atTop (𝓝 (LInv (p (Q.root inner)))) →
        (∀ᶠ n in atTop,L (probe n) ∈ Floer.closedStrip) →
        (∀ᶠ n in atTop,(stripParameter (probe n).re,chordParameter (probe n).im) ∈
          if top then nativeUpperDiscExterior (P.center inner (sel (ψ n))).re
            |P.scale inner (sel (ψ n))| (rad n)
          else nativeLowerDiscExterior (P.center inner (sel (ψ n))).re
            |P.scale inner (sel (ψ n))| (rad n)) →
        (∀ j,Forest.parent j = none → ∀ᶠ n in atTop,
          dist (probe n) (P.center inner (sel (ψ n))) ≤ dist (probe n) (P.center j (sel (ψ n)))) →
        Tendsto (fun n ↦ stripMap (u (P.subsequence (sel (ψ n)))).map (L (probe n)))
          atTop (𝓝 (w (p (Q.root inner)))) := by
  let root := Q.root inner
  let q := p root
  let shift := a (level root) ∘ R.select
  let shape := oldActual.shapes.shape inner
  have hEdgeSome : shape.edge = some top := hEdge
  have hDom : P.domain inner = HP := by
    simpa only [hEdgeSome,compactRootDomain] using shape.domain_eq
  let shape' : NativePhysicalChartShape (P.center inner) (P.scale inner) HP :=
    ⟨shape.edge,hDom.symm.trans shape.domain_eq,shape.planeClearance,shape.literalEdge,shape.signedEdge⟩
  let terminal : FrozenPayloadOnChart (D' root) q L₀ L₁ univ (P.map inner) HP :=
    hDom ▸ Q.terminal inner
  have hMap : NativePhysicalAffineMapReadback u P.subsequence (P.center inner) (P.scale inner)
      (P.map inner) HP (P.attachment inner) := hDom ▸ oldActual.maps inner
  have hNoAncestor := hNearest.no_ancestor inner hRoot
  obtain ⟨hp,hc,hReal,_hε,_hε₀,_hCentre,hSign⟩ :=
    shape.signed_neck_anchor hEdge (oldActual.shapes.anchors.anchor inner)
  let c (n : ℕ) := compactSignedNeckCenter top q (P.center inner n-(shift n:ℂ))
  obtain ⟨α,ρ,hole,hα,_hOriginal,hρ,hρ₀,_hHole,_hHole₀,hHoleRatio,
      _hAbs,_hAbs₀,hRatio,hCenter,_hcα,_hRealα,hRays,hOuter⟩ :=
    hWin.exists_original_cylindrical_disc_root_ray_pair_with_annulus hFilled hpZ top
      (oldActual.shapes.anchors.anchor inner) shape' hEdge (P.scale_nonzero inner) terminal hMap
  let Pα := P.refineOriginal α hα
  let Qα := Q.refineOriginal α hα
  let Rα := R.refineOriginal α hα
  have hNoAncestorα : ¬∃ j,NativeAffineParent Pα.center Pα.scale Pα.attachment inner j := by
    rintro ⟨j,hj⟩
    exact hNoAncestor ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hα hj⟩
  have hWidth : RadialBelow (actualPackedBoundaryWidth (Pα.scale inner)) ρ := by
    refine hRatio.congr' ?_
    filter_upwards [hα.tendsto_atTop.eventually hSign] with n hn
    change |P.scale inner (α n)|/ρ n =
      actualPackedBoundaryWidth (P.scale inner) (α n)/ρ n
    rw [hn.1]
  obtain ⟨C,points,hSources,hF⟩ := exists_compact_original_signed_root_clean_bands_with_sources
    g Qα Rα hMax (oldActual.refineOriginal hα) inner top hEdge hNoAncestorα hL hU hCut hNeg hPos
    (hα.tendsto_atTop.eventually hData) hρ hρ₀ hWidth (hα.tendsto_atTop.eventually hB)
  let base := α ∘ C.select
  have hBase : StrictMono base := hα.comp C.strict
  have hBrane : CompactRemovalBraneAt (if top then L₁ else L₀) := by
    cases top
    · exact hL
    · exact hU
  have hx : w q ∈ (if top then L₁ else L₀) := by
    cases top
    · have he : (q.1,(0 : ℝ)) = q := Prod.ext rfl hp.symm
      exact he ▸ hFilled.lower_trace q.1
    · have he : (q.1,(1 : ℝ)) = q := Prod.ext rfl hp.symm
      exact he ▸ hFilled.upper_trace q.1
  have hFirstWidth : ∀ᶠ n in atTop,C.width 0 n = |P.scale inner (base n)| := by
    filter_upwards [hBase.tendsto_atTop.eventually hSign] with n hn
    rw [C.first]
    exact hn.1
  obtain ⟨rChild,hInner⟩ := hRays.inner
  obtain ⟨τ,hτ,hOriginal,⟨Rmark⟩⟩ := compact_selected_boundary_ordered_readout_of_zero_clean_mass
    u (P.subsequence ∘ base) (P.strict.comp hBase) (shift ∘ base) (D' root) top hBrane hp
    (hBase.tendsto_atTop.eventually hData) hx (hc.comp hBase.tendsto_atTop)
    (fun n ↦ hReal (base n)) C.positive C.width C.width_pos C.width_zero C.separated C.F
    (fun i T hT hTF ↦ (C.tests i T hT hTF).2)
    (parent := fun _ ↦ w q) tendsto_const_nhds hRays.mark_limit
    (rParent := 1) (rChild := rChild) one_pos
    (fun t ht ↦ by
      rw [C.last]
      simpa only [selectedBubbleWindowMap_eq,Function.comp_def,base,c,q,root,shift] using
        (hRays.outer t ⟨ht.1,ht.2.le⟩).comp C.strict.tendsto_atTop)
    (fun t ht ↦ by
      have hh := (hInner t ht).comp C.strict.tendsto_atTop
      refine hh.congr' ?_
      filter_upwards [hFirstWidth] with n hn
      rw [hn]
      rfl)
  let sel := base ∘ τ
  have hSel : StrictMono sel := hBase.comp hτ
  have hReadMap : selectedBubbleWindowMap u (P.subsequence ∘ base) (shift ∘ base) ∘ τ =
      selectedBubbleWindowMap u (P.subsequence ∘ sel) (shift ∘ sel) := by
    funext n z
    simp only [Function.comp_apply,selectedBubbleWindowMap_eq,sel]
  rw [hReadMap] at Rmark
  have hMarks : ∀ i,Rmark.mark i = w q :=
    C.marks_eq_of_original_gap_mass (D' root) hBrane hp
      (hα.tendsto_atTop.eventually hData) (hc.comp hα.tendsto_atTop)
      (fun n ↦ hReal (α n)) τ hτ Rmark
  obtain ⟨Forestα,_hRoots,_hBubbles,hParents,hNearestα⟩ :=
    hNearest.exists_original_refinement α hα
  have hRootα : Forestα.parent inner = none := by
    rw [hParents]
    exact hRoot
  have hAnchorα : NativeAffineRootAnchor (shift ∘ α)
      (Pα.center inner) (Pα.scale inner) q :=
    ⟨(oldActual.shapes.anchors.anchor inner).1.comp hα.tendsto_atTop,
      (oldActual.shapes.anchors.anchor inner).2.comp hα.tendsto_atTop⟩
  have hHoleRatioB : Tendsto (fun n ↦ hole (C.select n)/C.width (Fin.last C.m) n)
      atTop (𝓝 0) := by
    simpa only [C.last,Function.comp_def] using hHoleRatio.comp C.strict.tendsto_atTop
  have hCenterB : Tendsto (fun n ↦
      dist (P.center inner (base n)-(shift (base n):ℂ)) (LInv q)/C.width (Fin.last C.m) n)
      atTop (𝓝 0) := by
    simpa only [C.last,base,shift,q,root,Function.comp_def] using
      hCenter.comp C.strict.tendsto_atTop
  refine ⟨sel,hSel,hOriginal,?_⟩
  intro ψ hψ probe rad hRad hSlow hAt hStrip hOutside hClosest
  let distance (n : ℕ) := dist (probe n) (P.center inner (sel (ψ n)))
  have hScalePos : ∀ᶠ n in atTop,0 < |P.scale inner (sel (ψ n))| := by
    filter_upwards [(hSel.comp hψ).tendsto_atTop.eventually (P.scale_nonzero inner)] with n hn
    exact abs_pos.2 hn
  have hRadPos : ∀ᶠ n in atTop,0 < rad n := hRad.eventually_gt_atTop 0
  have hLiteral : ∀ᶠ n in atTop,(P.center inner (sel (ψ n))).im = if top then 1 else 0 :=
    (hSel.comp hψ).tendsto_atTop.eventually (shape.literalEdge top hEdge)
  have hStripIm : ∀ᶠ n in atTop,(probe n).im ∈ Icc (0:ℝ) 1 := by
    filter_upwards [hStrip] with n hn
    exact hn
  have hBound : ∀ᶠ n in atTop,|P.scale inner (sel (ψ n))| * rad n ≤ distance n := by
    filter_upwards [hSlow.eventually (Iio_mem_nhds zero_lt_one),hScalePos,hRadPos,
      hLiteral,hStripIm,hOutside] with n hSlowN hsn hrn he hz ho
    have hCut : |P.scale inner (sel (ψ n))| * rad n ∈ Icc (0:ℝ) 1 :=
      ⟨(mul_pos hsn hrn).le,by simpa only [mul_comm] using hSlowN.le⟩
    cases top
    · have hCentre : ((P.center inner (sel (ψ n))).re:ℂ) = P.center inner (sel (ψ n)) := by
        apply Complex.ext
        · rfl
        · simpa only [Complex.ofReal_im,Bool.false_eq_true,ite_false] using he.symm
      have h := ContinuationLevelClass.native_lower_exterior_radius_le hCut hz ho
      rwa [hCentre] at h
    · have hCentre : ((P.center inner (sel (ψ n))).re:ℂ)+Complex.I =
          P.center inner (sel (ψ n)) := by
        apply Complex.ext
        · simp only [Complex.add_re,Complex.ofReal_re,Complex.I_re,add_zero]
        · simpa only [Complex.add_im,Complex.ofReal_im,Complex.I_im,zero_add,ite_true] using he.symm
      have h := ContinuationLevelClass.native_upper_exterior_radius_le hCut hz ho
      rwa [hCentre] at h
  have hPositive : ∀ᶠ n in atTop,0 < distance n := by
    filter_upwards [hScalePos,hRadPos,hBound] with n hsn hrn hn
    exact (mul_pos hsn hrn).trans_le hn
  have hLowAbs : Tendsto (fun n ↦ |P.scale inner (sel (ψ n))|/distance n) atTop (𝓝 0) := by
    have hUpper : ∀ᶠ n in atTop,|P.scale inner (sel (ψ n))|/distance n ≤ 1/rad n := by
      filter_upwards [hPositive,hRadPos,hBound] with n hpn hrn hn
      exact (div_le_div_iff₀ hpn hrn).2 (by simpa only [one_mul] using hn)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ div_nonneg (abs_nonneg _) dist_nonneg)
      hUpper ?_
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hRad
  have hLow : RadialBelow (C.width 0 ∘ τ ∘ ψ) distance := by
    refine hLowAbs.congr' ?_
    filter_upwards [(hτ.comp hψ).tendsto_atTop.eventually hFirstWidth] with n hn
    change |P.scale inner (sel (ψ n))|/distance n = C.width 0 (τ (ψ n))/distance n
    change C.width 0 (τ (ψ n)) = |P.scale inner (sel (ψ n))| at hn
    exact congrArg (fun r : ℝ ↦ r/distance n) hn.symm
  let x (n : ℕ) := probe n-(shift (sel (ψ n)):ℂ)
  have hxStrip : ∀ᶠ n in atTop,x n ∈ complexStrip := by
    filter_upwards [hStripIm] with n hn
    change (probe n-(shift (sel (ψ n)):ℂ)).im ∈ Icc (0:ℝ) 1
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hn
  apply root_probe_limit_from_inner_and_outer
    (fun n ↦ stripMap (u (P.subsequence (sel (ψ n)))).map (L (probe n))) (w q)
    x (fun n ↦ P.center inner (sel (ψ n))-(shift (sel (ψ n)):ℂ)) (LInv q)
    (C.width (Fin.last C.m) ∘ τ ∘ ψ) (hole ∘ C.select ∘ τ ∘ ψ)
    (fun n ↦ C.width_pos (Fin.last C.m) (τ (ψ n)))
    (hHoleRatioB.comp (hτ.comp hψ).tendsto_atTop)
    (hCenterB.comp (hτ.comp hψ).tendsto_atTop)
  · intro κ hκ hOut
    have hLimit := hOuter (C.select ∘ τ ∘ ψ ∘ κ)
      (C.strict.comp (hτ.comp (hψ.comp hκ))) (x ∘ κ)
      (hAt.comp hκ.tendsto_atTop) (hκ.tendsto_atTop.eventually hxStrip) hOut
    refine hLimit.congr fun n ↦ ?_
    apply congrArg (stripMap (u (P.subsequence (sel (ψ (κ n))))).map)
    have hReal : L (shift (sel (ψ (κ n))):ℂ) = (shift (sel (ψ (κ n))),0) := by
      ext <;> simp only [Complex.equivRealProdCLM_apply,Complex.ofReal_re,Complex.ofReal_im]
    change L (probe (κ n)-(shift (sel (ψ (κ n))):ℂ))+
      (shift (sel (ψ (κ n))),0) = L (probe (κ n))
    rw [map_sub,hReal,sub_add_cancel]
  · intro κ hκ hHighLocal
    have hHigh : RadialBelow
        (fun n ↦ dist (probe (κ n)) (P.center inner (sel (ψ (κ n)))))
        (C.width (Fin.last C.m) ∘ τ ∘ (ψ ∘ κ)) := by
      change Tendsto (fun n ↦ dist (probe (κ n)) (P.center inner (sel (ψ (κ n))))/
        C.width (Fin.last C.m) (τ (ψ (κ n)))) atTop (𝓝 0)
      simpa only [x,Function.comp_apply,dist_sub_right] using hHighLocal
    exact C.nearest_root_probe_limit_of_endpoint_ratios inner top (D' root) hBrane
      (hα.tendsto_atTop.eventually hData) Forestα hNearestα hRootα (shape.refine hα) hEdge hAnchorα
      points hSources hF τ hτ Rmark hMarks (ψ ∘ κ) (hψ.comp hκ) (probe ∘ κ)
      (hκ.tendsto_atTop.eventually hStripIm) (hκ.tendsto_atTop.eventually hPositive)
      (hLow.comp hκ.tendsto_atTop) hHigh
      (fun j hj ↦ by
        rw [hParents] at hj
        exact hκ.tendsto_atTop.eventually (hClosest j hj))

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_original_signed_root_junction_of_actual_maximality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_original_signed_root_junction_of_actual_maximality
