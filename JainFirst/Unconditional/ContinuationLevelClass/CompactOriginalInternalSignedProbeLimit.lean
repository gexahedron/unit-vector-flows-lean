module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalAncestorReadoutSources
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalSignedVacantWholeMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalNearestProbeGeometry
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeSelection
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeRadialClassification
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootBoundaryProbeLimit
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootPlaneJunction

/-! Original compact signed probes at a fixed actual parent mark.
The actual parent width is the retained outer endpoint. Its radial
order gives every occupied width divided by the signed parent scale
tending to zero; actual nearest rows then exclude intrusive old-chart
points using comparison with every direct child at that same mark. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StableExtraction StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

/-- An original probe strictly between the retained child and parent
endpoints converges to the same supplied readout mark. All direct
children at the fixed parent point participate in the nearest comparison;
the supplied original forest, packet, readout and clock are preserved. -/
theorem CompactOriginalSignedRootCleanBands.nearest_direct_child_probe_limit_of_endpoint_ratios
    {D : ContinuationData Ω} {L₀ L₁ : Set X} {input output : C(ChordInterval,X)}
    {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
    {δ : ℝ} {N : ℕ} {P : PhysicalAffinePacking u δ N} (inner parent : Fin N)
    (qParent : ℂ) (top : Bool) {p : R2} {shift : ℕ → ℝ}
    (C : CompactOriginalSignedRootCleanBands P top p shift
      (fun n ↦ compactSignedNeckCenter top p (P.center inner n-(shift n:ℂ)))
      (actualPackedBoundaryWidth (P.scale inner)) (actualPackedBoundaryWidth (P.scale parent)))
    (D' : ContinuationData Ω)
    (hBrane : CompactRemovalBraneAt (if top then L₁ else L₀))
    (hData : CompactBubbleLocalDatum u P.subsequence shift D' p)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (Forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows Forest)
    (hParent : Forest.parent inner = some (parent,qParent))
    (hShape : NativePhysicalChartShape (P.center inner) (P.scale inner) (P.domain inner))
    (hEdge : hShape.edge = some top)
    (hAnchor : NativeAffineRootAnchor shift (P.center inner) (P.scale inner) p)
    (points : SignedBoundaryNeckMiddleIndex C.m → Fin N → Option ℂ)
    (hSources : ∀ i j, IntermediateLensOldChart
      (P.center inner ∘ C.select) (P.center j ∘ C.select) (C.width i.1)
      (P.scale j ∘ C.select) (P.attachment j) (points i j))
    (hF : ∀ i z,z ∈ C.F i ↔ z = 0 ∨
      ∃ j,points i j = some (compactBoundaryPhysicalOffset top z))
    (τ : ℕ → ℕ) (hτ : StrictMono τ) {x y : X} :
    let sel := C.select ∘ τ
    let c n := compactSignedNeckCenter top p (P.center inner (sel n)-(shift (sel n):ℂ))
    ∀ (R : NativeSignedBoundaryOrderedMarkReadout (boundarySourceAffine top p)
      (selectedBubbleWindowMap u (P.subsequence ∘ sel) (shift ∘ sel)) c
      (fun i ↦ C.width i ∘ τ) univ (if top then L₁ else L₀) x y C.F),
      (∀ i,R.mark i = x) →
      ∀ (ψ : ℕ → ℕ),StrictMono ψ → ∀ probe : ℕ → ℂ,
        (∀ᶠ n in atTop,(probe n).im ∈ Icc (0:ℝ) 1) →
        (∀ᶠ n in atTop,0 < dist (probe n) (P.center inner (sel (ψ n)))) →
        RadialBelow (C.width 0 ∘ τ ∘ ψ) (fun n ↦ dist (probe n) (P.center inner (sel (ψ n)))) →
        RadialBelow (fun n ↦ dist (probe n) (P.center inner (sel (ψ n))))
          (C.width (Fin.last C.m) ∘ τ ∘ ψ) →
        (∀ j,Forest.parent j = some (parent,qParent) → ∀ᶠ n in atTop,
          dist (probe n) (P.center inner (sel (ψ n))) ≤ dist (probe n) (P.center j (sel (ψ n)))) →
        Tendsto (fun n ↦ stripMap (u (P.subsequence (sel (ψ n)))).map (L (probe n)))
          atTop (𝓝 x) := by
  dsimp only
  intro R hMarks ψ hψ probe hStrip hPositive hLow hHigh hClosest
  let sel := C.select ∘ τ
  let c (n : ℕ) := compactSignedNeckCenter top p
    (P.center inner (sel n)-(shift (sel n):ℂ))
  have hSel : StrictMono sel := C.strict.comp hτ
  obtain ⟨hp,hc₀,hReal,hε,hε₀,hCentre,hSign⟩ := hShape.signed_neck_anchor hEdge hAnchor
  have hUniform := C.ghosts_locally_uniform D' hBrane hp hData hc₀ hReal τ hτ R
  have hControl := C.vacant_half_annuli_whole_mark D' hBrane hp hData hc₀ hReal τ hτ R
  have hBase : ∀ᶠ n in atTop,
      LInv (boundarySourceAffine top p (c n))+(shift (sel n):ℂ) = P.center inner (sel n) :=
    hSel.tendsto_atTop.eventually hCentre
  have hLiteral : ∀ᶠ n in atTop,(P.center inner (sel n)).im = if top then 1 else 0 :=
    hSel.tendsto_atTop.eventually (hShape.literalEdge top hEdge)
  have hFirstWidth : ∀ᶠ n in atTop,C.width 0 n = |P.scale inner (C.select n)| := by
    filter_upwards [C.strict.tendsto_atTop.eventually hSign] with n hn
    rw [C.first]
    exact hn.1
  have hInner (i : SignedBoundaryNeckMiddleIndex C.m) :
      Tendsto (fun n ↦ P.scale inner (C.select n)/C.width i.1 n) atTop (𝓝 0) :=
    P.original_moving_root_signed_width_rate inner (τ := C.select) (C.width_pos i.1)
      hFirstWidth (C.separated 0 i.1 (Fin.pos_iff_ne_zero.2 i.2.1))
  have hParentRate (i : SignedBoundaryNeckMiddleIndex C.m) :
      Tendsto (fun n ↦ C.width i.1 n/P.scale parent (C.select n)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    have hh := C.separated i.1 (Fin.last C.m) (lt_of_le_of_ne (Fin.le_last _) i.2.2)
    refine hh.congr' ?_
    filter_upwards [C.strict.tendsto_atTop.eventually (P.scale_nonzero parent)] with n hn
    change C.width i.1 n/C.width (Fin.last C.m) n =
      |C.width i.1 n/P.scale parent (C.select n)|
    rw [C.last]
    simp only [Function.comp_apply,actualPackedBoundaryWidth,ite_eq_right hn,abs_div,
      abs_of_pos (C.width_pos i.1 n)]
  have hOccupied (κ : ℕ → ℕ) (hκ : StrictMono κ)
      (k : SignedBoundaryNeckMiddleIndex C.m) (probe : ℕ → ℂ) (v : ℂ) (hv : v ≠ 0)
      (hStrip : ∀ᶠ n in atTop,(probe n).im ∈ Icc (0:ℝ) 1)
      (hProbe : Tendsto (fun n ↦
        (probe n-P.center inner (sel (κ n)))/(C.width k.1 (τ (κ n)):ℂ)) atTop (𝓝 v))
      (hClosest : ∀ j,Forest.parent j = some (parent,qParent) → ∀ᶠ n in atTop,
        dist (probe n) (P.center inner (sel (κ n))) ≤ dist (probe n) (P.center j (sel (κ n)))) :
      Tendsto (fun n ↦ stripMap (u (P.subsequence (sel (κ n)))).map (L (probe n)))
        atTop (𝓝 x) := by
    let z := compactBoundaryPhysicalOffset top v
    have hZero : compactBoundaryPhysicalOffset top 0 = 0 := by
      cases top <;> simp [compactBoundaryPhysicalOffset]
    have hz0 : z ≠ 0 := by
      intro hz
      apply hv
      calc
        v = compactBoundaryPhysicalOffset top z :=
          (compact_boundary_physical_offset_involutive top v).symm
        _ = 0 := by rw [hz,hZero]
    have hzF : z ∉ C.F k := by
      intro hz
      rcases (hF k z).1 hz with hZ | ⟨j,hj⟩
      · exact hz0 hZ
      have hj' : points k j = some v := by
        exact hj.trans (congrArg (fun w : ℂ ↦ some w)
          (compact_boundary_physical_offset_involutive top v))
      have hRole := (hSources k j).refine (hτ.comp hκ)
      rw [hj'] at hRole
      cases hRole with
      | intrusive _ hPoint hSmall =>
        exact hNearest.nearest_direct_child_probe_excludes_intrusive_lens_point
          hParent (C.strict.comp (hτ.comp hκ))
          (fun n ↦ C.width_pos k.1 (τ (κ n)))
          ((hInner k).comp (hτ.comp hκ).tendsto_atTop)
          ((hParentRate k).comp (hτ.comp hκ).tendsto_atTop)
          (points k) (fun j _ ↦ (hSources k j).refine (hτ.comp hκ))
          hv hProbe hPoint hSmall hClosest
    let ξ (n : ℕ) := compactBoundaryPhysicalOffset top
      ((probe n-P.center inner (sel (κ n)))/(C.width k.1 (τ (κ n)):ℂ))
    have hOffset : Continuous (compactBoundaryPhysicalOffset top) := by
      cases top
      · exact continuous_id
      · exact continuous_neg
    have hξ : Tendsto ξ atTop (𝓝 z) := (hOffset.tendsto v).comp hProbe
    have hHP : ∀ᶠ n in atTop,ξ n ∈ HP := by
      filter_upwards [hStrip,hκ.tendsto_atTop.eventually hLiteral] with n hn he
      exact root_signed_probe_mem_halfplane top (C.width_pos k.1 (τ (κ n))) he hn
    have hzHP : z ∈ HP :=
      (isClosed_le continuous_const Complex.continuous_im).mem_of_tendsto hξ hHP
    have hWithin : Tendsto ξ atTop (𝓝[HP \ (C.F k : Set ℂ)] z) :=
      tendsto_nhdsWithin_iff.2 ⟨hξ,hHP.and
        (hξ.eventually ((C.F k).finite_toSet.isClosed.isOpen_compl.mem_nhds hzF))⟩
    have hUniform' : TendstoLocallyUniformlyOn
        (fun n z ↦ selectedBubbleWindowMap u (P.subsequence ∘ sel) (shift ∘ sel) (κ n)
          (boundarySourceAffine top p (planeRescale (c (κ n)) (C.width k.1 (τ (κ n))) z)))
        (fun _ ↦ R.mark k.1) atTop (HP \ (C.F k : Set ℂ)) := by
      intro U hU z hz
      obtain ⟨V,hV,hEvent⟩ := hUniform k U hU z hz
      exact ⟨V,hV,hκ.tendsto_atTop.eventually hEvent⟩
    have hLimit := hUniform'.tendsto_comp continuousWithinAt_const ⟨hzHP,hzF⟩ hWithin
    rw [hMarks k.1] at hLimit
    refine hLimit.congr' ?_
    filter_upwards [hκ.tendsto_atTop.eventually hBase] with n hn
    have hSource := root_signed_probe_source_eq top p (shift (sel (κ n)))
      (P.center inner (sel (κ n))) (c (κ n)) (probe n) (C.width k.1 (τ (κ n)))
      (C.width_pos k.1 (τ (κ n))).ne' hn
    simpa only [selectedBubbleWindowMap_eq,Function.comp_apply,ξ] using
      congrArg (stripMap (u (P.subsequence (sel (κ n)))).map) hSource
  have hVacant (κ : ℕ → ℕ) (hκ : StrictMono κ) (k : Fin C.m) (probe : ℕ → ℂ)
      (hStrip : ∀ᶠ n in atTop,(probe n).im ∈ Icc (0:ℝ) 1)
      (hPos : ∀ᶠ n in atTop,0 < dist (probe n) (P.center inner (sel (κ n))))
      (hSmall : Tendsto (fun n ↦ C.width k.castSucc (τ (κ n))/
        dist (probe n) (P.center inner (sel (κ n)))) atTop (𝓝 0))
      (hLarge : Tendsto (fun n ↦ dist (probe n) (P.center inner (sel (κ n)))/
        C.width k.succ (τ (κ n))) atTop (𝓝 0)) :
      Tendsto (fun n ↦ stripMap (u (P.subsequence (sel (κ n)))).map (L (probe n)))
        atTop (𝓝 x) := by
    let ξ (n : ℕ) := compactBoundaryPhysicalOffset top (probe n-P.center inner (sel (κ n)))
    let z (n : ℕ) := planeRescale (c (κ n)) 1 (ξ n)
    let d (n : ℕ) := dist (probe n) (P.center inner (sel (κ n)))
    have hHP : ∀ᶠ n in atTop,z n ∈ HP := by
      filter_upwards [hStrip,hκ.tendsto_atTop.eventually hLiteral] with n hn he
      have hξ : ξ n ∈ HP := by
        simpa only [Complex.ofReal_one,div_one] using
          root_signed_probe_mem_halfplane top one_pos he hn
      have hcR : (c (κ n)).im = 0 := compactSignedNeckCenter_real top p _
      change 0 ≤ (c (κ n)+1 • ξ n).im
      change 0 ≤ (ξ n).im at hξ
      simpa only [one_smul,Complex.add_im,hcR,zero_add] using hξ
    have hNorm (n : ℕ) : ‖z n-c (κ n)‖ = d n := by
      change ‖(c (κ n)+1 • compactBoundaryPhysicalOffset top
        (probe n-P.center inner (sel (κ n))))-c (κ n)‖ =
          dist (probe n) (P.center inner (sel (κ n)))
      rw [add_sub_cancel_left,one_smul]
      cases top
      · change ‖probe n-P.center inner (sel (κ n))‖ =
          dist (probe n) (P.center inner (sel (κ n)))
        exact (dist_eq_norm _ _).symm
      · change ‖-(probe n-P.center inner (sel (κ n)))‖ =
          dist (probe n) (P.center inner (sel (κ n)))
        rw [norm_neg,dist_eq_norm]
    have hLimit : Tendsto
        (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ sel) (shift ∘ sel) (κ n)
          (boundarySourceAffine top p (z n))) atTop (𝓝 x) := by
      refine tendsto_def.2 ?_
      intro V hV
      obtain ⟨A,_hA,b₀,hb₀,hImage⟩ := hControl k V (by rwa [hMarks k.succ])
      let b := b₀/2
      have hb : 0 < b := half_pos hb₀
      have hbb : b < b₀ := half_lt_self hb₀
      have hBelow : ∀ᶠ n in atTop,C.width k.castSucc (τ (κ n))*A ≤ d n := by
        have h0 : Tendsto (fun n ↦ (C.width k.castSucc (τ (κ n))/d n)*A) atTop (𝓝 0) := by
          simpa only [zero_mul] using hSmall.mul_const A
        filter_upwards [hPos,h0.eventually (Iio_mem_nhds zero_lt_one)] with n hn hRate
        rw [show (C.width k.castSucc (τ (κ n))/d n)*A =
          (C.width k.castSucc (τ (κ n))*A)/d n by ring] at hRate
        simpa only [one_mul] using ((div_lt_iff₀ hn).1 hRate).le
      have hAbove : ∀ᶠ n in atTop,d n ≤ C.width k.succ (τ (κ n))*b := by
        filter_upwards [hLarge.eventually (Iio_mem_nhds hb)] with n hn
        simpa only [mul_comm b] using ((div_lt_iff₀ (C.width_pos k.succ (τ (κ n)))).1 hn).le
      filter_upwards [hκ.tendsto_atTop.eventually (hImage A le_rfl b ⟨hb,hbb⟩),
        hHP,hBelow,hAbove] with n hn hz hLo hHi
      apply hn
      refine ⟨hz,?_,?_⟩
      · change C.width k.castSucc (τ (κ n))*A ≤ ‖z n-c (κ n)‖
        simpa only [hNorm] using hLo
      · change ‖z n-c (κ n)‖ ≤ C.width k.succ (τ (κ n))*b
        simpa only [hNorm] using hHi
    refine hLimit.congr' ?_
    filter_upwards [hκ.tendsto_atTop.eventually hBase] with n hn
    have hSource := root_signed_probe_source_eq top p (shift (sel (κ n)))
      (P.center inner (sel (κ n))) (c (κ n)) (probe n) 1 one_ne_zero hn
    simpa only [selectedBubbleWindowMap_eq,Function.comp_apply,z,ξ,
      Complex.ofReal_one,div_one] using
      congrArg (stripMap (u (P.subsequence (sel (κ n)))).map) hSource
  let distance (n : ℕ) := dist (probe n) (P.center inner (sel (ψ n)))
  apply tendsto_of_strict_refinement
  intro η hη
  obtain ⟨ν,hν,hCase⟩ := exists_strict_radial_probe_band_or_gap
    (fun i ↦ C.width i ∘ τ ∘ ψ ∘ η) (distance ∘ η)
    (fun i ↦ Eventually.of_forall fun n ↦ C.width_pos i (τ (ψ (η n))))
    (hη.tendsto_atTop.eventually hPositive)
    (hLow.comp hη.tendsto_atTop) (hHigh.comp hη.tendsto_atTop)
  rcases hCase with ⟨i,hi0,hiLast,hComparable⟩ | ⟨i,hSmall,hLarge⟩
  · let nextSel := η ∘ ν
    have hnextSel : StrictMono nextSel := hη.comp hν
    obtain ⟨χ,hχ,v,hv,hProbe⟩ := exists_strict_occupied_complex_probe_limit
      (probe ∘ nextSel) (P.center inner ∘ sel ∘ ψ ∘ nextSel) (C.width i ∘ τ ∘ ψ ∘ nextSel)
      (Eventually.of_forall fun n ↦ C.width_pos i (τ (ψ (nextSel n)))) hComparable
    let μ := nextSel ∘ χ
    have hμ : StrictMono μ := hnextSel.comp hχ
    have hLimit := hOccupied (ψ ∘ μ) (hψ.comp hμ) ⟨i,hi0,hiLast⟩
      (probe ∘ μ) v hv (hμ.tendsto_atTop.eventually hStrip) hProbe
      (fun j hj ↦ hμ.tendsto_atTop.eventually (hClosest j hj))
    exact ⟨ν ∘ χ,hν.comp hχ,hLimit⟩
  · let nextSel := η ∘ ν
    have hnextSel : StrictMono nextSel := hη.comp hν
    have hLimit := hVacant (ψ ∘ nextSel) (hψ.comp hnextSel) i (probe ∘ nextSel)
      (hnextSel.tendsto_atTop.eventually hStrip) (hnextSel.tendsto_atTop.eventually hPositive)
      hSmall hLarge
    exact ⟨ν,hν,hLimit⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactOriginalSignedRootCleanBands.nearest_direct_child_probe_limit_of_endpoint_ratios' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactOriginalSignedRootCleanBands.nearest_direct_child_probe_limit_of_endpoint_ratios
