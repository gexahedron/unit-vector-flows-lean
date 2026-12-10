module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootProbeRefinement
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootNativeReadouts
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingOccupiedUniform
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingVacantWholeMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeSelection
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeRadialClassification
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootPlaneProbeLimit
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootPlaneJunction
import all JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryActualSmallerProbe
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedSignedTests
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered
import all JainFirst.StripCompactnessRescaling

/-! Occupied and vacant probes of the same original signed root packet.
The original native mass tests give locally uniform occupied limits and
whole vacant annuli; all genuine roots participate in nearest selection. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy ContinuationRemovable StableExtraction
  Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

variable {E : Type} [Fintype E] [DecidableEq E] {edge : E}

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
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
local notation "HP" => boundaryHalfPlane

private theorem root_signed_probe_mem_halfplane
    (top : Bool) {c z : ℂ} {d : ℝ} (hd : 0 < d)
    (hc : c.im = if top then 1 else 0) (hz : z.im ∈ Icc (0:ℝ) 1) :
    compactBoundaryPhysicalOffset top ((z-c)/(d:ℂ)) ∈ HP := by
  cases top
  · change 0 ≤ ((z-c)/(d:ℂ)).im
    rw [Complex.div_ofReal_im,Complex.sub_im,
      show c.im = 0 from hc,sub_zero]
    exact div_nonneg hz.1 hd.le
  · change 0 ≤ (-((z-c)/(d:ℂ))).im
    rw [Complex.neg_im,Complex.div_ofReal_im,Complex.sub_im,
      show c.im = 1 from hc,← neg_div,neg_sub]
    exact div_nonneg (sub_nonneg.2 hz.2) hd.le

private theorem root_signed_probe_source_eq
    (top : Bool) (q : R2) (s : ℝ) (c b z : ℂ) (d : ℝ) (hd : d ≠ 0)
    (hBase : LInv (boundarySourceAffine top q b)+(s:ℂ) = c) :
    boundarySourceAffine top q
      (planeRescale b d (compactBoundaryPhysicalOffset top ((z-c)/(d:ℂ))))+(s,0) = L z := by
  have hBase' : (s:ℂ)+LInv (boundarySourceAffine top q b) = c :=
    (add_comm _ _).trans hBase
  have hRecover :
      planeRescale c d (compactBoundaryPhysicalOffset top
        (compactBoundaryPhysicalOffset top ((z-c)/(d:ℂ)))) = z := by
    change c+d • compactBoundaryPhysicalOffset top
      (compactBoundaryPhysicalOffset top ((z-c)/(d:ℂ))) = z
    rw [compact_boundary_physical_offset_involutive top,Complex.real_smul,
      mul_comm (d:ℂ),div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hd)]
    abel
  have h := compact_boundary_comparable_signed_source top q b d s
    (compactBoundaryPhysicalOffset top ((z-c)/(d:ℂ)))
  rw [hBase',compact_boundary_signed_offset_affine,hRecover] at h
  exact h.symm

theorem OriginalMovingRootOrderedTelescope.boundary_nearest_probe_limit_of_endpoint_ratios
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    {u : ℕ → ContinuationStrip D lo hi i o} {η : ℝ} {nCharts : ℕ}
    {P : PhysicalAffinePacking u η nCharts} {inner : Fin nCharts} {shift : ℕ → ℝ}
    (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0)
    {K : Set Target} {x y : Target} {f : ℝ → Target}
    (C : OriginalMovingRootOrderedTelescope P inner shift (boundarySourceAffine top q)
      (fun n ↦ compactSignedNeckCenter top q (P.center inner n-(shift n:ℂ))) K x y f)
    (D' : ContinuationData Ω) (g : Gauge)
    (hFirst : ∀ x : R2 × Target, (g x).1 = x.1)
    {F H N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {I' : ModelWithCorners ℝ F H} [I'.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I' ∞ N]
    {j : N → Target} (hLag : (hω).IsLagrangianEmbedding I' j) (hClosed : IsClosed (range j))
    (hK : IsCompact K)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (Forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows Forest)
    (hRoot : Forest.parent inner = none)
    (hShape : NativePhysicalChartShape (P.center inner) (P.scale inner) (P.domain inner))
    (hEdge : hShape.edge = some top)
    (hAnchor : NativeAffineRootAnchor shift (P.center inner) (P.scale inner) q)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence shift n) Floer.closedStrip K)
    (hData : SelectedBubbleGraphInput hω D' g u P.subsequence shift (closedBall q 1) K)
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ closedBall q 1, z.2 = q.2 →
      (g.symm (z,selectedBubbleWindowMap u P.subsequence shift n z)).2 ∈ range j)
    (hMass : OriginalMovingRootBoundaryCompactMassExclusion P inner shift top q)
    (points : InteriorNeckMiddleIndex C.bands.m → Fin nCharts → Option ℂ)
    (hSources : ∀ i j, IntermediateLensOldChart
      (P.center inner ∘ C.preselect ∘ C.bands.select)
      (P.center j ∘ C.preselect ∘ C.bands.select) (C.bands.width i.1)
      (P.scale j ∘ C.preselect ∘ C.bands.select) (P.attachment j) (points i j))
    (hF : ∀ i z,z ∈ C.bands.F i ↔ z = 0 ∨ ∃ j,points i j = some z)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    let B := C.bands
    let base := C.preselect ∘ B.select
    let sel := base ∘ τ
    let c n := compactSignedNeckCenter top q (P.center inner (sel n)-(shift (sel n):ℂ))
    ∀ (Rmark : NativeSignedBoundaryOrderedMarkReadout (boundarySourceAffine top q)
      (selectedBubbleWindowMap u (P.subsequence ∘ sel) (shift ∘ sel)) c
      (fun i ↦ B.width i ∘ τ) K {v | (g.symm (q,v)).2 ∈ range j}
      x y (B.signed_exception top)), (∀ i,Rmark.mark i = x) →
      ∀ (ψ : ℕ → ℕ),StrictMono ψ → ∀ probe : ℕ → ℂ,
        (∀ᶠ n in atTop,probe n ∈ complexStrip) →
        (∀ᶠ n in atTop,0 < dist (probe n) (P.center inner (sel (ψ n)))) →
        RadialBelow (B.width 0 ∘ τ ∘ ψ) (fun n ↦ dist (probe n) (P.center inner (sel (ψ n)))) →
        RadialBelow (fun n ↦ dist (probe n) (P.center inner (sel (ψ n))))
          (B.width (Fin.last B.m) ∘ τ ∘ ψ) →
        (∀ j,Forest.parent j = none → ∀ᶠ n in atTop,
          dist (probe n) (P.center inner (sel (ψ n))) ≤ dist (probe n) (P.center j (sel (ψ n)))) →
        Tendsto (fun n ↦ stripMap (u (P.subsequence (sel (ψ n)))).map (L (probe n)))
          atTop (𝓝 x) := by
  classical
  dsimp only
  intro Rmark hMarks ψ hψ probe hStrip hPositive hLow hHigh hClosest
  let B := C.bands
  let base := C.preselect ∘ B.select
  let sel := base ∘ τ
  let c (n : ℕ) := compactSignedNeckCenter top q
    (P.center inner (sel n)-(shift (sel n):ℂ))
  have hBaseSel : StrictMono base := C.prestrict.comp B.strict
  have hSel : StrictMono sel := hBaseSel.comp hτ
  have hNoAncestor := hNearest.no_ancestor inner hRoot
  let P' := P.refineOriginal C.preselect C.prestrict
  have hRoot' : ¬∃ j,NativeAffineParent P'.center P'.scale P'.attachment inner j := by
    rintro ⟨j,hj⟩
    exact hNoAncestor ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero
      (P.pair inner j) C.prestrict hj⟩
  have hMass' : OriginalMovingRootBoundaryCompactMassExclusion P' inner
      (shift ∘ C.preselect) top q := by
    intro ν hν d hd hd₀ hInner hAd hDrift F₀ F hF₀ hSign hLens T hT hTF
    exact hMass (C.preselect ∘ ν) (C.prestrict.comp hν) d hd hd₀ hInner
      hAd hDrift F₀ F hF₀ hSign hLens T hT hTF
  obtain ⟨hOcc,hGap⟩ := B.boundary_compact_tests_of_mass_exclusion hRoot'
    (Eventually.of_forall fun _ ↦ rfl) (hShape.refine C.prestrict) top hEdge q hq
    (shift ∘ C.preselect) hMass'
  have hc : Tendsto c atTop (𝓝 0) :=
    (compactSignedNeckCenter_tendsto top hAnchor.1).comp hSel.tendsto_atTop
  have hData' := hData.refineOriginalForPackedPlane hSel
  have hUniform := cylindrical_selected_ordered_ghosts_locally_uniform
    u (P.subsequence ∘ sel) (shift ∘ sel) D' g hFirst hLag hClosed top hq hK
    (fun n ↦ hConf (sel n)) hData' (hSel.tendsto_atTop.eventually hTrace) hc
    (fun n ↦ compactSignedNeckCenter_real top q _)
    (fun i ↦ B.width i ∘ τ) (fun i n ↦ B.width_pos i (τ n))
    (fun i ↦ (B.width_zero i).comp hτ.tendsto_atTop)
    (B.signed_exception top) Rmark
    (fun i T hT hTF ↦ (hOcc i T hT hTF).comp hτ.tendsto_atTop)
  have hControl := cylindrical_selected_ordered_vacant_half_annuli_whole_mark
    u (P.subsequence ∘ sel) (shift ∘ sel) D' g hFirst hLag hClosed top hq hK
    (fun n ↦ hConf (sel n)) hData' (hSel.tendsto_atTop.eventually hTrace) hc
    (fun n ↦ compactSignedNeckCenter_real top q _)
    (fun i ↦ B.width i ∘ τ) (fun i n ↦ B.width_pos i (τ n))
    (fun i ↦ (B.width_zero i).comp hτ.tendsto_atTop)
    (fun i j hij ↦ (B.separated i j hij).comp hτ.tendsto_atTop)
    (B.signed_exception top) Rmark
    (fun i κ d hκ hd hd₀ hLo hHi ↦
      hGap i (τ ∘ κ) d (hτ.comp hκ) hd hd₀ hLo hHi)
  have hBase : ∀ᶠ n in atTop,
      LInv (boundarySourceAffine top q (c n))+(shift (sel n):ℂ) = P.center inner (sel n) :=
    hSel.tendsto_atTop.eventually (native_original_root_boundary_center_eq shift hShape hEdge hq)
  have hLiteral : ∀ᶠ n in atTop,(P.center inner (sel n)).im = if top then 1 else 0 :=
    hSel.tendsto_atTop.eventually (hShape.literalEdge top hEdge)
  have hFirstWidth : B.width 0 = fun n ↦ |P.scale inner (base n)| := B.first
  have hInner (i : InteriorNeckMiddleIndex B.m) :
      Tendsto (fun n ↦ P.scale inner (base n)/B.width i.1 n) atTop (𝓝 0) := by
    exact P.original_moving_root_signed_width_rate inner (τ := base) (B.width_pos i.1)
      (Eventually.of_forall fun n ↦ congrFun hFirstWidth n)
      (B.separated 0 i.1 (Fin.pos_iff_ne_zero.2 i.2.1))
  have hOccupied (κ : ℕ → ℕ) (hκ : StrictMono κ)
      (k : InteriorNeckMiddleIndex B.m) (probe : ℕ → ℂ) (v : ℂ) (hv : v ≠ 0)
      (hStrip : ∀ᶠ n in atTop,probe n ∈ complexStrip)
      (hProbe : Tendsto (fun n ↦
        (probe n-P.center inner (sel (κ n)))/(B.width k.1 (τ (κ n)):ℂ)) atTop (𝓝 v))
      (hClosest : ∀ j,Forest.parent j = none → ∀ᶠ n in atTop,
        dist (probe n) (P.center inner (sel (κ n))) ≤ dist (probe n) (P.center j (sel (κ n)))) :
      Tendsto (fun n ↦ stripMap (u (P.subsequence (sel (κ n)))).map (L (probe n)))
        atTop (𝓝 x) := by
    have hvF := original_root_plane_probe_avoids_exceptions Forest hNearest hRoot hBaseSel
      (B.width_pos k.1) (points k) (B.F k) (hSources k) (hF k) (hInner k)
      (τ ∘ κ) (hτ.comp hκ) hv hProbe hClosest
    let z := compactBoundaryPhysicalOffset top v
    have hzF : z ∉ B.signed_exception top k := by
      intro hz
      change z ∈ ((B.F k).map (compactBoundaryPhysicalOffsetEmbedding top)).filter
        (fun z ↦ z ∈ HP) at hz
      exact compact_boundary_physical_offset_not_mem top hvF (Finset.mem_filter.1 hz).1
    let ξ (n : ℕ) := compactBoundaryPhysicalOffset top
      ((probe n-P.center inner (sel (κ n)))/(B.width k.1 (τ (κ n)):ℂ))
    have hOffset : Continuous (compactBoundaryPhysicalOffset top) := by
      cases top
      · exact continuous_id
      · exact continuous_neg
    have hξ : Tendsto ξ atTop (𝓝 z) :=
      (hOffset.tendsto v).comp hProbe
    have hHP : ∀ᶠ n in atTop,ξ n ∈ HP := by
      filter_upwards [hStrip,hκ.tendsto_atTop.eventually hLiteral] with n hn he
      exact root_signed_probe_mem_halfplane top (B.width_pos k.1 (τ (κ n))) he hn
    have hzHP : z ∈ HP :=
      (isClosed_le continuous_const Complex.continuous_im).mem_of_tendsto hξ hHP
    have hWithin : Tendsto ξ atTop (𝓝[HP \ (B.signed_exception top k : Set ℂ)] z) :=
      tendsto_nhdsWithin_iff.2 ⟨hξ,hHP.and
        (hξ.eventually ((B.signed_exception top k).finite_toSet.isClosed.isOpen_compl.mem_nhds hzF))⟩
    have hUniform' : TendstoLocallyUniformlyOn
        (fun n z ↦ selectedBubbleWindowMap u (P.subsequence ∘ sel) (shift ∘ sel) (κ n)
          (boundarySourceAffine top q (planeRescale (c (κ n)) (B.width k.1 (τ (κ n))) z)))
        (fun _ ↦ Rmark.mark k.1) atTop (HP \ (B.signed_exception top k : Set ℂ)) := by
      intro U hU z hz
      obtain ⟨V,hV,hEvent⟩ := hUniform k U hU z hz
      exact ⟨V,hV,hκ.tendsto_atTop.eventually hEvent⟩
    have hLimit := hUniform'.tendsto_comp continuousWithinAt_const ⟨hzHP,hzF⟩ hWithin
    rw [hMarks k.1] at hLimit
    refine hLimit.congr' ?_
    filter_upwards [hκ.tendsto_atTop.eventually hBase] with n hn
    have hSource := root_signed_probe_source_eq top q (shift (sel (κ n)))
      (P.center inner (sel (κ n))) (c (κ n)) (probe n) (B.width k.1 (τ (κ n)))
      (B.width_pos k.1 (τ (κ n))).ne' hn
    simpa only [selectedBubbleWindowMap_eq,Function.comp_apply,ξ] using
      congrArg (stripMap (u (P.subsequence (sel (κ n)))).map) hSource
  have hVacant (κ : ℕ → ℕ) (hκ : StrictMono κ) (k : Fin B.m) (probe : ℕ → ℂ)
      (hStrip : ∀ᶠ n in atTop,probe n ∈ complexStrip)
      (hPos : ∀ᶠ n in atTop,0 < dist (probe n) (P.center inner (sel (κ n))))
      (hSmall : Tendsto (fun n ↦ B.width k.castSucc (τ (κ n))/
        dist (probe n) (P.center inner (sel (κ n)))) atTop (𝓝 0))
      (hLarge : Tendsto (fun n ↦ dist (probe n) (P.center inner (sel (κ n)))/
        B.width k.succ (τ (κ n))) atTop (𝓝 0)) :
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
      have hcR : (c (κ n)).im = 0 := compactSignedNeckCenter_real top q _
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
          (boundarySourceAffine top q (z n))) atTop (𝓝 x) := by
      refine tendsto_def.2 ?_
      intro V hV
      obtain ⟨A,_hA,b₀,hb₀,hImage⟩ := hControl k V (by rwa [hMarks k.succ])
      let b := b₀/2
      have hb : 0 < b := half_pos hb₀
      have hbb : b < b₀ := half_lt_self hb₀
      have hBelow : ∀ᶠ n in atTop,B.width k.castSucc (τ (κ n))*A ≤ d n := by
        have h0 : Tendsto (fun n ↦ (B.width k.castSucc (τ (κ n))/d n)*A) atTop (𝓝 0) := by
          simpa only [zero_mul] using hSmall.mul_const A
        filter_upwards [hPos,h0.eventually (Iio_mem_nhds zero_lt_one)] with n hn hRate
        rw [show (B.width k.castSucc (τ (κ n))/d n)*A =
          (B.width k.castSucc (τ (κ n))*A)/d n by ring] at hRate
        simpa only [one_mul] using ((div_lt_iff₀ hn).1 hRate).le
      have hAbove : ∀ᶠ n in atTop,d n ≤ B.width k.succ (τ (κ n))*b := by
        filter_upwards [hLarge.eventually (Iio_mem_nhds hb)] with n hn
        simpa only [mul_comm b] using ((div_lt_iff₀ (B.width_pos k.succ (τ (κ n)))).1 hn).le
      filter_upwards [hκ.tendsto_atTop.eventually (hImage A le_rfl b ⟨hb,hbb⟩),
        hHP,hBelow,hAbove] with n hn hz hLo hHi
      apply hn
      exact ⟨hz,by rwa [hNorm],by rwa [hNorm]⟩
    refine hLimit.congr' ?_
    filter_upwards [hκ.tendsto_atTop.eventually hBase] with n hn
    have hSource := root_signed_probe_source_eq top q (shift (sel (κ n)))
      (P.center inner (sel (κ n))) (c (κ n)) (probe n) 1 one_ne_zero hn
    simpa only [selectedBubbleWindowMap_eq,Function.comp_apply,z,ξ,
      Complex.ofReal_one,div_one] using
      congrArg (stripMap (u (P.subsequence (sel (κ n)))).map) hSource
  let distance (n : ℕ) := dist (probe n) (P.center inner (sel (ψ n)))
  apply tendsto_of_strict_refinement
  intro η hη
  obtain ⟨ν,hν,hCase⟩ := exists_strict_radial_probe_band_or_gap
    (fun i ↦ B.width i ∘ τ ∘ ψ ∘ η) (distance ∘ η)
    (fun i ↦ Eventually.of_forall fun n ↦ B.width_pos i (τ (ψ (η n))))
    (hη.tendsto_atTop.eventually hPositive)
    (hLow.comp hη.tendsto_atTop) (hHigh.comp hη.tendsto_atTop)
  rcases hCase with ⟨i,hi0,hiLast,hComparable⟩ | ⟨i,hSmall,hLarge⟩
  · let nextSel := η ∘ ν
    have hnextSel : StrictMono nextSel := hη.comp hν
    obtain ⟨χ,hχ,v,hv,hProbe⟩ := exists_strict_occupied_complex_probe_limit
      (probe ∘ nextSel) (P.center inner ∘ sel ∘ ψ ∘ nextSel) (B.width i ∘ τ ∘ ψ ∘ nextSel)
      (Eventually.of_forall fun n ↦ B.width_pos i (τ (ψ (nextSel n)))) hComparable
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

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedTelescope.boundary_nearest_probe_limit_of_endpoint_ratios' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedTelescope.boundary_nearest_probe_limit_of_endpoint_ratios
