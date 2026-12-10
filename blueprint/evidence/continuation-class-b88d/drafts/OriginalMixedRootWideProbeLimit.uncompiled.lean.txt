module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootWideReadout
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootClearanceProbeLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingOccupiedUniform
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideJunctionProbe
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingVacantWholeMark
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered
import all JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryActualSmallerProbe
import all JainFirst.StripCompactnessRescaling

/-! Original mixed-root wide probes on one retained readout. Genuine
root ancestry and nearest comparison against all original roots control
occupied widths. Whole-annulus localization controls vacant gaps after
the actual projection drift is shown negligible. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction StripCompactness ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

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

/-- A nonzero raw occupied probe nearest among all genuine roots uses
the same original signed readout; the projection drift is proved zero
only at widths strictly above actual clearance. -/
theorem cylindrical_mixed_root_wide_nearest_occupied_probe_limit
    {D : ContinuationData Ω} {lower upper : ChordInterval → Set Target}
    {i o : C(ChordInterval,Target)} {u : ℕ → ContinuationStrip D lower upper i o} {η : ℝ} {N : ℕ}
    (P : PhysicalAffinePacking u η N) (inner : Fin N) (s : ℕ → ℝ)
    (top : Bool) {q : R2} (hSide : q.2 = if top then 1 else 0)
    {d ρ : ℕ → ℝ}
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
    (hRoot : forest.parent inner = none)
    {xRoot y : Target}
    (Rmark : NativeSignedBoundaryOrderedMarkReadout (boundarySourceAffine top q)
      (selectedBubbleWindowMap u (P.subsequence ∘ (B.select ∘ τ)) (s ∘ (B.select ∘ τ)))
      (fun n ↦ compactSignedNeckCenter top q
        (P.center inner (B.select (τ n))-(s (B.select (τ n)):ℂ)))
      (fun i ↦ B.width i ∘ τ) K {v | (gauge.symm (q,v)).2 ∈ range jₑ}
      xRoot y (B.signed_exception top))
    (k : SignedBoundaryNeckMiddleIndex B.m)
    {x : ℕ → ℂ} {v : ℂ} (hv : v ≠ 0)
    (hStrip : ∀ᶠ n in atTop, x n ∈ complexStrip)
    (hProbe : Tendsto (fun n ↦
      (x n-P.center inner (B.select (τ n)))/(B.width k.1 (τ n):ℂ)) atTop (𝓝 v))
    (hClosest : ∀ j, forest.parent j = none → ∀ᶠ n in atTop,
      dist (x n) (P.center inner (B.select (τ n))) ≤
        dist (x n) (P.center j (B.select (τ n)))) :
    Tendsto (fun n ↦ stripMap (u (P.subsequence (B.select (τ n)))).map (L (x n)))
      atTop (𝓝 xRoot) := by
  classical
  let sel := B.select ∘ τ
  let c (n : ℕ) := compactSignedNeckCenter top q (P.center inner (sel n)-(s (sel n):ℂ))
  let Dk (n : ℕ) := B.width k.1 (τ n)
  let proj (n : ℕ) := originalMovingRootProjectedCentre top q s (P.center inner) (sel n)
  have hSel : StrictMono sel := B.strict.comp hτ
  have hDk (n : ℕ) : 0 < Dk n := B.width_pos k.1 (τ n)
  have hc₀ : Tendsto c atTop (𝓝 0) := (compactSignedNeckCenter_tendsto top hc).comp hSel.tendsto_atTop
  have hcR (n : ℕ) : (c n).im = 0 := compactSignedNeckCenter_real top q _
  obtain ⟨hOcc,hGap⟩ := B.mixed_wide_boundary_compact_tests_of_mass_exclusion
    (hNearest.no_ancestor inner hRoot) top q hSide s hd hClear hSmall hMass
  have hData' := hData.refineOriginalForPackedPlane hSel
  have hUniform := cylindrical_selected_ordered_ghosts_locally_uniform
    u (P.subsequence ∘ sel) (s ∘ sel) D' gauge hFirst hLag hClosed top hSide hK
    (fun n ↦ hConf (sel n)) hData' (hSel.tendsto_atTop.eventually hTrace)
    hc₀ hcR (fun i ↦ B.width i ∘ τ) (fun i n ↦ B.width_pos i (τ n))
    (fun i ↦ (B.width_zero i).comp hτ.tendsto_atTop) (B.signed_exception top) Rmark
    (fun i T hT hTF ↦ (hOcc i T hT hTF).comp hτ.tendsto_atTop)
  have hMarks := cylindrical_selected_boundary_readout_all_marks_of_zero_clean_rings
    u (P.subsequence ∘ sel) (s ∘ sel) D' gauge hFirst hHoriz hVert hLag hClosed top hSide hK
    (fun n ↦ hConf (sel n)) hData' (hSel.tendsto_atTop.eventually hTrace)
    hc₀ hcR (fun i ↦ B.width i ∘ τ) (fun i n ↦ B.width_pos i (τ n))
    (fun i ↦ (B.width_zero i).comp hτ.tendsto_atTop)
    (fun i j hij ↦ (B.separated i j hij).comp hτ.tendsto_atTop) (B.signed_exception top) Rmark
    (fun i ψ d' hψ hd' hd'₀ hLo hHi ↦
      hGap i (τ ∘ ψ) d' (hτ.comp hψ) hd' hd'₀ hLo hHi)
  have hFloor : Tendsto (fun n ↦ d (sel n)/Dk n) atTop (𝓝 0) := by
    have hh := (B.separated 0 k.1 (Fin.pos_iff_ne_zero.2 k.2.1)).comp hτ.tendsto_atTop
    rw [B.first] at hh
    exact hh
  have hDrift : Tendsto (fun n ↦ (proj n-P.center inner (sel n))/(Dk n:ℂ))
      atTop (𝓝 (0:ℂ)) := by
    have hh := original_moving_root_projected_centre_drift top q hSide
      (s ∘ sel) (P.center inner ∘ sel) (fun n ↦ hd (sel n))
      (hSel.tendsto_atTop.eventually hClear) hFloor
    simpa only [proj,originalMovingRootProjectedCentre,Function.comp_apply,
      Complex.ofReal_zero,mul_zero] using hh
  have hInnerSel : Tendsto (fun n ↦ P.scale inner (sel n)/Dk n) atTop (𝓝 0) := by
    have h := (hSmall.comp hSel.tendsto_atTop).mul hFloor
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    change (P.scale inner (sel n)/d (sel n))*(d (sel n)/Dk n) =
      P.scale inner (sel n)/Dk n
    field_simp [(hd (sel n)).ne']
  have hSigned (z : ℂ) : z ∈ B.signed_exception top k ↔
      z ∈ HP ∧ compactBoundaryPhysicalOffset top z+(0:ℂ) ∈ B.F k := by
    change z ∈ ((B.F k).map (compactBoundaryPhysicalOffsetEmbedding top)).filter
      (fun w ↦ w ∈ HP) ↔ _
    constructor
    · intro hz
      obtain ⟨hMap,hHP⟩ := Finset.mem_filter.1 hz
      obtain ⟨w,hw,hEq⟩ := Finset.mem_map.1 hMap
      have hBack : compactBoundaryPhysicalOffset top z = w := by
        change compactBoundaryPhysicalOffset top w = z at hEq
        rw [← hEq,compact_boundary_physical_offset_involutive top]
      exact ⟨hHP,by simpa only [add_zero,hBack] using hw⟩
    · rintro ⟨hz,hRaw⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_map.2
        ⟨compactBoundaryPhysicalOffset top z,by simpa only [add_zero] using hRaw,
          compact_boundary_physical_offset_involutive top z⟩,hz⟩
  have hUniformK := hUniform k
  rw [hMarks k.1] at hUniformK
  exact original_mixed_root_projected_nearest_probe_limit P inner forest hNearest hRoot
    sel hSel s top hSide Dk hDk hInnerSel 0 hDrift
    (points k) (B.F k) (B.signed_exception top k)
    (fun j ↦ (hSources k j).refine hτ) (hF k) hSigned
    xRoot hUniformK id strictMono_id hv hStrip hProbe hClosest

/-- A vacant probe above clearance is controlled by the same readout's
whole half-annulus estimate, using the original no-ancestor branch. -/
theorem cylindrical_mixed_root_wide_vacant_probe_limit
    {D : ContinuationData Ω} {lower upper : ChordInterval → Set Target}
    {i o : C(ChordInterval,Target)} {u : ℕ → ContinuationStrip D lower upper i o} {η : ℝ} {N : ℕ}
    (P : PhysicalAffinePacking u η N) (inner : Fin N) (s : ℕ → ℝ)
    (top : Bool) {q : R2} (hSide : q.2 = if top then 1 else 0)
    {d ρ : ℕ → ℝ}
    (hRoot : ¬∃ j,NativeAffineParent P.center P.scale P.attachment inner j)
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
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {xRoot y : Target}
    (Rmark : NativeSignedBoundaryOrderedMarkReadout (boundarySourceAffine top q)
      (selectedBubbleWindowMap u (P.subsequence ∘ (B.select ∘ τ)) (s ∘ (B.select ∘ τ)))
      (fun n ↦ compactSignedNeckCenter top q
        (P.center inner (B.select (τ n))-(s (B.select (τ n)):ℂ)))
      (fun i ↦ B.width i ∘ τ) K {v | (gauge.symm (q,v)).2 ∈ range jₑ}
      xRoot y (B.signed_exception top))
    (k : Fin B.m) (x : ℕ → ℂ)
    (hStrip : ∀ᶠ n in atTop, x n ∈ complexStrip)
    (hPos : ∀ᶠ n in atTop,0 < dist (x n) (P.center inner (B.select (τ n))))
    (hLow : Tendsto (fun n ↦ B.width k.castSucc (τ n)/
      dist (x n) (P.center inner (B.select (τ n)))) atTop (𝓝 0))
    (hHigh : Tendsto (fun n ↦ dist (x n) (P.center inner (B.select (τ n)))/
      B.width k.succ (τ n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ stripMap (u (P.subsequence (B.select (τ n)))).map (L (x n)))
      atTop (𝓝 xRoot) := by
  let sel := B.select ∘ τ
  let c (n : ℕ) := compactSignedNeckCenter top q (P.center inner (sel n)-(s (sel n):ℂ))
  let proj (n : ℕ) := originalMovingRootProjectedCentre top q s (P.center inner) (sel n)
  let r (n : ℕ) := dist (x n) (P.center inner (sel n))
  let ξ (n : ℕ) := compactBoundaryPhysicalOffset top (x n-proj n)
  let z (n : ℕ) := planeRescale (c n) 1 (ξ n)
  have hSel : StrictMono sel := B.strict.comp hτ
  have hc₀ : Tendsto c atTop (𝓝 0) := (compactSignedNeckCenter_tendsto top hc).comp hSel.tendsto_atTop
  have hcR (n : ℕ) : (c n).im = 0 := compactSignedNeckCenter_real top q _
  obtain ⟨_hOcc,hGap⟩ := B.mixed_wide_boundary_compact_tests_of_mass_exclusion
    hRoot top q hSide s hd hClear hSmall hMass
  have hData' := hData.refineOriginalForPackedPlane hSel
  have hControl := cylindrical_selected_ordered_vacant_half_annuli_whole_mark
    u (P.subsequence ∘ sel) (s ∘ sel) D' gauge hFirst hLag hClosed top hSide hK
    (fun n ↦ hConf (sel n)) hData' (hSel.tendsto_atTop.eventually hTrace)
    hc₀ hcR (fun i ↦ B.width i ∘ τ) (fun i n ↦ B.width_pos i (τ n))
    (fun i ↦ (B.width_zero i).comp hτ.tendsto_atTop)
    (fun i j hij ↦ (B.separated i j hij).comp hτ.tendsto_atTop)
    (B.signed_exception top) Rmark
    (fun i ψ d' hψ hd' hd'₀ hLo hHi ↦
      hGap i (τ ∘ ψ) d' (hτ.comp hψ) hd' hd'₀ hLo hHi)
  have hMarks := cylindrical_selected_boundary_readout_all_marks_of_zero_clean_rings
    u (P.subsequence ∘ sel) (s ∘ sel) D' gauge hFirst hHoriz hVert hLag hClosed top hSide hK
    (fun n ↦ hConf (sel n)) hData' (hSel.tendsto_atTop.eventually hTrace)
    hc₀ hcR (fun i ↦ B.width i ∘ τ) (fun i n ↦ B.width_pos i (τ n))
    (fun i ↦ (B.width_zero i).comp hτ.tendsto_atTop)
    (fun i j hij ↦ (B.separated i j hij).comp hτ.tendsto_atTop) (B.signed_exception top) Rmark
    (fun i ψ d' hψ hd' hd'₀ hLo hHi ↦
      hGap i (τ ∘ ψ) d' (hτ.comp hψ) hd' hd'₀ hLo hHi)
  have hFloor : Tendsto (fun n ↦ d (sel n)/r n) atTop (𝓝 0) := by
    have hh : Tendsto (fun n ↦ B.width 0 (τ n)/r n) atTop (𝓝 0) := by
      by_cases hk : k.castSucc = 0
      · rw [← hk]
        exact hLow
      · have hBelow := (B.separated 0 k.castSucc (Fin.pos_iff_ne_zero.2 hk)).comp hτ.tendsto_atTop
        have h := hBelow.mul hLow
        rw [mul_zero] at h
        refine h.congr' ?_
        filter_upwards [hPos] with n hn
        change (B.width 0 (τ n)/B.width k.castSucc (τ n))*
          (B.width k.castSucc (τ n)/r n) = B.width 0 (τ n)/r n
        field_simp [(B.width_pos k.castSucc (τ n)).ne',hn.ne']
    rw [B.first] at hh
    exact hh
  have hDrift : Tendsto (fun n ↦ (proj n-P.center inner (sel n))/(r n:ℂ))
      atTop (𝓝 (0:ℂ)) := by
    have hh := original_moving_root_projected_centre_drift top q hSide
      (s ∘ sel) (P.center inner ∘ sel) (fun n ↦ hd (sel n))
      (hSel.tendsto_atTop.eventually hClear) hFloor
    simpa only [proj,originalMovingRootProjectedCentre,Function.comp_apply,
      Complex.ofReal_zero,mul_zero] using hh
  have hDeltaRate : Tendsto (fun n ↦ dist (proj n) (P.center inner (sel n))/r n)
      atTop (𝓝 0) := by
    have hAbs (n : ℕ) : |r n| = r n := abs_of_nonneg dist_nonneg
    simpa only [norm_zero,norm_div,Complex.norm_real,Real.norm_eq_abs,
      hAbs,dist_eq_norm] using hDrift.norm
  have hDelta : ∀ᶠ n in atTop,dist (proj n) (P.center inner (sel n)) < r n/2 := by
    filter_upwards [hPos,hDeltaRate.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
      with n hn hRate
    change 0 < r n at hn
    have hh := (div_lt_iff₀ hn).1 hRate
    nlinarith
  have hBounds : ∀ᶠ n in atTop,
      r n/2 ≤ dist (x n) (proj n) ∧ dist (x n) (proj n) ≤ (3/2)*r n := by
    filter_upwards [hDelta] with n hn
    have h₁ := dist_triangle (x n) (proj n) (P.center inner (sel n))
    have h₂ := dist_triangle (x n) (P.center inner (sel n)) (proj n)
    rw [dist_comm (P.center inner (sel n)) (proj n)] at h₂
    change r n ≤ dist (x n) (proj n)+dist (proj n) (P.center inner (sel n)) at h₁
    change dist (x n) (proj n) ≤ r n+dist (proj n) (P.center inner (sel n)) at h₂
    constructor <;> linarith
  have hProjEdge (n : ℕ) : (proj n).im = if top then 1 else 0 := by
    change (LInv (boundarySourceAffine top q (c n))+(s (sel n):ℂ)).im = _
    rw [Complex.add_im,Complex.ofReal_im,add_zero]
    change (boundarySourceAffine top q (c n)).2 = _
    rw [boundarySourceAffine_trace top q (hcR n),hSide]
  have hHP : ∀ᶠ n in atTop,z n ∈ HP := by
    filter_upwards [hStrip] with n hx
    have hxI : (x n).im ∈ Icc (0:ℝ) 1 := hx
    cases top
    · change 0 ≤ (c n+1 • (x n-proj n)).im
      simpa only [one_smul,Complex.add_im,hcR,Complex.sub_im,
        hProjEdge,Bool.false_eq_true,ite_false,sub_zero,zero_add] using hxI.1
    · change 0 ≤ (c n+1 • (-(x n-proj n))).im
      simp only [one_smul,Complex.add_im,hcR,Complex.neg_im,Complex.sub_im,hProjEdge,ite_true,zero_add]
      linarith [hxI.2]
  have hNorm (n : ℕ) : ‖z n-c n‖ = dist (x n) (proj n) := by
    change ‖(c n+1 • compactBoundaryPhysicalOffset top (x n-proj n))-c n‖ =
      dist (x n) (proj n)
    rw [add_sub_cancel_left,one_smul]
    cases top
    · change ‖x n-proj n‖ = dist (x n) (proj n)
      exact (dist_eq_norm _ _).symm
    · change ‖-(x n-proj n)‖ = dist (x n) (proj n)
      rw [norm_neg,dist_eq_norm]
  have hLimit : Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ sel) (s ∘ sel) n
      (boundarySourceAffine top q (z n))) atTop (𝓝 xRoot) := by
    refine tendsto_def.2 ?_
    intro V hV
    obtain ⟨A,_hA,b₀,hb₀,hImage⟩ := hControl k V (by rwa [hMarks k.succ])
    let b := b₀/2
    have hb : 0 < b := half_pos hb₀
    have hbb : b < b₀ := half_lt_self hb₀
    have hBelow : ∀ᶠ n in atTop,B.width k.castSucc (τ n)*A ≤ r n/2 := by
      have h0 : Tendsto (fun n ↦ (B.width k.castSucc (τ n)/r n)*(2*A))
          atTop (𝓝 0) := by
        simpa only [zero_mul,r,sel,Function.comp_apply] using hLow.mul_const (2*A)
      filter_upwards [hPos,h0.eventually (Iio_mem_nhds zero_lt_one)] with n hn hRate
      change 0 < r n at hn
      rw [show (B.width k.castSucc (τ n)/r n)*(2*A) =
        (2*(B.width k.castSucc (τ n)*A))/r n by ring] at hRate
      have hh := (div_lt_iff₀ hn).1 hRate
      nlinarith
    have hAbove : ∀ᶠ n in atTop,(3/2)*r n ≤ B.width k.succ (τ n)*b := by
      have h0 : Tendsto (fun n ↦ (3/2)*(r n/B.width k.succ (τ n))) atTop (𝓝 0) := by
        simpa only [mul_zero,r,sel,Function.comp_apply] using hHigh.const_mul (3/2)
      filter_upwards [h0.eventually (Iio_mem_nhds hb)] with n hn
      rw [show (3/2)*(r n/B.width k.succ (τ n)) =
        ((3/2)*r n)/B.width k.succ (τ n) by ring] at hn
      simpa only [mul_comm b] using ((div_lt_iff₀ (B.width_pos k.succ (τ n))).1 hn).le
    filter_upwards [hImage A le_rfl b ⟨hb,hbb⟩,hHP,hBelow,hAbove,hBounds]
      with n hn hz hLo hHi hRadial
    apply hn
    refine ⟨hz,?_,?_⟩
    · rw [hNorm]
      exact hLo.trans hRadial.1
    · rw [hNorm]
      exact hRadial.2.trans hHi
  have hRecover (n : ℕ) :
      planeRescale (proj n) 1 (compactBoundaryPhysicalOffset top (ξ n)) = x n := by
    change proj n+1 • compactBoundaryPhysicalOffset top
      (compactBoundaryPhysicalOffset top (x n-proj n)) = x n
    rw [compact_boundary_physical_offset_involutive top,one_smul]
    abel
  have hValue (n : ℕ) :
      selectedBubbleWindowMap u (P.subsequence ∘ sel) (s ∘ sel) n
        (boundarySourceAffine top q (z n)) =
      stripMap (u (P.subsequence (sel n))).map (L (x n)) := by
    have hBase : (s (sel n):ℂ)+LInv (boundarySourceAffine top q (c n)) = proj n :=
      add_comm _ _
    have hSource := compact_boundary_comparable_signed_source top q (c n) 1 (s (sel n)) (ξ n)
    rw [hBase,compact_boundary_signed_offset_affine,hRecover n] at hSource
    simpa only [selectedBubbleWindowMap_eq,Function.comp_apply] using
      congrArg (stripMap (u (P.subsequence (sel n))).map) hSource.symm
  exact hLimit.congr hValue


/-- Resolve all occupied and vacant regimes between the retained wide
endpoints without changing the chosen root, packet, or readout. -/
theorem cylindrical_mixed_root_wide_nearest_probe_limit_of_endpoint_ratios
    {D : ContinuationData Ω} {lower upper : ChordInterval → Set Target}
    {i o : C(ChordInterval,Target)} {u : ℕ → ContinuationStrip D lower upper i o} {η : ℝ} {N : ℕ}
    (P : PhysicalAffinePacking u η N) (inner : Fin N) (s : ℕ → ℝ)
    (top : Bool) {q : R2} (hSide : q.2 = if top then 1 else 0)
    {d ρ : ℕ → ℝ}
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
    (hRoot : forest.parent inner = none)
    {xRoot y : Target}
    (Rmark : NativeSignedBoundaryOrderedMarkReadout (boundarySourceAffine top q)
      (selectedBubbleWindowMap u (P.subsequence ∘ (B.select ∘ τ)) (s ∘ (B.select ∘ τ)))
      (fun n ↦ compactSignedNeckCenter top q
        (P.center inner (B.select (τ n))-(s (B.select (τ n)):ℂ)))
      (fun i ↦ B.width i ∘ τ) K {v | (gauge.symm (q,v)).2 ∈ range jₑ}
      xRoot y (B.signed_exception top))
    (x : ℕ → ℂ)
    (hStrip : ∀ᶠ n in atTop, x n ∈ complexStrip)
    (hPos : ∀ᶠ n in atTop,0 < dist (x n) (P.center inner (B.select (τ n))))
    (hLow : RadialBelow (B.width 0 ∘ τ)
      (fun n ↦ dist (x n) (P.center inner (B.select (τ n)))))
    (hHigh : RadialBelow (fun n ↦ dist (x n) (P.center inner (B.select (τ n))))
      (B.width (Fin.last B.m) ∘ τ))
    (hClosest : ∀ j, forest.parent j = none → ∀ᶠ n in atTop,
      dist (x n) (P.center inner (B.select (τ n))) ≤
        dist (x n) (P.center j (B.select (τ n)))) :
    Tendsto (fun n ↦ stripMap (u (P.subsequence (B.select (τ n)))).map (L (x n)))
      atTop (𝓝 xRoot) := by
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
    let nextSel := σ ∘ χ
    have hnextSel : StrictMono nextSel := hσ.comp hχ
    have hLimit := cylindrical_mixed_root_wide_nearest_occupied_probe_limit
      P inner s top hSide hd hClear hSmall hc D' gauge hFirst hHoriz hVert
      hLag hClosed hK hConf hData hTrace hMass B points hSources hF
      (τ ∘ nextSel) (hτ.comp hnextSel) forest hNearest hRoot
      (refine_signed_readout Rmark hnextSel) ⟨j,hj0,hjm⟩ hv
      (hnextSel.tendsto_atTop.eventually hStrip) hProbe
      (fun k hk ↦ hnextSel.tendsto_atTop.eventually (hClosest k hk))
    exact ⟨ν ∘ χ,hν.comp hχ,hLimit⟩
  · let nextSel := ψ ∘ ν
    have hnextSel : StrictMono nextSel := hψ.comp hν
    have hLimit := cylindrical_mixed_root_wide_vacant_probe_limit
      P inner s top hSide (hNearest.no_ancestor inner hRoot) hd hClear hSmall hc D' gauge hFirst hHoriz hVert
      hLag hClosed hK hConf hData hTrace hMass B
      (τ ∘ nextSel) (hτ.comp hnextSel) (refine_signed_readout Rmark hnextSel) j (x ∘ nextSel)
      (hnextSel.tendsto_atTop.eventually hStrip) (hnextSel.tendsto_atTop.eventually hPos)
      hBelow hAbove
    exact ⟨ν,hν,hLimit⟩

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_root_wide_nearest_occupied_probe_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_root_wide_nearest_occupied_probe_limit

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_root_wide_vacant_probe_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_root_wide_vacant_probe_limit

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_root_wide_nearest_probe_limit_of_endpoint_ratios' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_root_wide_nearest_probe_limit_of_endpoint_ratios
