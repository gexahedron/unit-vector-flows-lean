module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideReadoutSources
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalNearestProbeGeometry
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingOccupiedUniform
public import Mathlib.Topology.UniformSpace.UniformApproximation
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootMixedWideGeometry
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedSignedTests
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered
import all JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryActualSmallerProbe
import all JainFirst.StripCompactnessRescaling

/-! Original occupied probes in the mixed wide signed packet.

Above the actual clearance, the normalized projection drift is zero.
The retained physical old-chart alternatives and nearest comparison
against every direct child at the same parent mark exclude the actual
signed exception set. The same chosen readout supplies its locally
uniform value and parent mark for the literal original strip. -/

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

section Geometry

variable {E H M ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}
  {P : PhysicalAffinePacking u δ N} {roots : ι → NativeBubbleRootDatum form}

private theorem wide_nearest_probe_avoids_signed_exceptions
    {inner parent : Fin N} {ε ρ : ℕ → ℝ}
    (B : OriginalMovingRootOrderedBands P inner ε ρ)
    (hHierarchy : (¬ ∃ j,NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P inner j ∧
        ∃ C : ℝ, ∀ᶠ n in atTop,ρ n ≤ C*|P.scale j n|)
    (hSmall : Tendsto (fun n ↦ P.scale inner n/ε n) atTop (𝓝 0))
    (top : Bool)
    (forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows forest)
    {zParent : ℂ} (hParent : forest.parent inner = some (parent,zParent))
    (points : InteriorNeckMiddleIndex B.m → Fin N → Option ℂ)
    (hSources : ∀ i j, IntermediateLensOldChart (P.center inner ∘ B.select) (P.center j ∘ B.select)
      (B.width i.1) (P.scale j ∘ B.select) (P.attachment j) (points i j))
    (hF : ∀ i z, z ∈ B.F i ↔ z = 0 ∨ ∃ j, points i j = some z)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (k : SignedBoundaryNeckMiddleIndex B.m)
    {x : ℕ → ℂ} {v : ℂ} (hv : v ≠ 0)
    (hProbe : Tendsto (fun n ↦
      (x n-P.center inner (B.select (τ n)))/(B.width k.1 (τ n):ℂ)) atTop (𝓝 v))
    (hClosest : ∀ j, forest.parent j = some (parent,zParent) → ∀ᶠ n in atTop,
      dist (x n) (P.center inner (B.select (τ n))) ≤
        dist (x n) (P.center j (B.select (τ n)))) :
    compactBoundaryPhysicalOffset top v ∉ B.signed_exception top k := by
  classical
  intro hMem
  change compactBoundaryPhysicalOffset top v ∈
    ((B.F k).map (compactBoundaryPhysicalOffsetEmbedding top)).filter
      (fun z ↦ z ∈ HP) at hMem
  obtain ⟨w,hw,hEq⟩ := Finset.mem_map.1 (Finset.mem_filter.1 hMem).1
  have hwv : w = v := compact_boundary_physical_offset_injective top hEq
  have hRaw : v ∈ B.F k := hwv ▸ hw
  rcases (hF k v).1 hRaw with hZero | ⟨j,hj⟩
  · exact hv hZero
  have hInnerB : Tendsto (fun n ↦ P.scale inner (B.select n)/B.width k.1 n)
      atTop (𝓝 0) := by
    apply native_floor_dominates_signed_width (B.width_pos 0)
    · rw [B.first]
      exact hSmall.comp B.strict.tendsto_atTop
    · exact B.separated 0 k.1 (Fin.pos_iff_ne_zero.2 k.2.1)
  let P' := P.refineOriginal B.select B.strict
  have hHierarchy' :
      (¬ ∃ j,NativeAffineParent P'.center P'.scale P'.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P' inner j ∧
        ∃ C : ℝ, ∀ᶠ n in atTop,B.width (Fin.last B.m) n ≤ C*|P'.scale j n| := by
    rw [B.last]
    exact native_ghost_hierarchy_refineOriginal P B.strict inner hHierarchy
  obtain ⟨q,hq,hAt,hRate⟩ := (hNearest.nearest inner parent zParent hParent).1
  have hParentB : Tendsto (fun n ↦ B.width k.1 n/P.scale parent (B.select n))
      atTop (𝓝 0) :=
    native_ordered_ghost_ancestor_control_of_nearest_outer (P := P') inner
      B.width B.width_pos B.separated hHierarchy' k parent q hq
      (hAt.comp B.strict.tendsto_atTop) (hRate.comp B.strict.tendsto_atTop)
  have hRole := (hSources k j).refine hτ
  rw [hj] at hRole
  cases hRole with
  | intrusive _ hPoint hOldSmall =>
    exact hNearest.nearest_direct_child_probe_excludes_intrusive_lens_point
      hParent (B.strict.comp hτ) (fun n ↦ B.width_pos k.1 (τ n))
      (hInnerB.comp hτ.tendsto_atTop) (hParentB.comp hτ.tendsto_atTop)
      (points k) (fun j _ ↦ (hSources k j).refine hτ)
      hv hProbe hPoint hOldSmall hClosest

end Geometry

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

/-- A nonzero raw occupied probe nearest among all direct children at
the same actual mark converges to that parent value. The original clean
tests derive both local uniformity and every mark of the supplied readout;
the selected packet, widths, original clock and map remain unchanged. -/
theorem cylindrical_packed_mixed_wide_nearest_occupied_probe_limit
    {D : ContinuationData Ω} {lower upper : ChordInterval → Set Target}
    {i o : C(ChordInterval,Target)} {u : ℕ → ContinuationStrip D lower upper i o} {η : ℝ} {N : ℕ}
    (P : PhysicalAffinePacking u η N) (inner : Fin N) (s : ℕ → ℝ)
    (top : Bool) {q : R2} (hSide : q.2 = if top then 1 else 0)
    {d ρ : ℕ → ℝ}
    (hHierarchy : (¬ ∃ j,NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P inner j ∧
        ∃ C : ℝ, ∀ᶠ n in atTop,ρ n ≤ C*|P.scale j n|)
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
    {parent : Fin N} {zParent : ℂ} (hParent : forest.parent inner = some (parent,zParent))
    {y : Target}
    (Rmark : NativeSignedBoundaryOrderedMarkReadout (boundarySourceAffine top q)
      (selectedBubbleWindowMap u (P.subsequence ∘ (B.select ∘ τ)) (s ∘ (B.select ∘ τ)))
      (fun n ↦ compactSignedNeckCenter top q
        (P.center inner (B.select (τ n))-(s (B.select (τ n)):ℂ)))
      (fun i ↦ B.width i ∘ τ) K {v | (gauge.symm (q,v)).2 ∈ range jₑ}
      (P.map parent zParent) y (B.signed_exception top))
    (k : SignedBoundaryNeckMiddleIndex B.m)
    {x : ℕ → ℂ} {v : ℂ} (hv : v ≠ 0)
    (hStrip : ∀ᶠ n in atTop, x n ∈ complexStrip)
    (hProbe : Tendsto (fun n ↦
      (x n-P.center inner (B.select (τ n)))/(B.width k.1 (τ n):ℂ)) atTop (𝓝 v))
    (hClosest : ∀ j, forest.parent j = some (parent,zParent) → ∀ᶠ n in atTop,
      dist (x n) (P.center inner (B.select (τ n))) ≤
        dist (x n) (P.center j (B.select (τ n)))) :
    Tendsto (fun n ↦ stripMap (u (P.subsequence (B.select (τ n)))).map (L (x n)))
      atTop (𝓝 (P.map parent zParent)) := by
  let sel := B.select ∘ τ
  let c (n : ℕ) := compactSignedNeckCenter top q (P.center inner (sel n)-(s (sel n):ℂ))
  let Dk (n : ℕ) := B.width k.1 (τ n)
  let proj (n : ℕ) := originalMovingRootProjectedCentre top q s (P.center inner) (sel n)
  let z : ℂ := compactBoundaryPhysicalOffset top v
  let ξ (n : ℕ) := compactBoundaryPhysicalOffset top ((x n-proj n)/(Dk n:ℂ))
  have hSel : StrictMono sel := B.strict.comp hτ
  have hDk (n : ℕ) : 0 < Dk n := B.width_pos k.1 (τ n)
  have hc₀ : Tendsto c atTop (𝓝 0) := (compactSignedNeckCenter_tendsto top hc).comp hSel.tendsto_atTop
  have hcR (n : ℕ) : (c n).im = 0 := compactSignedNeckCenter_real top q _
  obtain ⟨hOcc,hGap⟩ := B.packed_mixed_wide_boundary_compact_tests_of_mass_exclusion
    hHierarchy top q hSide s hd hClear hSmall hMass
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
  have hZF : z ∉ B.signed_exception top k :=
    wide_nearest_probe_avoids_signed_exceptions B hHierarchy hSmall top
      forest hNearest hParent points hSources hF τ hτ k hv hProbe hClosest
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
  have hPhysicalProbe : Tendsto (fun n ↦ (x n-proj n)/(Dk n:ℂ)) atTop (𝓝 v) := by
    have hh := hProbe.sub hDrift
    rw [sub_zero] at hh
    refine hh.congr fun n ↦ ?_
    change (x n-P.center inner (sel n))/(Dk n:ℂ)-
      (proj n-P.center inner (sel n))/(Dk n:ℂ) = _
    rw [← sub_div]
    congr 1
    abel
  have hOffset : Continuous (compactBoundaryPhysicalOffset top) := by
    cases top
    · exact continuous_id
    · exact continuous_neg
  have hξ : Tendsto ξ atTop (𝓝 z) := (hOffset.tendsto v).comp hPhysicalProbe
  have hProjEdge (n : ℕ) : (proj n).im = if top then 1 else 0 := by
    change (LInv (boundarySourceAffine top q (c n))+(s (sel n):ℂ)).im = _
    rw [Complex.add_im,Complex.ofReal_im,add_zero]
    change (boundarySourceAffine top q (c n)).2 = _
    rw [boundarySourceAffine_trace top q (hcR n),hSide]
  have hξHP : ∀ᶠ n in atTop, ξ n ∈ HP := by
    filter_upwards [hStrip] with n hx
    have hxI : (x n).im ∈ Icc (0:ℝ) 1 := hx
    change 0 ≤ (compactBoundaryPhysicalOffset top ((x n-proj n)/(Dk n:ℂ))).im
    cases top
    · change 0 ≤ ((x n-proj n)/(Dk n:ℂ)).im
      simp only [Complex.div_ofReal_im,Complex.sub_im,hProjEdge,
        Bool.false_eq_true,ite_false,sub_zero]
      exact div_nonneg hxI.1 (hDk n).le
    · change 0 ≤ (-((x n-proj n)/(Dk n:ℂ))).im
      simp only [Complex.neg_im,Complex.div_ofReal_im,Complex.sub_im,hProjEdge,
        ite_true,← neg_div,neg_sub]
      exact div_nonneg (sub_nonneg.2 hxI.2) (hDk n).le
  have hzHP : z ∈ HP :=
    (isClosed_le continuous_const Complex.continuous_im).mem_of_tendsto hξ hξHP
  have hξNot : ∀ᶠ n in atTop, ξ n ∉ (B.signed_exception top k : Set ℂ) :=
    hξ.eventually ((B.signed_exception top k).finite_toSet.isClosed.isOpen_compl.mem_nhds hZF)
  have hWithin : Tendsto ξ atTop (𝓝[HP \ (B.signed_exception top k : Set ℂ)] z) :=
    tendsto_nhdsWithin_iff.2 ⟨hξ,hξHP.and hξNot⟩
  have hLimit := (hUniform k).tendsto_comp continuousWithinAt_const ⟨hzHP,hZF⟩ hWithin
  have hRecover (n : ℕ) :
      planeRescale (proj n) (Dk n) (compactBoundaryPhysicalOffset top (ξ n)) = x n := by
    change proj n + Dk n • compactBoundaryPhysicalOffset top
      (compactBoundaryPhysicalOffset top ((x n-proj n)/(Dk n:ℂ))) = x n
    rw [compact_boundary_physical_offset_involutive top,Complex.real_smul,
      mul_comm (Dk n:ℂ),div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (hDk n).ne')]
    abel
  have hValue (n : ℕ) :
      selectedBubbleWindowMap u (P.subsequence ∘ sel) (s ∘ sel) n
        (boundarySourceAffine top q (planeRescale (c n) (Dk n) (ξ n))) =
      stripMap (u (P.subsequence (sel n))).map (L (x n)) := by
    have hBase : (s (sel n):ℂ)+LInv (boundarySourceAffine top q (c n)) = proj n :=
      add_comm _ _
    have hSource := compact_boundary_comparable_signed_source top q (c n) (Dk n) (s (sel n)) (ξ n)
    rw [hBase,compact_boundary_signed_offset_affine,hRecover n] at hSource
    simpa only [selectedBubbleWindowMap_eq,Function.comp_apply] using
      congrArg (stripMap (u (P.subsequence (sel n))).map) hSource.symm
  rw [hMarks k.1] at hLimit
  exact hLimit.congr hValue

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_packed_mixed_wide_nearest_occupied_probe_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_packed_mixed_wide_nearest_occupied_probe_limit
