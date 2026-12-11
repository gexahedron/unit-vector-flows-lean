module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalNearestProbeGeometry
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootProbeRefinement
public import Mathlib.Topology.UniformSpace.UniformApproximation
import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOriginalRootOccupiedSignedFences
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootProjection
import all JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryActualSmallerProbe

/-! Actual mixed-parent probes from the true old physical source sets.
The nearest comparison covers every direct child at the same original
parent site. Both clearance and wider projected widths are allowed;
no artificial origin is inserted into the supplied readout exceptions. -/

@[expose] public noncomputable section
open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles
open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

local notation "R2" => (ℝ × ℝ)
local notation "HP" => boundaryHalfPlane
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => (Complex.equivRealProdCLM.symm : R2 →L[ℝ] ℂ)

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

/-- Use the exact finite normalized projection drift. This also applies
to occupied widths above clearance, where the actual drift tends to zero. -/
theorem original_mixed_parent_projected_true_sources_probe_limit
    (P : PhysicalAffinePacking u δ N) (inner parent : Fin N)
    {ρTree : Type} {roots : ρTree → NativeBubbleRootDatum form}
    (forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows forest)
    {site : ℂ} (hParent : forest.parent inner = some (parent,site))
    (sel : ℕ → ℕ) (hSel : StrictMono sel) (shift : ℕ → ℝ)
    {q : R2} (top : Bool) (hq : q.2 = if top then 1 else 0)
    (width : ℕ → ℝ) (hWidth : ∀ n,0 < width n)
    (hInner : Tendsto (fun n ↦ P.scale inner (sel n)/width n) atTop (𝓝 0))
    (hOuter : Tendsto (fun n ↦ width n/P.scale parent (sel n)) atTop (𝓝 0))
    (ell : ℂ)
    (hDrift : Tendsto (fun n ↦
      (originalMovingRootProjectedCentre top q shift (P.center inner) (sel n)-
        P.center inner (sel n))/(width n:ℂ)) atTop (𝓝 ell))
    (points : Fin N → Option ℂ) (F₀ F : Finset ℂ)
    (hSources : ∀ j,IntermediateLensOldChart (P.center inner ∘ sel) (P.center j ∘ sel)
      width (P.scale j ∘ sel) (P.attachment j) (points j))
    (hPhysical : ∀ z,z ∈ F₀ ↔ ∃ j,points j = some z)
    (hSigned : ∀ z,z ∈ F ↔
      compactBoundaryPhysicalOffset top z+ell ∈ F₀)
    (xParent : M)
    (hUniform : TendstoLocallyUniformlyOn
      (fun n z ↦ selectedBubbleWindowMap u (P.subsequence ∘ sel) (shift ∘ sel) n
        (boundarySourceAffine top q
          (planeRescale (compactSignedNeckCenter top q (P.center inner (sel n)-(shift (sel n):ℂ)))
            (width n) z))) (fun _ ↦ xParent) atTop (HP \ (F : Set ℂ)))
    (τ : ℕ → ℕ) (hτ : StrictMono τ) {x : ℕ → ℂ} {v : ℂ} (hv : v ≠ 0)
    (hStrip : ∀ᶠ n in atTop,L (x n) ∈ Floer.closedStrip)
    (hProbe : Tendsto (fun n ↦ (x n-P.center inner (sel (τ n)))/(width (τ n):ℂ))
      atTop (𝓝 v))
    (hClosest : ∀ j,forest.parent j = some (parent,site) → ∀ᶠ n in atTop,
      dist (x n) (P.center inner (sel (τ n))) ≤
        dist (x n) (P.center j (sel (τ n)))) :
    Tendsto (fun n ↦ stripMap (u (P.subsequence (sel (τ n)))).map (L (x n)))
      atTop (𝓝 xParent) := by
  let clock := sel ∘ τ
  let d (n : ℕ) := width (τ n)
  let c (n : ℕ) := compactSignedNeckCenter top q
    (P.center inner (clock n)-(shift (clock n):ℂ))
  let proj (n : ℕ) := originalMovingRootProjectedCentre top q shift (P.center inner) (clock n)
  let z : ℂ := compactBoundaryPhysicalOffset top (v-ell)
  let ξ (n : ℕ) := compactBoundaryPhysicalOffset top ((x n-proj n)/(d n:ℂ))
  have hClock : StrictMono clock := hSel.comp hτ
  have hd (n : ℕ) : 0 < d n := hWidth (τ n)
  have hDrift' : Tendsto (fun n ↦ (proj n-P.center inner (clock n))/(d n:ℂ))
      atTop (𝓝 ell) := hDrift.comp hτ.tendsto_atTop
  have hPhysicalProbe : Tendsto (fun n ↦ (x n-proj n)/(d n:ℂ))
      atTop (𝓝 (v-ell)) := by
    refine (hProbe.sub hDrift').congr fun n ↦ ?_
    change (x n-P.center inner (clock n))/(d n:ℂ)-
      (proj n-P.center inner (clock n))/(d n:ℂ) = _
    rw [← sub_div]
    congr 1
    abel
  have hOffset : Continuous (compactBoundaryPhysicalOffset top) := by
    cases top
    · exact continuous_id
    · exact continuous_neg
  have hξ : Tendsto ξ atTop (𝓝 z) :=
    (hOffset.tendsto (v-ell)).comp hPhysicalProbe
  have hZF : z ∉ F := by
    intro hMem
    have hRaw := (hSigned z).1 hMem
    have hBack : compactBoundaryPhysicalOffset top z+ell = v := by
      dsimp only [z]
      rw [compact_boundary_physical_offset_involutive top,sub_add_cancel]
    change compactBoundaryPhysicalOffset top z+ell ∈ F₀ at hRaw
    rw [hBack] at hRaw
    obtain ⟨j,hj⟩ := (hPhysical v).1 hRaw
    have hRole := (hSources j).refine hτ
    rw [hj] at hRole
    cases hRole with
    | intrusive _ hPoint hSmall =>
      exact hNearest.nearest_direct_child_probe_excludes_intrusive_lens_point
        hParent hClock hd (hInner.comp hτ.tendsto_atTop)
        (hOuter.comp hτ.tendsto_atTop)
        points (fun j _ ↦ (hSources j).refine hτ) hv hProbe hPoint hSmall hClosest
  have hProjEdge (n : ℕ) : (proj n).im = if top then 1 else 0 := by
    change (LInv (boundarySourceAffine top q (c n))+(shift (clock n):ℂ)).im = _
    rw [Complex.add_im,Complex.ofReal_im,add_zero]
    change (boundarySourceAffine top q (c n)).2 = _
    rw [boundarySourceAffine_trace top q
      (compactSignedNeckCenter_real top q (P.center inner (clock n)-(shift (clock n):ℂ))),hq]
  have hξHP : ∀ᶠ n in atTop, ξ n ∈ HP := by
    filter_upwards [hStrip] with n hx
    have hxI : (x n).im ∈ Icc (0:ℝ) 1 := hx
    change 0 ≤ (compactBoundaryPhysicalOffset top ((x n-proj n)/(d n:ℂ))).im
    cases top
    · change 0 ≤ ((x n-proj n)/(d n:ℂ)).im
      simp only [Complex.div_ofReal_im,Complex.sub_im,hProjEdge,
        Bool.false_eq_true,ite_false,sub_zero]
      exact div_nonneg hxI.1 (hd n).le
    · change 0 ≤ (-((x n-proj n)/(d n:ℂ))).im
      simp only [Complex.div_ofReal_im,Complex.sub_im,hProjEdge,
        ite_true,← neg_div,neg_sub]
      exact div_nonneg (sub_nonneg.2 hxI.2) (hd n).le
  have hzHP : z ∈ HP :=
    (isClosed_le continuous_const Complex.continuous_im).mem_of_tendsto hξ hξHP
  have hξNot : ∀ᶠ n in atTop, ξ n ∉ (F : Set ℂ) :=
    hξ.eventually (F.finite_toSet.isClosed.isOpen_compl.mem_nhds hZF)
  have hWithin : Tendsto ξ atTop (𝓝[HP \ (F : Set ℂ)] z) :=
    tendsto_nhdsWithin_iff.2 ⟨hξ,hξHP.and hξNot⟩
  have hUniform' : TendstoLocallyUniformlyOn
      (fun n w ↦ selectedBubbleWindowMap u (P.subsequence ∘ clock) (shift ∘ clock) n
        (boundarySourceAffine top q (planeRescale (c n) (d n) w)))
      (fun _ ↦ xParent) atTop (HP \ (F : Set ℂ)) := by
    intro U hU y hy
    obtain ⟨V,hV,hEvent⟩ := hUniform U hU y hy
    exact ⟨V,hV,hτ.tendsto_atTop.eventually hEvent⟩
  have hLimit := hUniform'.tendsto_comp continuousWithinAt_const ⟨hzHP,hZF⟩ hWithin
  have hRecover (n : ℕ) :
      planeRescale (proj n) (d n) (compactBoundaryPhysicalOffset top (ξ n)) = x n := by
    change proj n + d n • compactBoundaryPhysicalOffset top
      (compactBoundaryPhysicalOffset top ((x n-proj n)/(d n:ℂ))) = x n
    rw [compact_boundary_physical_offset_involutive top,Complex.real_smul,
      mul_comm (d n:ℂ),div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (hd n).ne')]
    abel
  have hValue (n : ℕ) :
      selectedBubbleWindowMap u (P.subsequence ∘ clock) (shift ∘ clock) n
        (boundarySourceAffine top q (planeRescale (c n) (d n) (ξ n))) =
      stripMap (u (P.subsequence (clock n))).map (L (x n)) := by
    have hBase : (shift (clock n):ℂ)+LInv (boundarySourceAffine top q (c n)) = proj n :=
      add_comm _ _
    have hSource : L (planeRescale (proj n) (if top then -d n else d n) (ξ n)) =
        boundarySourceAffine top q (planeRescale (c n) (d n) (ξ n))+(shift (clock n),0) := by
      have h := compact_boundary_comparable_signed_source top q (c n) (d n)
        (shift (clock n)) (ξ n)
      have hBaseMap := congrArg
        (fun b : ℂ ↦ L (planeRescale b (if top then -d n else d n) (ξ n))) hBase
      exact hBaseMap.symm.trans h
    rw [compact_boundary_signed_offset_affine,hRecover n] at hSource
    simpa only [selectedBubbleWindowMap_eq,Function.comp_apply] using
      congrArg (stripMap (u (P.subsequence (clock n))).map) hSource.symm
  exact hLimit.congr hValue

/-- At the literal clearance width the true signed drift is plus or
minus I. The projected signed limit may be zero although the original
raw probe is nonzero and nearest among all actual direct children. -/
theorem original_mixed_parent_clearance_true_sources_probe_limit
    (P : PhysicalAffinePacking u δ N) (inner parent : Fin N)
    {ρTree : Type} {roots : ρTree → NativeBubbleRootDatum form}
    (forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows forest)
    {site : ℂ} (hParent : forest.parent inner = some (parent,site))
    (sel : ℕ → ℕ) (hSel : StrictMono sel) (shift : ℕ → ℝ)
    {q : R2} (top : Bool) (hq : q.2 = if top then 1 else 0)
    (width : ℕ → ℝ) (hWidth : ∀ n,0 < width n)
    (hClear : ∀ᶠ n in atTop,width n = cylindricalSphereClearance top (P.center inner (sel n)))
    (hInner : Tendsto (fun n ↦ P.scale inner (sel n)/width n) atTop (𝓝 0))
    (hOuter : Tendsto (fun n ↦ width n/P.scale parent (sel n)) atTop (𝓝 0))
    (points : Fin N → Option ℂ) (F₀ F : Finset ℂ)
    (hSources : ∀ j,IntermediateLensOldChart (P.center inner ∘ sel) (P.center j ∘ sel)
      width (P.scale j ∘ sel) (P.attachment j) (points j))
    (hPhysical : ∀ z,z ∈ F₀ ↔ ∃ j,points j = some z)
    (hSigned : ∀ z,z ∈ F ↔
      compactBoundaryPhysicalOffset top z+(if top then Complex.I else -Complex.I) ∈ F₀)
    (xParent : M)
    (hUniform : TendstoLocallyUniformlyOn
      (fun n z ↦ selectedBubbleWindowMap u (P.subsequence ∘ sel) (shift ∘ sel) n
        (boundarySourceAffine top q
          (planeRescale (compactSignedNeckCenter top q (P.center inner (sel n)-(shift (sel n):ℂ)))
            (width n) z))) (fun _ ↦ xParent) atTop (HP \ (F : Set ℂ)))
    (τ : ℕ → ℕ) (hτ : StrictMono τ) {x : ℕ → ℂ} {v : ℂ} (hv : v ≠ 0)
    (hStrip : ∀ᶠ n in atTop,L (x n) ∈ Floer.closedStrip)
    (hProbe : Tendsto (fun n ↦ (x n-P.center inner (sel (τ n)))/(width (τ n):ℂ))
      atTop (𝓝 v))
    (hClosest : ∀ j,forest.parent j = some (parent,site) → ∀ᶠ n in atTop,
      dist (x n) (P.center inner (sel (τ n))) ≤
        dist (x n) (P.center j (sel (τ n)))) :
    Tendsto (fun n ↦ stripMap (u (P.subsequence (sel (τ n)))).map (L (x n)))
      atTop (𝓝 xParent) := by
  have hSelf : Tendsto (fun n ↦ width n/width n) atTop (𝓝 (1:ℝ)) :=
    tendsto_const_nhds.congr fun n ↦ (div_self (hWidth n).ne').symm
  have hDrift : Tendsto (fun n ↦
      (originalMovingRootProjectedCentre top q shift (P.center inner) (sel n)-
        P.center inner (sel n))/(width n:ℂ)) atTop (𝓝 (if top then Complex.I else -Complex.I)) := by
    have hRaw := original_moving_root_projected_centre_drift top q hq
      (shift ∘ sel) (P.center inner ∘ sel) hWidth hClear hSelf
    simpa only [originalMovingRootProjectedCentre,Function.comp_apply,
      Complex.ofReal_one,mul_one] using hRaw
  exact original_mixed_parent_projected_true_sources_probe_limit P inner parent forest hNearest hParent
    sel hSel shift top hq width hWidth hInner hOuter (if top then Complex.I else -Complex.I) hDrift
    points F₀ F hSources hPhysical hSigned xParent hUniform τ hτ hv hStrip hProbe hClosest

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.original_mixed_parent_projected_true_sources_probe_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.original_mixed_parent_projected_true_sources_probe_limit

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.original_mixed_parent_clearance_true_sources_probe_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.original_mixed_parent_clearance_true_sources_probe_limit
