module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceParentMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceProbeGeometry
public import Mathlib.Topology.UniformSpace.UniformApproximation
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootProjection
import all JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryActualSmallerProbe
import all JainFirst.StripCompactnessRescaling

/-! Clearance-comparable probes at an actual mixed disc-parent junction.

The actual retained source sets and locally uniform readout are kept.
Nearest comparison is against every direct child at the parent mark.
Only the raw displacement from the plane child must be nonzero; its
signed projected limit may equal zero. The literal original strip
values converge on the supplied readout clock, without a new selector. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StableExtraction JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.ContinuationCentralSmallEnergy
  JainFirst.NativeInterface.V2 StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12800000
set_option synthInstance.maxHeartbeats 850000

variable {E : Type} [Fintype E] [DecidableEq E] {edge : E}

local notation "R2" => (ℝ × ℝ)
local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "IR" => 𝓘(ℝ,R2)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Ig" => ModelWithCorners.prod IR Iret
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "e" => (cobordismFixedBoundary_fullAmbientInclusion RD)
local notation "eG" => (Prod.map (id : R2 → R2) (e : Target → Y))
local notation "HP" => boundaryHalfPlane
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => (Complex.equivRealProdCLM.symm : R2 →L[ℝ] ℂ)

variable {D : ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {ι : Type} {D' : ι → ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {p : ι → R2} {lo hi K : ι → Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {δ₀ : ℝ} {N₀ N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}

private theorem mixed_clearance_nearest_probe_limit
    {δ : ℝ} {P : PhysicalAffinePacking u δ N} {inner parent : Fin N}
    {shift : ℕ → ℝ} {q : R2} {top : Bool} {zParent : ℂ}
    (Z : NativePackedMixedZeroSite P inner parent shift q top zParent)
    {ρTree : Type} {roots : ρTree → NativeBubbleRootDatum Ω}
    (forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows forest)
    (hParent : forest.parent inner = some (parent,zParent))
    (points : Fin N → Option ℂ)
    (hSources : ∀ j, IntermediateLensOldChart (P.center inner ∘ Z.select) (P.center j ∘ Z.select)
      (Z.clearance ∘ Z.select) (P.scale j ∘ Z.select) (P.attachment j) (points j))
    (hPhysical : ∀ w, w ∈ Z.physical_excluded ↔ w = 0 ∨ ∃ j, points j = some w)
    (F : Finset ℂ) (hSigned : ∀ w, w ∈ F ↔ w ∈ HP ∧
      compactBoundaryPhysicalOffset top w+(if top then Complex.I else -Complex.I) ∈ Z.physical_excluded)
    (κ : ℕ → ℕ) (hκ : StrictMono κ) (xParent : Target)
    (hUniform : TendstoLocallyUniformlyOn
      (fun n w ↦ selectedBubbleWindowMap u (P.subsequence ∘ (Z.select ∘ κ))
        (shift ∘ (Z.select ∘ κ)) n (boundarySourceAffine top q
          (planeRescale (compactSignedNeckCenter top q
            (P.center inner (Z.select (κ n))-(shift (Z.select (κ n)):ℂ)))
            (Z.clearance (Z.select (κ n))) w)))
      (fun _ ↦ xParent) atTop (HP \ (F : Set ℂ)))
    (τ : ℕ → ℕ) (hτ : StrictMono τ) {x : ℕ → ℂ} {v : ℂ} (hv : v ≠ 0)
    (hStrip : ∀ᶠ n in atTop, x n ∈ complexStrip)
    (hProbe : Tendsto (fun n ↦
      (x n-P.center inner (Z.select (κ (τ n))))/
        (Z.clearance (Z.select (κ (τ n))):ℂ)) atTop (𝓝 v))
    (hClosest : ∀ j, forest.parent j = some (parent,zParent) → ∀ᶠ n in atTop,
      dist (x n) (P.center inner (Z.select (κ (τ n)))) ≤
        dist (x n) (P.center j (Z.select (κ (τ n))))) :
    Tendsto (fun n ↦ stripMap (u (P.subsequence (Z.select (κ (τ n))))).map (L (x n)))
      atTop (𝓝 xParent) := by
  let sel := Z.select ∘ (κ ∘ τ)
  let d (n : ℕ) := Z.clearance (sel n)
  let c (n : ℕ) := compactSignedNeckCenter top q
    (P.center inner (sel n)-(shift (sel n):ℂ))
  let proj (n : ℕ) := originalMovingRootProjectedCentre top q shift (P.center inner) (sel n)
  let ell : ℂ := if top then Complex.I else -Complex.I
  let z : ℂ := compactBoundaryPhysicalOffset top (v-ell)
  let ξ (n : ℕ) := compactBoundaryPhysicalOffset top ((x n-proj n)/(d n:ℂ))
  have hSel : StrictMono sel := Z.strict.comp (hκ.comp hτ)
  have hd (n : ℕ) : 0 < d n := Z.clearance_pos (sel n)
  have hCentre : (fun n ↦ P.center inner n-(shift n:ℂ)) = Z.center := by
    funext n
    rw [Z.center_eq n]
    abel
  have hProj (n : ℕ) : originalMovingRootProjectedCentre top q shift (P.center inner) n =
      cylindricalComparableCentre top shift Z.center n := by
    rw [original_moving_root_projected_centre_eq_comparable top q Z.side,hCentre]
  have hDrift : Tendsto (fun n ↦ (proj n-P.center inner (sel n))/(d n:ℂ))
      atTop (𝓝 ell) := by
    simpa only [proj,d,ell,hProj,Function.comp_def] using
      Z.projected_drift.comp hSel.tendsto_atTop
  have hPhysicalProbe : Tendsto (fun n ↦ (x n-proj n)/(d n:ℂ))
      atTop (𝓝 (v-ell)) := by
    refine (hProbe.sub hDrift).congr fun n ↦ ?_
    change (x n-P.center inner (sel n))/(d n:ℂ)-
      (proj n-P.center inner (sel n))/(d n:ℂ) = _
    rw [← sub_div]
    congr 1
    abel
  have hOffset : Continuous (compactBoundaryPhysicalOffset top) := by
    cases top
    · exact continuous_id
    · exact continuous_neg
  have hξ : Tendsto ξ atTop (𝓝 z) :=
    (hOffset.tendsto (v-ell)).comp hPhysicalProbe
  have hZF : z ∉ F := Z.nearest_direct_child_probe_avoids_clearance_exceptions
    forest hNearest hParent points hSources hPhysical F hSigned (κ ∘ τ) (hκ.comp hτ)
    hv hProbe hClosest
  have hProjEdge (n : ℕ) : (proj n).im = if top then 1 else 0 := by
    change (LInv (boundarySourceAffine top q (c n))+(shift (sel n):ℂ)).im = _
    rw [Complex.add_im,Complex.ofReal_im,add_zero]
    change (boundarySourceAffine top q (c n)).2 = _
    rw [boundarySourceAffine_trace top q
      (compactSignedNeckCenter_real top q (P.center inner (sel n)-(shift (sel n):ℂ))),Z.side]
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
      simp only [Complex.neg_im,Complex.div_ofReal_im,Complex.sub_im,hProjEdge,
        ite_true,← neg_div,neg_sub]
      exact div_nonneg (sub_nonneg.2 hxI.2) (hd n).le
  have hzHP : z ∈ HP :=
    (isClosed_le continuous_const Complex.continuous_im).mem_of_tendsto hξ hξHP
  have hξNot : ∀ᶠ n in atTop, ξ n ∉ (F : Set ℂ) :=
    hξ.eventually (F.finite_toSet.isClosed.isOpen_compl.mem_nhds hZF)
  have hWithin : Tendsto ξ atTop (𝓝[HP \ (F : Set ℂ)] z) :=
    tendsto_nhdsWithin_iff.2 ⟨hξ,hξHP.and hξNot⟩
  have hUniform' : TendstoLocallyUniformlyOn
      (fun n w ↦ selectedBubbleWindowMap u (P.subsequence ∘ sel) (shift ∘ sel) n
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
      selectedBubbleWindowMap u (P.subsequence ∘ sel) (shift ∘ sel) n
        (boundarySourceAffine top q (planeRescale (c n) (d n) (ξ n))) =
      stripMap (u (P.subsequence (sel n))).map (L (x n)) := by
    have hBase : (shift (sel n):ℂ)+LInv (boundarySourceAffine top q (c n)) = proj n :=
      add_comm _ _
    have hSource : L (planeRescale (proj n) (if top then -d n else d n) (ξ n)) =
        boundarySourceAffine top q (planeRescale (c n) (d n) (ξ n))+(shift (sel n),0) := by
      have h := compact_boundary_comparable_signed_source top q (c n) (d n)
        (shift (sel n)) (ξ n)
      have hBaseMap := congrArg
        (fun b : ℂ ↦ L (planeRescale b (if top then -d n else d n) (ξ n))) hBase
      exact hBaseMap.symm.trans h
    rw [compact_boundary_signed_offset_affine,hRecover n] at hSource
    simpa only [selectedBubbleWindowMap_eq,Function.comp_apply] using
      congrArg (stripMap (u (P.subsequence (sel n))).map) hSource.symm
  exact hLimit.congr hValue

/-- The actual mixed-clearance producer also controls every nonzero
raw probe nearest among all direct children at the same parent mark.
All site/source/fence witnesses and the original κ readout are returned.
A further supplied selector is consumed directly; none is chosen. -/
theorem cylindrical_actual_packed_mixed_clearance_parent_and_nearest_probes
    (g : FrozenPayloadRootGap D' p lo hi K) {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P) (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (actual : FrozenPayloadPackingActualMaps level a R)
    (hOrder : ∀ i j,i < j → Tendsto (fun n ↦ a j n-a i n) atTop atTop)
    (hUnique : Injective (fun x ↦ (level x,p x)))
    (inner parent : Fin N) {top : Bool}
    (hPlane : (actual.shapes.shape inner).edge = none)
    (hEdge : (actual.shapes.shape parent).edge = some top)
    (hNear : immediateNativeAncestor P inner parent) {z : ℂ} (hz : z.im = 0)
    (hRelative : Tendsto (fun n ↦ (P.center inner n-P.center parent n)/(P.scale parent n:ℂ)) atTop (𝓝 z))
    (A : CylindricalBubbleAllSiteGeometry (edge := edge) u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner))
      (K (Q.root inner)) (lo (Q.root inner)) (hi (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B)
    (he : Isometry e) (hei : IsImmersion Iret 𝓘(ℝ,Y) ∞ e)
    (heg : Isometry eG) (hegi : IsImmersion Ig 𝓘(ℝ,R2 × Y) ∞ eG)
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x))
    {ρTree : Type} {roots : ρTree → NativeBubbleRootDatum Ω}
    (forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows forest)
    (hParent : forest.parent inner = some (parent,z)) :
    let root := Q.root inner
    let shift := a (level root) ∘ R.select
    let q := p root
    Q.root parent = root ∧
      ∃ (Z : NativePackedMixedZeroSite P inner parent shift q top z)
        (points : Fin N → Option ℂ) (F : Finset ℂ),
        (∀ j, IntermediateLensOldChart (P.center inner ∘ Z.select) (P.center j ∘ Z.select)
          (Z.clearance ∘ Z.select) (P.scale j ∘ Z.select) (P.attachment j) (points j)) ∧
        (∀ w, w ∈ Z.physical_excluded ↔ w = 0 ∨ ∃ j, points j = some w) ∧
        (∀ w, w ∈ F ↔ w ∈ HP ∧
          compactBoundaryPhysicalOffset top w+(if top then Complex.I else -Complex.I) ∈ Z.physical_excluded) ∧
        (∀ T, IsCompact T → T ⊆ HP \ (F : Set ℂ) → ∀ m : ℕ, ∀ᶠ n in atTop,
          Disjoint (physicalBubbleFootprint
            (cylindricalComparableCentre top shift Z.center (Z.select n))
            (cylindricalComparableScale top Z.clearance (Z.select n)) T)
            (oldNativeTrimUnion P.center P.scale P.domain P.attachment (Z.select n) m)) ∧
        ∃ (κ : ℕ → ℕ), StrictMono κ ∧ StrictMono (P.subsequence ∘ (Z.select ∘ κ)) ∧
          P.map parent z ∈ K root ∧
            (A.gauge.symm (q,P.map parent z)).2 ∈ range (A.edgeBrane top).embedding ∧
            TendstoLocallyUniformlyOn
              (fun n w ↦ selectedBubbleWindowMap u (P.subsequence ∘ (Z.select ∘ κ))
                (shift ∘ (Z.select ∘ κ)) n (boundarySourceAffine top q
                  (planeRescale (compactSignedNeckCenter top q
                    (P.center inner (Z.select (κ n))-(shift (Z.select (κ n)):ℂ)))
                    (Z.clearance (Z.select (κ n))) w)))
              (fun _ ↦ P.map parent z) atTop (HP \ (F : Set ℂ)) ∧
            ∀ (τ : ℕ → ℕ), StrictMono τ → ∀ {x : ℕ → ℂ} {v : ℂ}, v ≠ 0 →
              (∀ᶠ n in atTop, x n ∈ complexStrip) →
              Tendsto (fun n ↦ (x n-P.center inner (Z.select (κ (τ n))))/
                (Z.clearance (Z.select (κ (τ n))):ℂ)) atTop (𝓝 v) →
              (∀ j, forest.parent j = some (parent,z) → ∀ᶠ n in atTop,
                dist (x n) (P.center inner (Z.select (κ (τ n)))) ≤
                  dist (x n) (P.center j (Z.select (κ (τ n))))) →
              Tendsto (fun n ↦ stripMap
                (u (P.subsequence (Z.select (κ (τ n))))).map (L (x n)))
                atTop (𝓝 (P.map parent z)) := by
  dsimp only
  obtain ⟨hRoot,Z,points,F,hSources,hPhysical,hSigned,hFences,κ,hκ,hOriginal,
      hParentK,hLabel,hUniform⟩ :=
    cylindrical_actual_packed_mixed_clearance_parent_locally_uniform_with_sources
      g Q R hMax actual hOrder hUnique inner parent hPlane hEdge hNear hz hRelative
      A hB he hei heg hegi hClamp
  refine ⟨hRoot,Z,points,F,hSources,hPhysical,hSigned,hFences,κ,hκ,hOriginal,
    hParentK,hLabel,hUniform,?_⟩
  intro τ hτ x v hv hStrip hProbe hClosest
  exact mixed_clearance_nearest_probe_limit Z forest hNearest hParent points
    hSources hPhysical F hSigned κ hκ (P.map parent z) hUniform τ hτ
    hv hStrip hProbe hClosest

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_mixed_clearance_parent_and_nearest_probes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_mixed_clearance_parent_and_nearest_probes
