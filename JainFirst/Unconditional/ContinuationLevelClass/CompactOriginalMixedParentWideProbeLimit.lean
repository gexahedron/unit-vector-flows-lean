module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMixedRootReadout
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMixedRootWideSources
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedParentTrueSourcesProbe
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestNearestLens
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorRefine
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeSelection
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedRays
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedWideRays
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedWideChain
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootProjection

/-! Compact mixed-parent probes wider than actual clearance.
Select the true old-chart fence at the probe's own vanishing radius.
The actual nearest parent's signed scale controls every old ancestor.
The original locally uniform value is identified with the SAME retained
clearance value through the existing compact wide chain, and nearest
comparison against all direct children gives original probe readback. -/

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

/-- The original probe radius may be wider than clearance while remaining
small relative to the actual signed parent scale. The parent rate and
vanishing radius are geometric consequences of the full original cut
conditions in the final junction theorem. No new analytic readback or
bound relative to a selected outer sampling width is assumed here. -/
theorem compact_actual_mixed_parent_wide_nearest_probe_subsequence
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (actual : FrozenPayloadPackingActualMaps level a R)
    (inner parent : Fin N) (top : Bool)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (hq : (p (Q.root inner)).2 = if top then 1 else 0)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (d : ℕ → ℝ) (hd : ∀ n,0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (hClear : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (P.center inner (σ n)))
    (hSmall : Tendsto (fun n ↦ P.scale inner (σ n)/d n) atTop (𝓝 0))
    (Z : Finset ℂ) (xParent : X) (hx : xParent ∈ if top then L₁ else L₀)
    (hUniform :
      let shift := a (level (Q.root inner)) ∘ R.select
      let q := p (Q.root inner)
      TendstoLocallyUniformlyOn
        (fun n z ↦ selectedBubbleWindowMap u (P.subsequence ∘ σ) (shift ∘ σ) n
          (boundarySourceAffine top q
            (planeRescale (compactSignedNeckCenter top q
              (P.center inner (σ n)-(shift (σ n):ℂ))) (d n) z)))
        (fun _ ↦ xParent) atTop (HP \ (Z : Set ℂ)))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows forest)
    {site : ℂ} (hParent : forest.parent inner = some (parent,site))
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (probe : ℕ → ℂ)
    (hStrip : ∀ᶠ n in atTop,L (probe n) ∈ Floer.closedStrip)
    (hPositive : ∀ᶠ n in atTop,0 < dist (probe n) (P.center inner (σ (τ n))))
    (hDist₀ : Tendsto (fun n ↦ dist (probe n) (P.center inner (σ (τ n)))) atTop (𝓝 0))
    (hLow : RadialBelow (d ∘ τ) (fun n ↦ dist (probe n) (P.center inner (σ (τ n)))))
    (hOuter : Tendsto (fun n ↦ dist (probe n) (P.center inner (σ (τ n)))/
      P.scale parent (σ (τ n))) atTop (𝓝 0))
    (hClosest : ∀ j,forest.parent j = some (parent,site) → ∀ᶠ n in atTop,
      dist (probe n) (P.center inner (σ (τ n))) ≤
        dist (probe n) (P.center j (σ (τ n)))) :
    ∃ ν : ℕ → ℕ,StrictMono ν ∧
      Tendsto (fun n ↦ stripMap (u (P.subsequence (σ (τ (ν n))))).map
        (L (probe (ν n)))) atTop (𝓝 xParent) := by
  classical
  let root := Q.root inner
  let q := p root
  let shift := a (level root) ∘ R.select
  have hParentNear := hNearest.nearest inner parent site hParent
  obtain ⟨ν,hν,hνPos⟩ := extraction_forall_of_eventually (fun _ : ℕ ↦ hPositive)
  let r₀ n := dist (probe (ν n)) (P.center inner (σ (τ (ν n))))
  have hr₀ (n : ℕ) : 0 < r₀ n := hνPos n
  have hComparable : RadialComparable r₀ r₀ := by
    refine ⟨1,one_pos,?_⟩
    exact tendsto_const_nhds.congr fun n ↦ (div_self (hr₀ n).ne').symm
  obtain ⟨μ,hμ,v,hv,hProbe⟩ := exists_strict_occupied_complex_probe_limit
    (probe ∘ ν) (P.center inner ∘ (σ ∘ τ ∘ ν)) r₀
    (Eventually.of_forall hr₀) hComparable
  let first := ν ∘ μ
  let eta := τ ∘ first
  let clock := σ ∘ eta
  let radius := r₀ ∘ μ
  have hFirst : StrictMono first := hν.comp hμ
  have hEta : StrictMono eta := hτ.comp hFirst
  have hClock : StrictMono clock := hσ.comp hEta
  have hRadius (n : ℕ) : 0 < radius n := hr₀ (μ n)
  have hRadius₀ : Tendsto radius atTop (𝓝 0) := hDist₀.comp hFirst.tendsto_atTop
  have hFloor : Tendsto (fun n ↦ d (eta n)/radius n) atTop (𝓝 0) :=
    hLow.comp hFirst.tendsto_atTop
  have hInner : Tendsto (fun n ↦ P.scale inner (clock n)/radius n) atTop (𝓝 0) := by
    have hh := (hSmall.comp hEta.tendsto_atTop).mul hFloor
    rw [zero_mul] at hh
    exact hh.congr fun n ↦ by
      change (P.scale inner (clock n)/d (eta n))*(d (eta n)/radius n) = _
      field_simp [(hd (eta n)).ne']
  have hParentRadius : Tendsto (fun n ↦ radius n/P.scale parent (clock n))
      atTop (𝓝 0) := hOuter.comp hFirst.tendsto_atTop
  have hNearClock : immediateNativeAncestor (P.refineOriginal clock hClock) inner parent :=
    (immediateNativeAncestor_refineOriginal_iff P hClock inner parent).2 hParentNear
  have hClearRate : Tendsto (fun n ↦
      cylindricalSphereClearance top (P.center inner (clock n))/radius n) atTop (𝓝 0) := by
    refine hFloor.congr' ?_
    filter_upwards [hEta.tendsto_atTop.eventually hClear] with n hn
    exact congrArg (fun r : ℝ ↦ r/radius n) hn
  have hC (j : Fin N) : ∀ᶠ n in atTop,(P.center j (clock n)).im ∈ Icc (0:ℝ) 1 := by
    filter_upwards [hClock.tendsto_atTop.eventually
      ((actual.shapes.shape j).eventually_local_center_in_strip (fun _ ↦ 0)
        (P.scale_nonzero j))] with n hn
    simpa [complexStrip] using hn
  have hAncestor (j : Fin N)
      (hj : NativeAffineParent (fun j ↦ P.center j ∘ clock)
        (fun j ↦ P.scale j ∘ clock) P.attachment inner j) :
      Tendsto (fun n ↦ radius n/P.scale j (clock n)) atTop (𝓝 0) :=
    hNearClock.lens_below_all (d := radius) hParentRadius j hj
  obtain ⟨κ,points,F₀,F,hκ,hSources,hPhysical,hSigned,hF,_hOld,hLens⟩ :=
    exists_compact_boundary_root_mixed_wide_lens_with_sources top
      (fun j ↦ P.center j ∘ clock) (fun j ↦ P.scale j ∘ clock)
      P.domain P.attachment inner hRadius hClearRate hC
      (fun j ↦ hClock.tendsto_atTop.eventually (P.scale_nonzero j)) P.domain_closed
      hInner (fun j hj ↦ (P.pair inner j hj).refine hClock) hAncestor
  let localCentre n := P.center inner (clock n)-(shift (clock n):ℂ)
  let c n := compactSignedNeckCenter top q (localCentre n)
  have hc : Tendsto c atTop (𝓝 0) :=
    compactSignedNeckCenter_tendsto top
      ((actual.shapes.anchors.anchor inner).1.comp hClock.tendsto_atTop)
  have hClearLocal : ∀ᶠ n in atTop,d (eta n) = cylindricalSphereClearance top (localCentre n) := by
    filter_upwards [hEta.tendsto_atTop.eventually hClear] with n hn
    change d (eta n) = cylindricalSphereClearance top (P.center inner (clock n)) at hn
    cases top <;> simpa [localCentre,cylindricalSphereClearance] using hn
  have hCentre (n : ℕ) : (shift (clock n):ℂ)+localCentre n = P.center inner (clock n) := by
    dsimp [localCentre]
    abel
  have hPivot : Tendsto (fun n ↦
      (((shift (clock n):ℂ)+LInv (boundarySourceAffine top q (c n)))-
        P.center inner (clock n))/(radius n:ℂ)) atTop (𝓝 (0:ℂ)) := by
    simpa only [c,hCentre,Function.comp_apply] using
      compact_boundary_root_mixed_pivot_above_clearance top q hq (shift ∘ clock)
        (fun n ↦ hd (eta n)) hClearLocal hFloor
  let ck := clock ∘ κ
  have hck : StrictMono ck := hClock.comp hκ
  let Qk := Q.refineOriginal ck hck
  let Rk := R.refineOriginal ck hck
  have hAd (j : Fin N) (z : ℂ) (hz : z ∈ P.attachment j)
      (hPoint : Tendsto (fun n ↦ (P.center inner (ck n)-P.center j (ck n))/(P.scale j (ck n):ℂ))
        atTop (𝓝 z))
      (hScale : Tendsto (fun n ↦ P.scale inner (ck n)/P.scale j (ck n)) atTop (𝓝 0)) :
      Tendsto (fun n ↦ radius (κ n)/P.scale j (ck n)) atTop (𝓝 0) := by
    have hNearCk : immediateNativeAncestor (P.refineOriginal ck hck) inner parent :=
      (immediateNativeAncestor_refineOriginal_iff P hck inner parent).2 hParentNear
    exact hNearCk.lens_below_all (d := radius ∘ κ)
      (hParentRadius.comp hκ.tendsto_atTop) j ⟨z,hz,hPoint,hScale⟩
  obtain ⟨chi,m,hChi,_hOrig,hm,hWideUniform⟩ :=
    compact_boundary_root_mixed_intermediary_locally_uniform
      g Qk Rk hMax (actual.refineOriginal hck) inner top hL hU hCut hNeg hPos hq
      (hck.tendsto_atTop.eventually hData) (c := c ∘ κ) (d := radius ∘ κ)
      (hc.comp hκ.tendsto_atTop) (fun n ↦ compactSignedNeckCenter_real top q (localCentre (κ n)))
      (fun n ↦ hRadius (κ n)) (hRadius₀.comp hκ.tendsto_atTop)
      (hPivot.comp hκ.tendsto_atTop) (hInner.comp hκ.tendsto_atTop)
      hAd F hF hLens (hck.tendsto_atTop.eventually hB)
  let extra := κ ∘ chi
  let refineProbe := first ∘ extra
  let sel := clock ∘ extra
  let levelClock := τ ∘ refineProbe
  have hExtra : StrictMono extra := hκ.comp hChi
  have hRefine : StrictMono refineProbe := hFirst.comp hExtra
  have hSel : StrictMono sel := hClock.comp hExtra
  have hLevelClock : StrictMono levelClock := hτ.comp hRefine
  have hWideUniform' : TendstoLocallyUniformlyOn
      (fun n z ↦ selectedBubbleWindowMap u (P.subsequence ∘ sel) (shift ∘ sel) n
        (boundarySourceAffine top q (planeRescale (c (extra n)) (radius (extra n)) z)))
      (fun _ ↦ m) atTop (HP \ (F : Set ℂ)) := hWideUniform
  let rayValue n t := selectedBubbleWindowMap u (P.subsequence ∘ sel) (shift ∘ sel) n
    (boundarySourceAffine top q (c (extra n)+((radius (extra n)*t:ℝ):ℂ)))
  have hRayValue (t : ℝ) (_ht : 0 < t) (hNot : (t:ℂ) ∉ F) :
      Tendsto (fun n ↦ rayValue n t) atTop (𝓝 m) := by
    have hh := hWideUniform'.tendsto_at (a := (t:ℂ))
      ⟨by change 0 ≤ (t:ℂ).im; simp,hNot⟩
    simpa only [rayValue,planeRescale,Complex.real_smul,Complex.ofReal_mul] using hh
  obtain ⟨theta,ray,hTheta,hNear,_hFar,hRay⟩ :=
    exists_complete_compact_signed_band_positive_ray isCompact_univ F rayValue
      (fun _ _ ↦ mem_univ _) hRayValue
  have hClearLocalBase : ∀ᶠ n in atTop,d n =
      cylindricalSphereClearance top (P.center inner (σ n)-(shift (σ n):ℂ)) := by
    filter_upwards [hClear] with n hn
    cases top <;> simpa [cylindricalSphereClearance] using hn
  obtain ⟨phi,_small,clearanceRay,hPhi,_hSmall,clearanceLimit,_hNarrow,clearanceRead⟩ :=
    compact_boundary_root_mixed_intermediary_rays
      u ((P.subsequence ∘ sel) ∘ theta) ((shift ∘ sel) ∘ theta) top hq
      (fun n ↦ P.center inner (sel (theta n))-(shift (sel (theta n)):ℂ))
      ((hLevelClock.comp hTheta).tendsto_atTop.eventually hClearLocalBase) Z
      (fun z hz ↦ (hUniform.tendsto_at (a := z) hz).comp
        (hLevelClock.comp hTheta).tendsto_atTop)
  let last := theta ∘ phi
  let full := sel ∘ last
  let levelFull := levelClock ∘ last
  have hLast : StrictMono last := hTheta.comp hPhi
  have hFull : StrictMono full := hSel.comp hLast
  have hLevelFull : StrictMono levelFull := hLevelClock.comp hLast
  have hBound (j : Fin N)
      (hj : NativeAffineParent (fun j ↦ P.center j ∘ full)
        (fun j ↦ P.scale j ∘ full) P.attachment inner j) :
      ∃ U : ℝ,∀ᶠ n in atTop,radius (extra (last n)) ≤ U*|P.scale j (full n)| := by
    have hNearFull : immediateNativeAncestor (P.refineOriginal full hFull) inner parent :=
      (immediateNativeAncestor_refineOriginal_iff P hFull inner parent).2 hParentNear
    have hRate := hNearFull.lens_below_all (d := radius ∘ extra ∘ last)
      (hParentRadius.comp (hExtra.comp hLast).tendsto_atTop) j hj
    have hAbs := hRate.abs
    rw [abs_zero] at hAbs
    refine ⟨1,?_⟩
    filter_upwards [hAbs.eventually (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num)),
      hFull.tendsto_atTop.eventually (P.scale_nonzero j)] with n hn hnz
    change |radius (extra (last n))/P.scale j (full n)| < 1 at hn
    rw [abs_div,abs_of_pos (hRadius (extra (last n)))] at hn
    simpa only [one_mul] using
      ((div_lt_one (abs_pos.2 hnz)).1 hn).le
  have hMiddle : m = xParent :=
    compact_boundary_root_mixed_wide_marks_equal
      g (Q.refineOriginal full hFull) (R.refineOriginal full hFull) hMax
      (actual.refineOriginal hFull) inner top hL hU hCut hNeg hPos hq
      (hFull.tendsto_atTop.eventually hData) (hFull.tendsto_atTop.eventually hB)
      (fun n ↦ hd (levelFull n)) (fun n ↦ hRadius (extra (last n)))
      (hd₀.comp hLevelFull.tendsto_atTop)
      (hRadius₀.comp (hExtra.comp hLast).tendsto_atTop)
      (hFloor.comp (hExtra.comp hLast).tendsto_atTop) hBound
      (hLevelFull.tendsto_atTop.eventually hClear)
      (hSmall.comp hLevelFull.tendsto_atTop) hm hx
      hNear clearanceLimit
      (fun t ht ↦ (hRay t ht.1).comp hPhi.tendsto_atTop) clearanceRead
  rw [hMiddle] at hWideUniform'
  have hDrift : Tendsto (fun n ↦
      (originalMovingRootProjectedCentre top q shift (P.center inner) (sel n)-
        P.center inner (sel n))/(radius (extra n):ℂ)) atTop (𝓝 (0:ℂ)) := by
    refine (hPivot.comp hExtra.tendsto_atTop).congr fun n ↦ ?_
    change (((shift (sel n):ℂ)+LInv (boundarySourceAffine top q (c (extra n))))-
        P.center inner (sel n))/(radius (extra n):ℂ) =
      ((LInv (boundarySourceAffine top q (c (extra n)))+(shift (sel n):ℂ))-
        P.center inner (sel n))/(radius (extra n):ℂ)
    rw [add_comm (shift (sel n):ℂ) (LInv (boundarySourceAffine top q (c (extra n))))]
  have hSigned' (z : ℂ) : z ∈ F ↔ compactBoundaryPhysicalOffset top z+(0:ℂ) ∈ F₀ := by
    have hz := hSigned z
    change z ∈ F ↔ (0:ℂ)+compactBoundaryPhysicalOffset top z ∈ F₀ at hz
    simpa only [zero_add,add_zero] using hz
  have hLimit := original_mixed_parent_projected_true_sources_probe_limit
    P inner parent forest hNearest hParent sel hSel shift top hq (radius ∘ extra)
    (fun n ↦ hRadius (extra n)) (hInner.comp hExtra.tendsto_atTop)
    (hParentRadius.comp hExtra.tendsto_atTop) 0 hDrift points F₀ F (fun j ↦ (hSources j).refine hChi)
    hPhysical hSigned' xParent hWideUniform' id strictMono_id hv
    (hRefine.tendsto_atTop.eventually hStrip) (hProbe.comp hExtra.tendsto_atTop)
    (fun j hj ↦ hRefine.tendsto_atTop.eventually (hClosest j hj))
  exact ⟨refineProbe,hRefine,hLimit⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_actual_mixed_parent_wide_nearest_probe_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_actual_mixed_parent_wide_nearest_probe_subsequence
