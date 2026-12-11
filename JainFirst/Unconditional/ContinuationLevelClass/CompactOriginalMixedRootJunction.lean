module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMixedRootPacket
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMixedRootNarrowProbeLimit
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMixedRootWideProbeLimit
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorClippedSupportReadback
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeRadialClassification
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootInteriorJunction
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootPlaneJunction
import all JainFirst.StripCompactnessRescaling

/-! The actual compact boundary-level sphere-root junction.
One clearance readout and its whole outer annulus are retained before
all later probes. Inside that annulus, the narrow plane, comparable
clearance and wider signed regimes use the same filled-level value.
All comparisons are on the original packing and range over all roots. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  ContinuationRemovable ContinuationCentralSmallEnergy StableExtraction StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

variable {Pminus Pplus : StripData (sphereProductForm (Dart E))}
  (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {δc δe B χ : ℝ}
  (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ)
  (A : CompactActualForestPacking W)

local notation "P" => A.packing

/-- Every later original nearest probe outside the full growing
circle converges to the same completed compact level value. No rate
relative to a chosen outer width and no extra image estimate is assumed. -/
theorem CompactActualForestPacking.exists_boundary_sphere_root_junction_clock
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hB : ∀ n,(u n).energy ≤ B)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (forest : MatchedNativeBubbleForest P roots)
    (hNearest : NativeForestNearestRows forest)
    (inner : Fin A.size) (hRoot : forest.parent inner = none)
    (hPlane : (A.actual.shapes.shape inner).edge = none)
    (top : Bool) (hq : (A.payload.root inner).2.val.2 = if top then 1 else 0) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono ((P).subsequence ∘ sel) ∧
      ∀ (τ : ℕ → ℕ),StrictMono τ → ∀ (probe : ℕ → ℂ) (rad : ℕ → ℝ),
        Tendsto rad atTop atTop →
        Tendsto (fun n ↦ probe n-
          (W.ordered.centre (A.payload.root inner).1
            (A.τ (A.retains.select (sel (τ n)))):ℂ))
          atTop (𝓝 (LInv (A.payload.root inner).2.val)) →
        (∀ᶠ n in atTop,L (probe n) ∈ Floer.closedStrip) →
        (∀ᶠ n in atTop,rad n*|(P).scale inner (sel (τ n))| ≤
          ContinuationLevelClass.interiorPhysicalRadius
            ((P).center inner (sel (τ n))).re ((P).center inner (sel (τ n))).im (L (probe n))) →
        (∀ j,forest.parent j = none → ∀ᶠ n in atTop,
          dist (probe n) ((P).center inner (sel (τ n))) ≤
            dist (probe n) ((P).center j (sel (τ n)))) →
        Tendsto (fun n ↦ stripMap (u ((P).subsequence (sel (τ n)))).map (L (probe n)))
          atTop (𝓝 (W.filled (A.payload.root inner).1 (A.payload.root inner).2.val)) := by
  classical
  let root := A.payload.root inner
  let q := root.2.val
  let shift := W.ordered.centre root.1 ∘ A.τ ∘ A.retains.select
  have hNoAncestor := hNearest.no_ancestor inner hRoot
  have hLocal := A.local_datum F b rfl root.1 q
  have hEnergy : ∀ᶠ n in atTop,(u ((P).subsequence n)).energy ≤ B :=
    Eventually.of_forall fun n ↦ hB ((P).subsequence n)
  have hFill (i : Fin (W.length+1)) :
      NativePunctureRemovalOutcome (W.datum i) (fun _ ↦ L₀) (fun _ ↦ L₁) univ
        (W.punctures i) (W.limit i) (W.filled i) := by
    by_cases hi : i = W.ordered.zeroIndex
    · subst i
      simpa only [CompactForestLevelReadback.datum,CompactForestLevelReadback.punctures,
        CompactForestLevelReadback.limit,CompactForestLevelReadback.filled,↓reduceDIte] using
        W.centralRemoval
    · simpa only [CompactForestLevelReadback.datum,CompactForestLevelReadback.punctures,
        CompactForestLevelReadback.limit,CompactForestLevelReadback.filled,hi,dite_false] using
        (W.endPackets ⟨i,hi⟩).2.1
  have hFilled := hFill root.1
  have hWin := A.native_windows root.1
  obtain ⟨sel,d,ρ,hole,points,Zphys,Zsigned,hSel,hOriginal,hd,hρ,hd₀,hρ₀,hε,_hε₀,
      _hNarrowSep,hSmall,_hSep,hClear,_hBall,hCenter,_hHole,_hHole₀,hHoleRatio,
      hx,_hOut,hAnnulus,hSources,hPhysical,hSigned,_hFinite,_hOld,hUniform,
      child,R₀,hChild,hIn⟩ :=
    compact_original_boundary_sphere_root_clearance_packet
      A.gap A.payload A.retains A.maximal A.actual inner top hPlane hNoAncestor
      hL hU (show (0:ℝ) ≤ 1 by norm_num)
      (F.family.exact_negative b) (F.family.exact_positive b) hq hLocal
      hWin root.2.property hFilled hEnergy
  have hSigned' (z : ℂ) : z ∈ Zsigned ↔
      compactBoundaryPhysicalOffset top z+(if top then Complex.I else -Complex.I) ∈ Zphys := by
    have hz := hSigned z
    change z ∈ Zsigned ↔
      (if top then Complex.I else -Complex.I)+compactBoundaryPhysicalOffset top z ∈ Zphys at hz
    simpa only [add_comm] using hz
  refine ⟨sel,hSel,hOriginal,?_⟩
  intro τ hτ probe rad hRad hAt hStrip hOutside hClosest
  let distance (n : ℕ) := dist (probe n) ((P).center inner (sel (τ n)))
  have hScalePos : ∀ᶠ n in atTop,0 < |(P).scale inner (sel (τ n))| :=
    Eventually.of_forall fun n ↦ hε (τ n)
  have hRadPos : ∀ᶠ n in atTop,0 < rad n := hRad.eventually_gt_atTop 0
  have hBound : ∀ᶠ n in atTop,|(P).scale inner (sel (τ n))| * rad n ≤ distance n := by
    filter_upwards [hOutside] with n hn
    simpa only [ContinuationLevelClass.interiorPhysicalRadius_eq_native_norm,
      distance,dist_eq_norm,mul_comm] using hn
  have hPositive : ∀ᶠ n in atTop,0 < distance n := by
    filter_upwards [hScalePos,hRadPos,hBound] with n hsn hrn hn
    exact (mul_pos hsn hrn).trans_le hn
  have hLow : RadialBelow (fun n ↦ |(P).scale inner (sel (τ n))|) distance := by
    have hUpper : ∀ᶠ n in atTop,|(P).scale inner (sel (τ n))|/distance n ≤ 1/rad n := by
      filter_upwards [hPositive,hRadPos,hBound] with n hpn hrn hn
      exact (div_le_div_iff₀ hpn hrn).2 (by simpa only [one_mul] using hn)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ div_nonneg (abs_nonneg _) dist_nonneg)
      hUpper ?_
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hRad
  let x (n : ℕ) := probe n-(shift (sel (τ n)):ℂ)
  have hxStrip : ∀ᶠ n in atTop,L (x n) ∈ Floer.closedStrip := by
    filter_upwards [hStrip] with n hn
    change (probe n).im ∈ Icc (0:ℝ) 1 at hn
    change (probe n-(shift (sel (τ n)):ℂ)).im ∈ Icc (0:ℝ) 1
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hn
  apply root_probe_limit_from_inner_and_outer
    (fun n ↦ stripMap (u ((P).subsequence (sel (τ n)))).map (L (probe n))) (W.filled root.1 q)
    x (fun n ↦ (P).center inner (sel (τ n))-(shift (sel (τ n)):ℂ)) (LInv q)
    (ρ ∘ τ) (hole ∘ τ) (fun n ↦ hρ (τ n))
    (hHoleRatio.comp hτ.tendsto_atTop) (hCenter.comp hτ.tendsto_atTop)
  · intro κ hκ hAway
    have hLimit := hAnnulus (τ ∘ κ) (hτ.comp hκ) (x ∘ κ)
      (hAt.comp hκ.tendsto_atTop) (hκ.tendsto_atTop.eventually hxStrip) hAway
    refine hLimit.congr fun n ↦ ?_
    apply congrArg (stripMap (u ((P).subsequence (sel (τ (κ n))))).map)
    have hReal : L (shift (sel (τ (κ n))):ℂ) = (shift (sel (τ (κ n))),0) := by
      ext <;> simp only [Complex.equivRealProdCLM_apply,Complex.ofReal_re,Complex.ofReal_im]
    change L (probe (κ n)-(shift (sel (τ (κ n))):ℂ))+
      (shift (sel (τ (κ n))),0) = L (probe (κ n))
    rw [map_sub,hReal,sub_add_cancel]
  · intro κ hκ hHighLocal
    have hHigh : RadialBelow
        (fun n ↦ dist (probe (κ n)) ((P).center inner (sel (τ (κ n)))))
        (ρ ∘ τ ∘ κ) := by
      change Tendsto (fun n ↦
        dist (probe (κ n)) ((P).center inner (sel (τ (κ n)))) / ρ (τ (κ n)))
        atTop (𝓝 0)
      simpa only [x,Function.comp_def,dist_sub_right] using hHighLocal
    let distance' (n : ℕ) := dist (probe (κ n)) ((P).center inner (sel (τ (κ n))))
    have hDistance₀ : Tendsto distance' atTop (𝓝 0) := by
      have hh := hHigh.mul (hρ₀.comp (hτ.comp hκ).tendsto_atTop)
      rw [zero_mul] at hh
      exact hh.congr fun n ↦ div_mul_cancel₀ _ (hρ (τ (κ n))).ne'
    let clearance (n : ℕ) := d (τ (κ n))
    have hPos' : ∀ᶠ n in atTop,0 < distance' n := hκ.tendsto_atTop.eventually hPositive
    apply tendsto_of_strict_refinement
    intro ψ hψ
    let family (b : Bool) : ℕ → ℝ := if b then clearance ∘ ψ else distance' ∘ ψ
    have hFamily : ∀ b,∀ᶠ n in atTop,0 < family b n := by
      intro b
      cases b
      · exact hψ.tendsto_atTop.eventually hPos'
      · exact Eventually.of_forall fun n ↦ hd (τ (κ (ψ n)))
    obtain ⟨ν,hν,hAll⟩ := exists_common_finite_radial_subsequence family hFamily
    let nextSel := ψ ∘ ν
    have hnextSel : StrictMono nextSel := hψ.comp hν
    let μ := κ ∘ nextSel
    have hμ : StrictMono μ := hκ.comp hnextSel
    have hCase : RadialTrichotomy (distance' ∘ nextSel) (clearance ∘ nextSel) := hAll false true
    rcases hCase with hBelow | hComp | hAbove
    · obtain ⟨χ,hχ,hLimit⟩ :=
        CompactActualForestPacking.mixed_root_narrow_nearest_probe_subsequence F b W A hB forest hNearest inner hRoot top hq
          sel hSel d hd hd₀ hClear hSmall Zsigned (W.filled root.1 q) hUniform
          child hChild R₀ hIn (τ ∘ μ) (hτ.comp hμ) (probe ∘ μ)
          (hμ.tendsto_atTop.eventually hPositive) (hLow.comp hμ.tendsto_atTop) hBelow
          (fun j hj ↦ hμ.tendsto_atTop.eventually (hClosest j hj))
      exact ⟨ν ∘ χ,hν.comp hχ,hLimit⟩
    · obtain ⟨χ,hχ,v,hv,hProbe⟩ := exists_strict_occupied_complex_probe_limit
        (probe ∘ μ) ((P).center inner ∘ (sel ∘ (τ ∘ μ))) (clearance ∘ nextSel)
        (Eventually.of_forall fun n ↦ hd (τ (μ n))) hComp
      let refineProbe := μ ∘ χ
      have hRefine : StrictMono refineProbe := hμ.comp hχ
      have hLimit := original_mixed_root_clearance_true_sources_probe_limit
        P inner forest hNearest hRoot sel hSel shift top hq d hd hClear hSmall
        points Zphys Zsigned hSources hPhysical hSigned' (W.filled root.1 q) hUniform
        (τ ∘ refineProbe) (hτ.comp hRefine) hv
        (hRefine.tendsto_atTop.eventually hStrip) hProbe
        (fun j hj ↦ hRefine.tendsto_atTop.eventually (hClosest j hj))
      exact ⟨ν ∘ χ,hν.comp hχ,hLimit⟩
    · obtain ⟨χ,hχ,hLimit⟩ :=
        compact_actual_mixed_root_wide_nearest_probe_subsequence
          A.gap A.payload A.retains A.maximal A.actual inner top hL hU
          (show (0:ℝ) ≤ 1 by norm_num)
          (F.family.exact_negative b) (F.family.exact_positive b) hq hLocal
          sel hSel d hd hd₀ hClear hSmall Zsigned (W.filled root.1 q) hx hUniform
          hEnergy forest hNearest hRoot
          (τ ∘ μ) (hτ.comp hμ) (probe ∘ μ)
          (hμ.tendsto_atTop.eventually hStrip) (hμ.tendsto_atTop.eventually hPositive)
          (hDistance₀.comp hnextSel.tendsto_atTop) hAbove
          (fun j hj ↦ hμ.tendsto_atTop.eventually (hClosest j hj))
      exact ⟨ν ∘ χ,hν.comp hχ,hLimit⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_boundary_sphere_root_junction_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_boundary_sphere_root_junction_clock
