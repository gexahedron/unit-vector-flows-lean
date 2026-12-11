module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMixedParentPacket
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMixedParentNarrowProbeLimit
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMixedParentWideProbeLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedParentTrueSourcesProbe
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneJunctionProbe
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorClippedSupportReadback
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeRadialClassification
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootInteriorJunction
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootPlaneJunction
import all JainFirst.StripCompactnessRescaling

/-! The complete original compact sphere-child/disc-parent junction.
One actual clearance packet is retained before all later probes.
Below, at and above clearance, the original nearest-probe consumers
converge to the same literal parent value. Internal strict selections
are eliminated in the final full growing-cut conclusion. -/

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

/-- For an actual sphere child at a real point of an actual disc parent,
every later nearest original probe outside its full growing circular cut
converges to the original parent value. The public clock is fixed before
all later probes and no auxiliary image estimate remains an input. -/
theorem CompactActualForestPacking.exists_mixed_parent_junction_clock
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hB : ∀ n,(u n).energy ≤ B)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (forest : MatchedNativeBubbleForest P roots)
    (hNearest : NativeForestNearestRows forest)
    (inner parent : Fin A.size) {site : ℂ}
    (hParent : forest.parent inner = some (parent,site))
    (hPlane : (A.actual.shapes.shape inner).edge = none)
    {top : Bool} (hDisc : (A.actual.shapes.shape parent).edge = some top)
    (hHeight : site.im = 0) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono ((P).subsequence ∘ sel) ∧
      ∀ (τ : ℕ → ℕ),StrictMono τ → ∀ (probe : ℕ → ℂ) (rad : ℕ → ℝ),
        Tendsto rad atTop atTop →
        Tendsto (fun n ↦
          (probe n-(P).center parent (sel (τ n)))/((P).scale parent (sel (τ n)):ℂ))
          atTop (𝓝 site) →
        (∀ᶠ n in atTop,L (probe n) ∈ Floer.closedStrip) →
        (∀ᶠ n in atTop,rad n*|(P).scale inner (sel (τ n))| ≤
          ContinuationLevelClass.interiorPhysicalRadius
            ((P).center inner (sel (τ n))).re ((P).center inner (sel (τ n))).im (L (probe n))) →
        (∀ j,forest.parent j = some (parent,site) → ∀ᶠ n in atTop,
          dist (probe n) ((P).center inner (sel (τ n))) ≤
            dist (probe n) ((P).center j (sel (τ n)))) →
        Tendsto (fun n ↦ stripMap (u ((P).subsequence (sel (τ n)))).map (L (probe n)))
          atTop (𝓝 ((P).map parent site)) := by
  classical
  let root := A.payload.root inner
  let q := root.2.val
  let shift := W.ordered.centre root.1 ∘ A.τ ∘ A.retains.select
  have hNear : immediateNativeAncestor P inner parent :=
    hNearest.nearest inner parent site hParent
  have hRelative := (forest.parent_site hParent).2.2.2.1
  have hLocal := A.local_datum F b rfl root.1 q
  have hEnergy : ∀ᶠ n in atTop,(u ((P).subsequence n)).energy ≤ B :=
    Eventually.of_forall fun n ↦ hB ((P).subsequence n)
  obtain ⟨_hRoot,hSide,d,σ,points,Zphys,Zsigned,hd,hd₀,hClear,hSmall,hBelow,
      hσ,_hOriginal,hSources,hPhysical,hSigned,_hZ,hx,_hFences,hUniform⟩ :=
    CompactActualForestPacking.exists_mixed_parent_clearance_packet F b W A
      hL hU hB inner parent hNear hPlane hDisc hHeight hRelative
  obtain ⟨κ,k,hκ,_hStrict,hk,hSign⟩ :=
    exists_common_native_plane_scale_orientation (ι := Unit) ((P).strict.comp hσ)
      (fun _ ↦ (P).scale inner ∘ σ)
      (fun _ ↦ hσ.tendsto_atTop.eventually ((P).scale_nonzero inner))
  let sel := σ ∘ κ
  have hSel : StrictMono sel := hσ.comp hκ
  have hDom : (P).domain inner = univ :=
    (A.actual.shapes.shape inner).domain_eq.trans (congrArg compactRootDomain hPlane)
  obtain ⟨hChild,R₀,hIn⟩ :=
    packed_interior_child_abs_ray_of_actual_domain
      (A.payload.terminal inner) hDom ((A.actual.maps inner).refine hSel)
      (hSel.tendsto_atTop.eventually ((P).scale_nonzero inner))
      (shift ∘ sel) (hk ()) (hSign ())
  have hIn' (t : ℝ) (ht : R₀ ≤ t) :
      Tendsto (fun n ↦ selectedBubbleWindowMap u ((P).subsequence ∘ sel) (shift ∘ sel) n
        (L (((P).center inner (sel n)-(shift (sel n):ℂ))+
          ((|(P).scale inner (sel n)| * t:ℝ):ℂ))))
        atTop (𝓝 ((P).map inner ((k ()*t:ℝ):ℂ))) := by
    refine (hIn t ht).congr' ?_
    filter_upwards [hSel.tendsto_atTop.eventually ((P).scale_nonzero inner)] with n hn
    simp only [actualPackedBoundaryWidth,Function.comp_apply,ite_eq_right hn]
  let width := d ∘ sel
  have hWidth (n : ℕ) : 0 < width n := hd (sel n)
  have hWidth₀ : Tendsto width atTop (𝓝 0) := hd₀.comp hSel.tendsto_atTop
  have hClearS : ∀ᶠ n in atTop,width n = cylindricalSphereClearance top ((P).center inner (sel n)) :=
    hSel.tendsto_atTop.eventually hClear
  have hSmallS : Tendsto (fun n ↦ (P).scale inner (sel n)/width n) atTop (𝓝 0) :=
    hSmall.comp hSel.tendsto_atTop
  have hBelowS : Tendsto (fun n ↦ width n/(P).scale parent (sel n)) atTop (𝓝 0) :=
    hBelow.comp hSel.tendsto_atTop
  have hSourcesS (j : Fin A.size) :
      IntermediateLensOldChart ((P).center inner ∘ sel) ((P).center j ∘ sel)
        width ((P).scale j ∘ sel) ((P).attachment j) (points j) :=
    (hSources j).refine hκ
  have hSigned' (z : ℂ) : z ∈ Zsigned ↔
      compactBoundaryPhysicalOffset top z+(if top then Complex.I else -Complex.I) ∈ Zphys := by
    have hz := hSigned z
    change z ∈ Zsigned ↔
      (if top then Complex.I else -Complex.I)+compactBoundaryPhysicalOffset top z ∈ Zphys at hz
    simpa only [add_comm] using hz
  have hUniformS : TendstoLocallyUniformlyOn
      (fun n z ↦ selectedBubbleWindowMap u ((P).subsequence ∘ sel) (shift ∘ sel) n
        (boundarySourceAffine top q
          (planeRescale (compactSignedNeckCenter top q
            ((P).center inner (sel n)-(shift (sel n):ℂ))) (width n) z)))
      (fun _ ↦ (P).map parent site) atTop (HP \ (Zsigned : Set ℂ)) := by
    intro U hU y hy
    obtain ⟨V,hV,hEvent⟩ := hUniform U hU y hy
    exact ⟨V,hV,hκ.tendsto_atTop.eventually hEvent⟩
  refine ⟨sel,hSel,(P).strict.comp hSel,?_⟩
  intro τ hτ probe rad hRad hAt hStrip hOutside hClosest
  have hRatios := original_plane_probe_endpoint_ratios_from_growing_cuts
    P forest hParent (sel ∘ τ) (hSel.comp hτ) rad hRad probe hAt hOutside
  let distance (n : ℕ) := dist (probe n) ((P).center inner (sel (τ n)))
  let clearance := width ∘ τ
  have hPositive : ∀ᶠ n in atTop,0 < distance n := hRatios.1
  have hOuter : Tendsto (fun n ↦ distance n/(P).scale parent (sel (τ n))) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    simpa only [distance,Function.comp_def,abs_div,abs_of_nonneg dist_nonneg] using hRatios.2.2
  have hParent₀ : Tendsto (fun n ↦ |(P).scale parent (sel (τ n))|) atTop (𝓝 0) := by
    simpa only [abs_zero,Function.comp_def] using
      ((A.actual.shapes.anchors.anchor parent).2.comp (hSel.comp hτ).tendsto_atTop).abs
  have hDistance₀ : Tendsto distance atTop (𝓝 0) := by
    have hh := hRatios.2.2.mul hParent₀
    rw [zero_mul] at hh
    refine hh.congr' ?_
    filter_upwards [(hSel.comp hτ).tendsto_atTop.eventually ((P).scale_nonzero parent)] with n hn
    exact div_mul_cancel₀ _ (abs_pos.2 hn).ne'
  apply tendsto_of_strict_refinement
  intro ψ hψ
  let family (b : Bool) : ℕ → ℝ := if b then clearance ∘ ψ else distance ∘ ψ
  have hFamily : ∀ b,∀ᶠ n in atTop,0 < family b n := by
    intro b
    cases b
    · exact hψ.tendsto_atTop.eventually hPositive
    · exact Eventually.of_forall fun n ↦ hWidth (τ (ψ n))
  obtain ⟨ν,hν,hAll⟩ := exists_common_finite_radial_subsequence family hFamily
  let ξ := ψ ∘ ν
  have hξ : StrictMono ξ := hψ.comp hν
  have hCase : RadialTrichotomy (distance ∘ ξ) (clearance ∘ ξ) := hAll false true
  rcases hCase with hBelowProbe | hComp | hAbove
  · obtain ⟨χ,hχ,hLimit⟩ :=
      CompactActualForestPacking.mixed_parent_narrow_nearest_probe_subsequence
        F b W A hB forest hNearest inner parent hParent top hSide
        sel hSel width hWidth hWidth₀ hClearS hSmallS hBelowS Zsigned
        ((P).map parent site) hUniformS
        (fun t ↦ (P).map inner ((k ()*t:ℝ):ℂ)) hChild R₀ hIn'
        (τ ∘ ξ) (hτ.comp hξ) (probe ∘ ξ)
        (hξ.tendsto_atTop.eventually hPositive) (hRatios.2.1.comp hξ.tendsto_atTop) hBelowProbe
        (fun j hj ↦ hξ.tendsto_atTop.eventually (hClosest j hj))
    exact ⟨ν ∘ χ,hν.comp hχ,hLimit⟩
  · obtain ⟨χ,hχ,v,hv,hProbe⟩ := exists_strict_occupied_complex_probe_limit
      (probe ∘ ξ) ((P).center inner ∘ (sel ∘ (τ ∘ ξ))) (clearance ∘ ξ)
      (Eventually.of_forall fun n ↦ hWidth (τ (ξ n))) hComp
    let refineProbe := ξ ∘ χ
    have hRefine : StrictMono refineProbe := hξ.comp hχ
    have hLimit := original_mixed_parent_clearance_true_sources_probe_limit
      P inner parent forest hNearest hParent sel hSel shift top hSide
      width hWidth hClearS hSmallS hBelowS points Zphys Zsigned
      hSourcesS hPhysical hSigned' ((P).map parent site) hUniformS
      (τ ∘ refineProbe) (hτ.comp hRefine) hv
      (hRefine.tendsto_atTop.eventually hStrip) hProbe
      (fun j hj ↦ hRefine.tendsto_atTop.eventually (hClosest j hj))
    exact ⟨ν ∘ χ,hν.comp hχ,hLimit⟩
  · obtain ⟨χ,hχ,hLimit⟩ :=
      compact_actual_mixed_parent_wide_nearest_probe_subsequence
        A.gap A.payload A.retains A.maximal A.actual inner parent top hL hU
        (show (0:ℝ) ≤ 1 by norm_num)
        (F.family.exact_negative b) (F.family.exact_positive b) hSide hLocal
        sel hSel width hWidth hWidth₀ hClearS hSmallS Zsigned
        ((P).map parent site) hx hUniformS hEnergy forest hNearest hParent
        (τ ∘ ξ) (hτ.comp hξ) (probe ∘ ξ)
        (hξ.tendsto_atTop.eventually hStrip) (hξ.tendsto_atTop.eventually hPositive)
        (hDistance₀.comp hξ.tendsto_atTop) hAbove (hOuter.comp hξ.tendsto_atTop)
        (fun j hj ↦ hξ.tendsto_atTop.eventually (hClosest j hj))
    exact ⟨ν ∘ χ,hν.comp hχ,hLimit⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_mixed_parent_junction_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_mixed_parent_junction_clock
