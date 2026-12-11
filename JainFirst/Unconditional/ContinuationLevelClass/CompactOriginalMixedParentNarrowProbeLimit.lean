module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalGraphInput
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalPlaneVacantWholeMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneReadoutSources
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneJunctionProbe
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedRays
import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualActualMixedInteriorGap
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered
import all JainFirst.StripCompactnessRescaling

/-! The actual compact sphere-to-boundary-disc child below clearance.
The same original compact packet supplies graph and maximal native mass.
A plane readout between the full child scale and one-quarter clearance
uses the retained clearance value as its actual outer ray. The actual
nearest parent bounds that packet and every older ancestor. -/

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
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "HP" => boundaryHalfPlane

variable {Pminus Pplus : StripData (sphereProductForm (Dart E))}
  (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {δc δe B χ : ℝ}
  (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ)
  (A : CompactActualForestPacking W)

local notation "P" => A.packing

/-- Every original nearest probe strictly between the child and
clearance scales has a further original refinement converging to the
same supplied clearance value. The original compact A supplies all
analytic inputs; the final junction theorem supplies the readout. -/
theorem CompactActualForestPacking.mixed_parent_narrow_nearest_probe_subsequence
    (hB : ∀ n,(u n).energy ≤ B)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows forest)
    (inner parent : Fin A.size) {site : ℂ}
    (hParent : forest.parent inner = some (parent,site))
    (top : Bool) (hq : (A.payload.root inner).2.val.2 = if top then 1 else 0)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (d : ℕ → ℝ) (hd : ∀ n,0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (hClear : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top ((P).center inner (σ n)))
    (hSmall : Tendsto (fun n ↦ (P).scale inner (σ n)/d n) atTop (𝓝 0))
    (hBelow : Tendsto (fun n ↦ d n/(P).scale parent (σ n)) atTop (𝓝 0))
    (Z : Finset ℂ) (xParent : X)
    (hUniform :
      let shift := W.ordered.centre (A.payload.root inner).1 ∘ A.τ ∘ A.retains.select
      let q := (A.payload.root inner).2.val
      TendstoLocallyUniformlyOn
        (fun n z ↦ selectedBubbleWindowMap u ((P).subsequence ∘ σ) (shift ∘ σ) n
          (boundarySourceAffine top q
            (planeRescale (compactSignedNeckCenter top q
              ((P).center inner (σ n)-(shift (σ n):ℂ))) (d n) z)))
        (fun _ ↦ xParent) atTop (HP \ (Z : Set ℂ)))
    (child : ℝ → X)
    (hChild : Tendsto child atTop (𝓝 (A.payload.terminal inner).payload.attachmentValue))
    (R₀ : ℝ)
    (hIn :
      let shift := W.ordered.centre (A.payload.root inner).1 ∘ A.τ ∘ A.retains.select
      ∀ t ≥ R₀,Tendsto (fun n ↦ selectedBubbleWindowMap u
        ((P).subsequence ∘ σ) (shift ∘ σ) n
        (L (((P).center inner (σ n)-(shift (σ n):ℂ))+
          ((|(P).scale inner (σ n)| * t:ℝ):ℂ)))) atTop (𝓝 (child t)))
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (probe : ℕ → ℂ)
    (hPositive : ∀ᶠ n in atTop,0 < dist (probe n) ((P).center inner (σ (τ n))))
    (hLow : RadialBelow (fun n ↦ |(P).scale inner (σ (τ n))|)
      (fun n ↦ dist (probe n) ((P).center inner (σ (τ n)))))
    (hHigh : RadialBelow (fun n ↦ dist (probe n) ((P).center inner (σ (τ n)))) (d ∘ τ))
    (hClosest : ∀ j,forest.parent j = some (parent,site) → ∀ᶠ n in atTop,
      dist (probe n) ((P).center inner (σ (τ n))) ≤
        dist (probe n) ((P).center j (σ (τ n)))) :
    ∃ ν : ℕ → ℕ,StrictMono ν ∧
      Tendsto (fun n ↦ stripMap (u ((P).subsequence (σ (τ (ν n))))).map
        (L (probe (ν n)))) atTop (𝓝 xParent) := by
  let root := A.payload.root inner
  let q := root.2.val
  let shift := W.ordered.centre root.1 ∘ A.τ ∘ A.retains.select
  let c n := (P).center inner n-(shift n:ℂ)
  have hc : Tendsto c atTop (𝓝 (LInv q)) :=
    (A.actual.shapes.anchors.anchor inner).1
  have hClearLocal : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (c (σ n)) := by
    filter_upwards [hClear] with n hn
    cases top <;> simpa [c,cylindricalSphereClearance] using hn
  let σ₀ := σ ∘ τ
  have hσ₀ : StrictMono σ₀ := hσ.comp hτ
  obtain ⟨ν,r₀,_midChild,hν,hr₀,_hMid,hNarrow,_hWide⟩ :=
    compact_boundary_root_mixed_intermediary_rays u ((P).subsequence ∘ σ₀) (shift ∘ σ₀)
      top hq (c ∘ σ₀) (hτ.tendsto_atTop.eventually hClearLocal)
      Z (fun z hz ↦ (hUniform.tendsto_at (a := z) hz).comp hτ.tendsto_atTop)
  let ζ := τ ∘ ν
  have hζ : StrictMono ζ := hτ.comp hν
  let ξ := σ ∘ ζ
  have hξ : StrictMono ξ := hσ.comp hζ
  let Px := (P).refineOriginal ξ hξ
  let dx := d ∘ ζ
  let ρ (n : ℕ) := dx n/4
  have hdx (n : ℕ) : 0 < dx n := hd (ζ n)
  have hdx₀ : Tendsto dx atTop (𝓝 0) := hd₀.comp hζ.tendsto_atTop
  have hClearX : ∀ᶠ n in atTop,dx n = cylindricalSphereClearance top (c (ξ n)) :=
    hζ.tendsto_atTop.eventually hClearLocal
  have hSmallX : Tendsto (fun n ↦ |Px.scale inner n|/dx n) atTop (𝓝 0) := by
    have hh := (hSmall.comp hζ.tendsto_atTop).abs
    rw [abs_zero] at hh
    exact hh.congr fun n ↦ by
      change |(P).scale inner (ξ n)/dx n| = |(P).scale inner (ξ n)|/dx n
      rw [abs_div,abs_of_pos (hdx n)]
  have hNear : immediateNativeAncestor P inner parent :=
    hNearest.nearest inner parent site hParent
  have hNearX : immediateNativeAncestor Px inner parent :=
    (immediateNativeAncestor_refineOriginal_iff P hξ inner parent).2 hNear
  have hParentRatio :
      Tendsto (fun n ↦ dx n/|Px.scale parent n|) atTop (𝓝 0) := by
    have hh := (hBelow.comp hζ.tendsto_atTop).abs
    rw [abs_zero] at hh
    refine hh.congr fun n ↦ ?_
    change |dx n/(P).scale parent (ξ n)| = dx n/|(P).scale parent (ξ n)|
    rw [abs_div,abs_of_pos (hdx n)]
  have hCap : ∀ᶠ n in atTop,ρ n ≤ (1:ℝ)*|Px.scale parent n| := by
    filter_upwards [hParentRatio.eventually (Iio_mem_nhds zero_lt_one),
      hξ.tendsto_atTop.eventually ((P).scale_nonzero parent)] with n hn hne
    have hLt : dx n < |Px.scale parent n| := by
      change dx n < |(P).scale parent (ξ n)|
      simpa only [one_mul] using (div_lt_iff₀ (abs_pos.2 hne)).1 hn
    change dx n/4 ≤ 1*|Px.scale parent n|
    linarith [hdx n]
  have hHierarchy :
      (¬ ∃ j,NativeAffineParent Px.center Px.scale Px.attachment inner j) ∨
      ∃ j,immediateNativeAncestor Px inner j ∧
        ∃ C : ℝ,∀ᶠ n in atTop,ρ n ≤ C*|Px.scale j n| :=
    Or.inr ⟨parent,hNearX,1,hCap⟩
  have hRays : NativePackedPlaneInteriorRays
      (selectedBubbleWindowMap u Px.subsequence (shift ∘ ξ)) (c ∘ ξ)
      (fun n ↦ |Px.scale inner n|) ρ univ xParent
      (A.payload.terminal inner).payload.attachmentValue :=
    ⟨fun _ ↦ xParent,child,⟨mem_univ _,mem_univ _⟩,fun _ ↦ mem_univ _,fun _ ↦ mem_univ _,
      tendsto_const_nhds,hChild,⟨r₀,hr₀,hNarrow⟩,
      ⟨R₀,fun t ht ↦ (hIn t ht).comp hζ.tendsto_atTop⟩⟩
  have hLocal := A.local_datum F b rfl root.1 root.2.val
  have hEnergy : ∀ᶠ n in atTop,(u ((P).subsequence n)).energy ≤ B :=
    Eventually.of_forall fun n ↦ hB ((P).subsequence n)
  have hMass := compact_actual_native_packed_plane_fixed_clean_mass
    A.gap A.payload A.retains A.maximal A.actual (show (0:ℝ) ≤ 1 by norm_num)
    (F.family.exact_negative b) (F.family.exact_positive b) inner hLocal hEnergy
  have hGraph := A.identity_graph_input F b rfl root.1 root.2.val
  have hρ : ∀ᶠ n in atTop,0 < ρ n :=
    Eventually.of_forall fun n ↦ div_pos (hdx n) (by norm_num)
  have hρ₀ : Tendsto ρ atTop (𝓝 0) := by
    simpa only [zero_div] using hdx₀.div_const (4:ℝ)
  have hε₀ : Tendsto (fun n ↦ |Px.scale inner n|) atTop (𝓝 0) := by
    change Tendsto (fun n ↦ |(P).scale inner (ξ n)|) atTop (𝓝 0)
    simpa only [abs_zero,Function.comp_def] using
      ((A.actual.shapes.anchors.anchor inner).2.comp hξ.tendsto_atTop).abs
  have hSep : RadialBelow (fun n ↦ |Px.scale inner n|) ρ := by
    have hh := hSmallX.const_mul (4:ℝ)
    rw [mul_zero] at hh
    refine hh.congr fun n ↦ ?_
    change 4*(|Px.scale inner n|/dx n) = |Px.scale inner n|/(dx n/4)
    rw [div_div_eq_mul_div,← mul_div_assoc,mul_comm (4:ℝ) |Px.scale inner n|]
  have hOpen : ∀ᶠ n in atTop,ball (c (ξ n)) (ρ n) ⊆ Complex.im ⁻¹' Ioo (0:ℝ) 1 := by
    have hD := cylindrical_clearance_ball_eventually_inside top hdx₀ hClearX
    filter_upwards [hD] with n hn
    exact (ball_subset_ball (show ρ n ≤ dx n from by dsimp [ρ]; linarith [hdx n])).trans hn
  let hEmb := compact_neck_euclidean_smoothEmbedding (E := E)
  obtain ⟨α,m,w,points,Zp,hα,_hOriginal,_hm,hw,hw₀,hRadial,hFirst,hLast,
      hSources,hZp,_hTests,hInner,hAncestor,hGap,hSites,hLensMass,Rmark,hMarks⟩ :=
    physical_packed_plane_original_readout_with_sources_of_native_clean_mass
      hΩ (W.datum root.1) Px (shift ∘ ξ) inner (hMass.refine hξ) (isCompact_univ : IsCompact (univ : Set X))
      (hGraph.refineOriginalForPackedPlane hξ) (fun _ ↦ mapsTo_univ _ _)
      hEmb.isEmbedding hEmb.isImmersion (hc.comp hξ.tendsto_atTop) hρ hε₀ hρ₀
      hSep hHierarchy hOpen hRays
  let orig := ξ ∘ α
  let refineProbe := ν ∘ α
  have hOrig : StrictMono orig := hξ.comp hα
  have hRefine : StrictMono refineProbe := hν.comp hα
  have hFirst' : w 0 = fun n ↦ |(P).scale inner (orig n)| := hFirst
  have hLow' : RadialBelow (w 0)
      (fun n ↦ dist (probe (refineProbe n)) ((P).center inner (orig n))) := by
    rw [hFirst']
    exact hLow.comp hRefine.tendsto_atTop
  have hHigh' : RadialBelow
      (fun n ↦ dist (probe (refineProbe n)) ((P).center inner (orig n))) (w (Fin.last m)) := by
    have hh := (hHigh.comp hRefine.tendsto_atTop).const_mul (4:ℝ)
    rw [mul_zero] at hh
    refine hh.congr fun n ↦ ?_
    rw [hLast]
    change 4*(dist (probe (refineProbe n)) ((P).center inner (orig n))/dx (α n)) =
      dist (probe (refineProbe n)) ((P).center inner (orig n))/(dx (α n)/4)
    rw [div_div_eq_mul_div,← mul_div_assoc,
      mul_comm (4:ℝ) (dist (probe (refineProbe n)) ((P).center inner (orig n)))]
  have hOuterCap : ∃ U : ℝ,∀ᶠ n in atTop,
      w (Fin.last m) n ≤ U*|(P).scale parent (orig n)| := by
    refine ⟨1,?_⟩
    filter_upwards [hα.tendsto_atTop.eventually hCap] with n hn
    rw [hLast]
    exact hn
  have hLimit := native_packed_plane_nearest_probe_limit_of_endpoint_ratios
    hΩ (W.datum root.1) P shift inner parent hMass forest hNearest hParent orig hOrig (isCompact_univ : IsCompact (univ : Set X))
    (hGraph.refineOriginalForPackedPlane hOrig) (fun _ ↦ mapsTo_univ _ _)
    (isometry_id.prodMap (sphereProductInclusion_isometry (Dart E)))
    (compact_bubble_graph_embedding (E := E)).contMDiff hEmb.isEmbedding hEmb.isImmersion (hc.comp hOrig.tendsto_atTop)
    w hw hw₀ hRadial hFirst' hOuterCap points Zp hSources hZp hInner hAncestor
    hGap hSites hLensMass Rmark hMarks id strictMono_id (probe ∘ refineProbe)
    (hRefine.tendsto_atTop.eventually hPositive) hLow' hHigh'
    (fun j hj ↦ hRefine.tendsto_atTop.eventually (hClosest j hj))
  exact ⟨refineProbe,hRefine,hLimit⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.mixed_parent_narrow_nearest_probe_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.mixed_parent_narrow_nearest_probe_subsequence
