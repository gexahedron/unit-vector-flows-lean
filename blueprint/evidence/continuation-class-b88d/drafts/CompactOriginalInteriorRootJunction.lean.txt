module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalGraphInput
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalPlaneVacantWholeMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootRayAnnulus
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootPlaneJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneReadoutSources
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorClippedSupportReadback
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestRootLevelOuterRayShape
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootInteriorJunction
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered
import all JainFirst.StripCompactnessRescaling

/-! Actual compact interior-root junctions on the original selected maps.

The fixed compact packet supplies the local graph equation, maximal
native mass exclusion and completed original level. Its actual root rays
retain the whole outer annulus and the root-center rate. The selected
inner plane packet then controls every later probe outside the full
growing circular cut, with comparison against all original roots.
No probe-to-outer-width assumption or replacement filled level is used. -/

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

variable {Pminus Pplus : StripData (sphereProductForm (Dart E))}
  (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {δc δe B χ : ℝ}
  (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ)
  (A : CompactActualForestPacking W)

local notation "P" => A.packing

/-- The actual compact interior root admits one original clock controlling
all later nearest probes outside its full growing circular cut. The root
has its original signed scale, and the target is the same completed level
value at its original selected site. -/
theorem CompactActualForestPacking.exists_interior_root_junction_clock
    (hB : ∀ n,(u n).energy ≤ B)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (Forest : MatchedNativeBubbleForest P roots)
    (hNearest : NativeForestNearestRows Forest)
    (inner : Fin A.size) (hRoot : Forest.parent inner = none)
    (hInterior : (A.payload.root inner).2.val ∈ Floer.openStrip) :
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
        (∀ j,Forest.parent j = none → ∀ᶠ n in atTop,
          dist (probe n) ((P).center inner (sel (τ n))) ≤
            dist (probe n) ((P).center j (sel (τ n)))) →
        Tendsto (fun n ↦ stripMap (u ((P).subsequence (sel (τ n)))).map (L (probe n)))
          atTop (𝓝 (W.filled (A.payload.root inner).1 (A.payload.root inner).2.val)) := by
  classical
  let root := A.payload.root inner
  let q := root.2.val
  let s := W.ordered.centre root.1 ∘ A.τ ∘ A.retains.select
  let shape := A.actual.shapes.shape inner
  have hNoAncestor := hNearest.no_ancestor inner hRoot
  have hEdgeNone : shape.edge = none := by
    cases he : shape.edge with
    | none => rfl
    | some top =>
      have hq := shape.literal_edge_root_coordinate
        (A.actual.shapes.anchors.anchor inner) he
      have hqI : q.2 ∈ Ioo (0:ℝ) 1 := hInterior
      cases top
      · have hz : q.2 = 0 := by
          simpa only [Bool.false_eq_true,ite_false] using hq
        exact False.elim ((ne_of_gt hqI.1) hz)
      · have hz : q.2 = 1 := by
          simpa only [ite_true] using hq
        exact False.elim ((ne_of_lt hqI.2) hz)
  have hDom : (P).domain inner = (univ : Set ℂ) := by
    simpa only [hEdgeNone,compactRootDomain] using shape.domain_eq
  let shape' : NativePhysicalChartShape ((P).center inner) ((P).scale inner) (univ : Set ℂ) :=
    ⟨shape.edge,hDom.symm.trans shape.domain_eq,shape.planeClearance,shape.literalEdge,shape.signedEdge⟩
  let T : FrozenPayloadOnChart (W.datum root.1) q L₀ L₁ univ ((P).map inner) univ :=
    hDom ▸ A.payload.terminal inner
  have hMap : NativePhysicalAffineMapReadback u (P).subsequence ((P).center inner) ((P).scale inner)
      ((P).map inner) univ ((P).attachment inner) := hDom ▸ A.actual.maps inner
  have hLocal := A.local_datum F b rfl root.1 q
  have hEnergy : ∀ᶠ n in atTop,(u ((P).subsequence n)).energy ≤ B :=
    Eventually.of_forall fun n ↦ hB ((P).subsequence n)
  have hMass := compact_actual_native_packed_plane_fixed_clean_mass
    A.gap A.payload A.retains A.maximal A.actual (show (0:ℝ) ≤ 1 by norm_num)
    (F.family.exact_negative b) (F.family.exact_positive b) inner hLocal hEnergy
  have hGraph := A.identity_graph_input F b rfl root.1 q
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
  have hEmbed := compact_neck_euclidean_smoothEmbedding (E := E)
  obtain ⟨ν,ρ,hole,χ,hν,_,_hχ,hρ,hρ₀,_hHole,_hHole₀,hHoleRatio,
      _hε,hε₀,hRatio,hCenter,hcν,hRays,hOuter⟩ :=
    hWin.exists_original_cylindrical_sphere_root_ray_pair_with_annulus hFilled root.2.property
      (A.actual.shapes.anchors.anchor inner) shape' ((P).scale_nonzero inner) T hMap
  let Pν := (P).refineOriginal ν hν
  have hRootν : ¬∃ j,NativeAffineParent Pν.center Pν.scale Pν.attachment inner j := by
    rintro ⟨j,hj⟩
    exact hNoAncestor ⟨j,nativeAffineParent_of_strict_refine
      (P).scale_nonzero ((P).pair inner j) hν hj⟩
  have hClear : ∀ᶠ n in atTop,ball ((P).center inner (ν n)-(s (ν n):ℂ)) (ρ n) ⊆ OpenC :=
    compact_original_shrinking_interior_ball_eventually_clear hInterior hcν hρ₀
  have hNativeRays : NativePackedPlaneInteriorRays
      (selectedBubbleWindowMap u Pν.subsequence (s ∘ ν))
      (fun n ↦ Pν.center inner n-(s (ν n):ℂ))
      (fun n ↦ |Pν.scale inner n|) ρ (univ : Set X) (W.filled root.1 q) T.payload.attachmentValue := by
    refine ⟨fun _ ↦ W.filled root.1 q,(fun t ↦ (P).map inner ((χ*t:ℝ):ℂ)),
      ⟨hRays.outer_mem,hRays.mark_mem⟩,(fun _ ↦ hRays.outer_mem),
      (fun t ↦ hRays.inner_mem (mem_univ t)),tendsto_const_nhds,hRays.mark_limit,
      ⟨1,one_pos,fun t ht ↦ hRays.outer t ⟨ht.1,ht.2.le⟩⟩,hRays.inner⟩
  obtain ⟨ψ,m,width,points,Z',hψ,hOrig,_hm,hw,hw₀,hRadial,hW0,hWLast,
      hSources,hZ,_hTests,hInner,_hAncestor,hGap,hSites,hLensMass,Rmark,hMarks⟩ :=
    physical_packed_plane_original_readout_with_sources_of_native_clean_mass
      hΩ (W.datum root.1) Pν (s ∘ ν) inner (hMass.refine hν) (isCompact_univ : IsCompact (univ : Set X))
      (hGraph.refineOriginalForPackedPlane hν) (fun _ ↦ mapsTo_univ _ _)
      hEmbed.isEmbedding hEmbed.isImmersion hcν (Eventually.of_forall hρ)
      hε₀ hρ₀ hRatio (Or.inl hRootν) hClear hNativeRays
  let sel := ν ∘ ψ
  have hSel : StrictMono sel := hν.comp hψ
  have hWFirst : width 0 = fun n ↦ |(P).scale inner (sel n)| := hW0
  have hLast : width (Fin.last m) = ρ ∘ ψ := hWLast
  have hc : Tendsto (fun n ↦ (P).center inner (sel n)-(s (sel n):ℂ))
      atTop (𝓝 (LInv q)) := hcν.comp hψ.tendsto_atTop
  refine ⟨sel,hSel,hOrig,?_⟩
  intro τ hτ probe rad hRad hAt hStrip hOutside hClosest
  let distance (n : ℕ) := dist (probe n) ((P).center inner (sel (τ n)))
  have hScalePos : ∀ᶠ n in atTop,0 < |(P).scale inner (sel (τ n))| := by
    filter_upwards [(hSel.comp hτ).tendsto_atTop.eventually ((P).scale_nonzero inner)] with n hn
    exact abs_pos.2 hn
  have hRadPos : ∀ᶠ n in atTop,0 < rad n := hRad.eventually_gt_atTop 0
  have hBound : ∀ᶠ n in atTop,|(P).scale inner (sel (τ n))| * rad n ≤ distance n := by
    filter_upwards [hOutside] with n hn
    simpa only [ContinuationLevelClass.interiorPhysicalRadius_eq_native_norm,
      distance,dist_eq_norm,mul_comm] using hn
  have hPositive : ∀ᶠ n in atTop,0 < distance n := by
    filter_upwards [hScalePos,hRadPos,hBound] with n hsn hrn hn
    exact (mul_pos hsn hrn).trans_le hn
  have hLow : RadialBelow (width 0 ∘ τ) distance := by
    change Tendsto (fun n ↦ width 0 (τ n)/distance n) atTop (𝓝 0)
    rw [hWFirst]
    have hUpper : ∀ᶠ n in atTop,|(P).scale inner (sel (τ n))|/distance n ≤ 1/rad n := by
      filter_upwards [hPositive,hRadPos,hBound] with n hpn hrn hn
      exact (div_le_div_iff₀ hpn hrn).2 (by simpa only [one_mul] using hn)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ div_nonneg (abs_nonneg _) dist_nonneg)
      hUpper ?_
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hRad
  let x (n : ℕ) := probe n-(s (sel (τ n)):ℂ)
  have hxStrip : ∀ᶠ n in atTop,x n ∈ complexStrip := by
    filter_upwards [hStrip] with n hn
    change (probe n).im ∈ Icc (0:ℝ) 1 at hn
    change (probe n-(s (sel (τ n)):ℂ)).im ∈ Icc (0:ℝ) 1
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hn
  apply root_probe_limit_from_inner_and_outer
    (fun n ↦ stripMap (u ((P).subsequence (sel (τ n)))).map (L (probe n))) (W.filled root.1 q)
    x (fun n ↦ (P).center inner (sel (τ n))-(s (sel (τ n)):ℂ)) (LInv q)
    (ρ ∘ ψ ∘ τ) (hole ∘ ψ ∘ τ) (fun n ↦ hρ (ψ (τ n)))
    (hHoleRatio.comp (hψ.comp hτ).tendsto_atTop)
    (hCenter.comp (hψ.comp hτ).tendsto_atTop)
  · intro κ hκ hOut
    have hLimit := hOuter (ψ ∘ τ ∘ κ) (hψ.comp (hτ.comp hκ)) (x ∘ κ)
      (hAt.comp hκ.tendsto_atTop) (hκ.tendsto_atTop.eventually hxStrip) hOut
    refine hLimit.congr fun n ↦ ?_
    apply congrArg (stripMap (u ((P).subsequence (sel (τ (κ n))))).map)
    have hReal : L (s (sel (τ (κ n))):ℂ) = (s (sel (τ (κ n))),0) := by
      ext <;> simp only [Complex.equivRealProdCLM_apply,Complex.ofReal_re,Complex.ofReal_im]
    change L (probe (κ n)-(s (sel (τ (κ n))):ℂ))+
      (s (sel (τ (κ n))),0) = L (probe (κ n))
    rw [map_sub,hReal,sub_add_cancel]
  · intro κ hκ hHighLocal
    have hHigh : RadialBelow
        (fun n ↦ dist (probe (κ n)) ((P).center inner (sel (τ (κ n)))))
        (width (Fin.last m) ∘ (τ ∘ κ)) := by
      change Tendsto (fun n ↦ dist (probe (κ n)) ((P).center inner (sel (τ (κ n))))/
        width (Fin.last m) (τ (κ n))) atTop (𝓝 0)
      rw [hLast]
      simpa only [x,Function.comp_apply,dist_sub_right] using hHighLocal
    exact native_root_plane_nearest_probe_limit_of_endpoint_ratios
      hΩ (W.datum root.1) P s inner hMass Forest hNearest hRoot sel hSel (isCompact_univ : IsCompact (univ : Set X))
      (hGraph.refineOriginalForPackedPlane hSel) (fun _ ↦ mapsTo_univ _ _)
      (isometry_id.prodMap (sphereProductInclusion_isometry (Dart E)))
      (compact_bubble_graph_embedding (E := E)).contMDiff
      hEmbed.isEmbedding hEmbed.isImmersion hc
      width hw hw₀ hRadial hWFirst points Z' hSources hZ hInner hGap hSites
      hLensMass Rmark hMarks (τ ∘ κ) (hτ.comp hκ) (probe ∘ κ)
      (hκ.tendsto_atTop.eventually hPositive) (hLow.comp hκ.tendsto_atTop) hHigh
      (fun j hj ↦ hκ.tendsto_atTop.eventually (hClosest j hj))

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_interior_root_junction_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_interior_root_junction_clock
