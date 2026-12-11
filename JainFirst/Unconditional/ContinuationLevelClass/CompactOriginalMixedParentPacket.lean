module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMixedAncestorReadout
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedPackedDisc
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorPhysicalChain
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleForestLevels
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalGraphInput
import all JainFirst.StripCompactnessRescaling

/-! The same compact mixed-clearance packet has the original parent value.
Actual nearest ancestry supplies clearance and every ancestor rate.
The compact estimate supplies locally uniform convergence. An internal
neck chain identifies its chosen constant with the original child mark,
then actual compact matching identifies the parent. The public clock
and true finite source witnesses remain unchanged. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

variable {Pminus Pplus : StripData (sphereProductForm (Dart E))}
  (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {δc δe B χ : ℝ}
  (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ)
  (A : CompactActualForestPacking W)

local notation "P" => A.packing

/-- One original clearance clock retains the true old sources and the
locally uniform value of the actual nearest signed parent. Selections
used to identify the constant remain internal to that identity proof. -/
theorem CompactActualForestPacking.exists_mixed_parent_clearance_packet
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hB : ∀ n,(u n).energy ≤ B)
    (inner parent : Fin A.size)
    (hNear : immediateNativeAncestor P inner parent)
    (hPlane : (A.actual.shapes.shape inner).edge = none)
    {top : Bool} (hDisc : (A.actual.shapes.shape parent).edge = some top)
    {site : ℂ} (hHeight : site.im = 0)
    (hAt : Tendsto (fun n ↦ ((P).center inner n-(P).center parent n)/
      ((P).scale parent n:ℂ)) atTop (𝓝 site)) :
    let root := A.payload.root inner
    let s := W.ordered.centre root.1 ∘ A.τ ∘ A.retains.select
    let offset := compactMixedBoundaryOffsetEmbedding top
      (if top then Complex.I else -Complex.I)
    A.payload.root parent = root ∧ root.2.val.2 = (if top then 1 else 0) ∧
      ∃ (d : ℕ → ℝ) (sel : ℕ → ℕ)
        (points : Fin A.size → Option ℂ) (F₀ Z : Finset ℂ),
        (∀ n,0 < d n) ∧ Tendsto d atTop (𝓝 0) ∧
        (∀ᶠ n in atTop,d n = cylindricalSphereClearance top ((P).center inner n)) ∧
        Tendsto (fun n ↦ (P).scale inner n/d n) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ d n/(P).scale parent n) atTop (𝓝 0) ∧
        StrictMono sel ∧ StrictMono ((P).subsequence ∘ sel) ∧
        (∀ j,IntermediateLensOldChart ((P).center inner ∘ sel) ((P).center j ∘ sel)
          (d ∘ sel) ((P).scale j ∘ sel) ((P).attachment j) (points j)) ∧
        (∀ z,z ∈ F₀ ↔ ∃ j,points j = some z) ∧
        (∀ z,z ∈ Z ↔ offset z ∈ F₀) ∧ (Z : Set ℂ) ⊆ HP ∧
        (P).map parent site ∈ (if top then L₁ else L₀) ∧
        (∀ T,IsCompact T → Disjoint T (F₀ : Set ℂ) → ∀ k : ℕ,∀ᶠ n in atTop,
          Disjoint (physicalBubbleFootprint ((P).center inner (sel n)) (d (sel n)) T)
            (oldNativeTrimUnion (P).center (P).scale (P).domain (P).attachment (sel n) k)) ∧
        TendstoLocallyUniformlyOn
          (fun n z ↦ selectedBubbleWindowMap u ((P).subsequence ∘ sel) (s ∘ sel) n
            (boundarySourceAffine top root.2.val
              (planeRescale (compactSignedNeckCenter top root.2.val
                ((P).center inner (sel n)-(s (sel n):ℂ))) (d (sel n)) z)))
          (fun _ ↦ (P).map parent site) atTop (HP \ (Z : Set ℂ)) := by
  dsimp only
  let root := A.payload.root inner
  let s := W.ordered.centre root.1 ∘ A.τ ∘ A.retains.select
  let q := root.2.val
  let c₀ n := (P).center inner n-(s n:ℂ)
  have hOrder (i j : Fin (W.length+1)) (hij : i < j) :
      Tendsto (fun n ↦ W.ordered.centre j (A.τ n)-W.ordered.centre i (A.τ n))
        atTop atTop :=
    (W.ordered.divergence i j hij).comp A.strict.tendsto_atTop
  have hRoot : A.payload.root parent = A.payload.root inner :=
    A.actual.shapes.anchors.root_eq_of_relative hOrder W.site_injective hAt hNear.1.choose_spec.2.2
  obtain ⟨c,d,hC,_hc,hSide,hd,hd₀,hClear,hSmall,hBelow,_hAncestor⟩ :=
    native_actual_real_parent_clearance A.actual hPlane hDisc hNear hHeight hAt
  have hC₀ : c₀ = c := by
    funext n
    change (P).center inner n-(s n:ℂ) = c n
    rw [congrFun hC n]
    dsimp only [s,root,Function.comp_apply]
    abel
  have hD : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top ((P).center inner n) := by
    filter_upwards [hClear] with n hn
    rw [congrFun hC n]
    cases top <;> simpa [cylindricalSphereClearance,Complex.add_im] using hn
  have hD₀ : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (c₀ n) := by
    simpa only [hC₀] using hClear
  have hData := A.local_datum F b rfl root.1 q
  have hEnergy : ∀ᶠ n in atTop,(u ((P).subsequence n)).energy ≤ B :=
    Eventually.of_forall fun _ ↦ hB _
  obtain ⟨sel,points,F₀,Z,m,hSel,hOriginal,hSources,hPhysical,hSigned,hZ,hm,hOld,hUniform⟩ :=
    compact_original_mixed_clearance_locally_uniform_with_ancestors
      A.gap A.payload A.retains A.maximal A.actual inner top hL hU
      (show (0:ℝ) ≤ 1 by norm_num) (F.family.exact_negative b) (F.family.exact_positive b)
      hSide hData hd hd₀ hD hSmall (hNear.lens_below_all hBelow) hEnergy
  obtain ⟨ν,r₀,_midChild,hν,hr₀,_hMid,hNarrow,_hWide⟩ :=
    compact_boundary_root_mixed_intermediary_rays u ((P).subsequence ∘ sel) (s ∘ sel)
      top hSide (c₀ ∘ sel) (hSel.tendsto_atTop.eventually hD₀) Z
      (fun z hz ↦ hUniform.tendsto_at hz)
  let ξ₀ := sel ∘ ν
  have hξ₀ : StrictMono ξ₀ := hSel.comp hν
  obtain ⟨κ,k,hκ,_hStrict,hk,hSign⟩ :=
    exists_common_native_plane_scale_orientation (ι := Unit) ((P).strict.comp hξ₀)
      (fun _ ↦ (P).scale inner ∘ ξ₀)
      (fun _ ↦ hξ₀.tendsto_atTop.eventually ((P).scale_nonzero inner))
  let ξ := ξ₀ ∘ κ
  have hξ : StrictMono ξ := hξ₀.comp hκ
  have hDom : (P).domain inner = univ :=
    (A.actual.shapes.shape inner).domain_eq.trans (congrArg compactRootDomain hPlane)
  obtain ⟨hChild,rChild,hIn⟩ :=
    packed_interior_child_abs_ray_of_actual_domain
      (A.payload.terminal inner) hDom ((A.actual.maps inner).refine hξ)
      (hξ.tendsto_atTop.eventually ((P).scale_nonzero inner)) (s ∘ ξ) (hk ()) (hSign ())
  let Qx := A.payload.refineOriginal ξ hξ
  let Rx := A.retains.refineOriginal ξ hξ
  let Px := (P).refineOriginal ξ hξ
  let ρ n := d (ξ n)/4
  have hρ (n : ℕ) : 0 < ρ n := div_pos (hd (ξ n)) (by norm_num)
  have hρ₀ : Tendsto ρ atTop (𝓝 0) := by
    simpa only [ρ,Function.comp_apply,zero_div] using (hd₀.comp hξ.tendsto_atTop).div_const (4:ℝ)
  have hAbs : Tendsto (fun n ↦ |(P).scale inner (ξ n)|/d (ξ n)) atTop (𝓝 0) := by
    have h := (hSmall.comp hξ.tendsto_atTop).abs
    rw [abs_zero] at h
    refine h.congr fun n ↦ ?_
    change |(P).scale inner (ξ n)/d (ξ n)| = |(P).scale inner (ξ n)|/d (ξ n)
    rw [abs_div,abs_of_pos (hd (ξ n))]
  have hRatio : RadialBelow (fun n ↦ |Px.scale inner n|) ρ := by
    have h := hAbs.mul_const (4:ℝ)
    rw [zero_mul] at h
    refine h.congr fun n ↦ ?_
    change |(P).scale inner (ξ n)|/d (ξ n)*4 =
      |(P).scale inner (ξ n)|/(d (ξ n)/4)
    rw [div_div_eq_mul_div]
    ring
  have hParentRatio : Tendsto (fun n ↦ d (ξ n)/|(P).scale parent (ξ n)|) atTop (𝓝 0) := by
    have h := (hBelow.comp hξ.tendsto_atTop).abs
    rw [abs_zero] at h
    refine h.congr fun n ↦ ?_
    change |d (ξ n)/(P).scale parent (ξ n)| = d (ξ n)/|(P).scale parent (ξ n)|
    rw [abs_div,abs_of_pos (hd (ξ n))]
  have hCap : ∀ᶠ n in atTop,ρ n ≤ (1:ℝ)*|Px.scale parent n| := by
    filter_upwards [hParentRatio.eventually (Iio_mem_nhds zero_lt_one),
      hξ.tendsto_atTop.eventually ((P).scale_nonzero parent)] with n hn hne
    have hLt : d (ξ n) < |(P).scale parent (ξ n)| := by
      simpa only [one_mul] using (div_lt_iff₀ (abs_pos.2 hne)).1 hn
    change d (ξ n)/4 ≤ 1*|(P).scale parent (ξ n)|
    linarith [hd (ξ n)]
  have hNearX : immediateNativeAncestor Px inner parent :=
    (immediateNativeAncestor_refineOriginal_iff P hξ inner parent).2 hNear
  have hBall : ∀ᶠ n in atTop,ball (c₀ (ξ n)) (ρ n) ⊆ OpenC :=
    hξ.tendsto_atTop.eventually
      (compact_boundary_root_mixed_inner_ball_open top hd hd₀ hD₀)
  have hIn' (t : ℝ) (ht : rChild ≤ t) :
      Tendsto (fun n ↦ selectedBubbleWindowMap u ((P).subsequence ∘ ξ) (s ∘ ξ) n
        (L (c₀ (ξ n)+((|(P).scale inner (ξ n)| * t:ℝ):ℂ))))
        atTop (𝓝 ((P).map inner ((k ()*t:ℝ):ℂ))) := by
    refine (hIn t ht).congr' ?_
    filter_upwards [hξ.tendsto_atTop.eventually ((P).scale_nonzero inner)] with n hn
    simp only [c₀,actualPackedBoundaryWidth,Function.comp_apply,ite_eq_right hn]
  obtain ⟨_α,_hα,_hOrig,⟨chain⟩⟩ :=
    compact_actual_maximal_interior_physical_neck_chain
      A.gap Qx Rx A.maximal (A.actual.refineOriginal hξ)
      (show (0:ℝ) ≤ 1 by norm_num) (F.family.exact_negative b) (F.family.exact_positive b)
      inner (ρ := ρ) (Eventually.of_forall hρ) hρ₀ hRatio
      (.inr ⟨parent,hNearX,1,hCap⟩) hBall
      (hξ.tendsto_atTop.eventually hData) (hξ.tendsto_atTop.eventually hEnergy)
      (parent := fun _ ↦ m) tendsto_const_nhds hChild hr₀
      (fun t ht ↦ (hNarrow t ht).comp hκ.tendsto_atTop) hIn'
  have hNative : (A.payload.terminal inner).payload.attachmentValue = (P).map parent site :=
    (compact_actual_sphere_to_nearest_packed_disc_real_mark
      A.gap A.payload A.retains A.maximal A.actual hL hU
      (show (0:ℝ) ≤ 1 by norm_num) (F.family.exact_negative b) (F.family.exact_positive b)
      inner parent hNear hRoot.symm hPlane hDisc hHeight hAt hData hEnergy).2.2
  have hMiddle : m = (P).map parent site := chain.mark_eq.symm.trans hNative
  rw [hMiddle] at hm hUniform
  exact ⟨hRoot,hSide,d,sel,points,F₀,Z,hd,hd₀,hD,hSmall,hBelow,
    hSel,hOriginal,hSources,hPhysical,hSigned,hZ,hm,hOld,hUniform⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_mixed_parent_clearance_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_mixed_parent_clearance_packet
