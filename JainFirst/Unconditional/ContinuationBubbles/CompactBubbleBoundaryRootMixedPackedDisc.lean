module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedNativeMatch
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedPackedGeometry
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOriginalRootSphereRays
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonSign
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassPackedRays
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestRootClearance

/-! Compact mixed nearest physical edge: a planar child attaches at
the true real coordinate of its own packed signed-disc parent. The
same actual clearance mechanism handles the original level and this
represented ancestor; the latter retains its original signed width. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StripCompactness StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ : ℝ} {N₀ N nLevels : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

theorem compact_actual_sphere_to_nearest_packed_disc_real_mark
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (inner outer : Fin N)
    (hNear : immediateNativeAncestor P inner outer)
    (hRoots : Q.root inner = Q.root outer)
    (hPlane : (oldActual.shapes.shape inner).edge = none)
    {top : Bool} (hDisc : (oldActual.shapes.shape outer).edge = some top)
    {z : ℂ} (hz : z.im = 0)
    (hAt : Tendsto (fun n ↦ (P.center inner n-P.center outer n)/(P.scale outer n:ℂ)) atTop (𝓝 z))
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B) :
    z ∈ P.attachment outer ∧ z ∈ P.domain outer ∧
      (Q.terminal inner).payload.attachmentValue = P.map outer z := by
  obtain ⟨z₀,hz₀,hAt₀,_⟩ := hNear.1
  have hzAttach : z ∈ P.attachment outer := (native_attachment_coordinate_unique P hAt₀ hAt) ▸ hz₀
  have hDomOut : P.domain outer = HP := by
    simpa only [hDisc,compactRootDomain] using (oldActual.shapes.shape outer).domain_eq
  have hDomIn : P.domain inner = univ := by
    simpa only [hPlane,compactRootDomain] using (oldActual.shapes.shape inner).domain_eq
  refine ⟨hzAttach,by rw [hDomOut]; exact hz.ge,?_⟩
  let root := Q.root inner
  let p₀ := p root
  let s := a (level root) ∘ R.select
  let c (n : ℕ) := P.center inner n-(s n:ℂ)
  let b (n : ℕ) := compactSignedNeckCenter top p₀ (c n)
  let A := boundarySourceAffine top p₀
  let W := actualPackedBoundaryWidth (P.scale outer)
  have anchor : NativeAffineRootAnchor s (P.center outer) (P.scale outer) p₀ := by
    simpa only [s,p₀,root,hRoots] using oldActual.shapes.anchors.anchor outer
  obtain ⟨hEdge,_,_,hW,hW₀,_,hSign⟩ :=
    (oldActual.shapes.shape outer).signed_neck_anchor hDisc anchor
  have hAxis := (oldActual.shapes.shape outer).literalEdge top hDisc
  obtain ⟨hProj,hProjRel,hDsmall⟩ :=
    compact_boundary_root_mixed_packed_projection top hEdge s (P.center inner)
      (P.center outer) (P.scale outer) hAxis (hSign.mono fun _ hh ↦ hh.2) hz hAt
  have hProjIm : ∀ᶠ n in atTop,(LInv (A (b n))+(s n:ℂ)).im = (P.center outer n).im := by
    filter_upwards [hProj,hAxis] with n hn hm
    exact hn.trans hm.symm
  have hParents (S : Set ℂ) (hS : S = HP)
      (T : FrozenPayloadOnChart (D' root) p₀ L₀ L₁ univ (P.map outer) S)
      (hRead : NativePhysicalAffineMapReadback u P.subsequence (P.center outer) (P.scale outer)
        (P.map outer) S (P.attachment outer)) :
      P.map outer z ∈ (if top then L₁ else L₀) ∧
      Tendsto (fun t : ℝ ↦ P.map outer (z+(t:ℂ))) (𝓝[>] (0:ℝ)) (𝓝 (P.map outer z)) ∧
      ∃ U > 0, ∀ t ∈ Ioo (0:ℝ) U, Tendsto (fun n ↦ selectedBubbleWindowMap u P.subsequence s n
        (A (b n+((W n*t:ℝ):ℂ)))) atTop (𝓝 (P.map outer (z+(t:ℂ)))) := by
    subst S
    exact packed_boundary_parent_signed_ray_to_filled_mark T hEdge s hRead hProjIm
      (P.scale_nonzero outer) (hSign.mono fun _ hh ↦ hh.2) hz hProjRel
  have T : FrozenPayloadOnChart (D' root) p₀ L₀ L₁ univ (P.map outer) (P.domain outer) := by
    simpa only [root,p₀,hRoots] using Q.terminal outer
  obtain ⟨hx,hParent,t₀,ht₀,hParVal⟩ := hParents _ hDomOut T (oldActual.maps outer)
  let β : ℝ := t₀/2
  have hβ : 0 < β := half_pos ht₀
  let ρ (n : ℕ) := β*W n
  have hρ (n : ℕ) : 0 < ρ n := mul_pos hβ (hW n)
  have hρ₀ : Tendsto ρ atTop (𝓝 0) := by simpa only [mul_zero] using hW₀.const_mul β
  obtain ⟨d,hd,hd₀,hD,hεD⟩ := native_boundary_root_sphere_has_clearance_scale
    (oldActual.shapes.anchors.anchor inner) hEdge
    ((oldActual.shapes.shape inner).planeClearance hPlane) (P.scale_nonzero inner)
  have hdρ : RadialBelow d ρ := by
    have hh := hDsmall.div_const β
    rw [zero_div] at hh
    refine hh.congr' ?_
    filter_upwards [hD] with n hn
    change cylindricalSphereClearance top (P.center inner n)/W n/β = d n/(β*W n)
    rw [hn,div_div,mul_comm (W n) β]
  have hOuter (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      Tendsto (fun n ↦ selectedBubbleWindowMap u P.subsequence s n
        (A (b n+((ρ n*t:ℝ):ℂ)))) atTop (𝓝 (P.map outer (z+((β*t:ℝ):ℂ)))) := by
    have hQ : β*t ∈ Ioo (0:ℝ) t₀ := by
      refine ⟨mul_pos hβ ht.1,?_⟩
      have hh := mul_le_mul_of_nonneg_left ht.2 hβ.le
      simp only [mul_one] at hh
      exact hh.trans_lt (half_lt_self ht₀)
    refine (hParVal (β*t) hQ).congr fun n ↦ ?_
    rw [show W n*(β*t) = ρ n*t by dsimp [ρ]; ring]
  have hParScale : Tendsto (fun t : ℝ ↦ β*t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · have hcont : Continuous fun t : ℝ ↦ β*t := by fun_prop
      simpa only [mul_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos hβ ht
  obtain ⟨τ,k,hτ,_,hk,hOrientation⟩ :=
    exists_common_native_plane_scale_orientation (ι := Unit) P.strict
      (fun _ ↦ P.scale inner) (fun _ ↦ P.scale_nonzero inner)
  let ht := hτ.tendsto_atTop
  let Qτ := Q.refineOriginal τ hτ
  let Rτ := R.refineOriginal τ hτ
  let actualτ := oldActual.refineOriginal hτ
  let ε := actualPackedBoundaryWidth (P.scale inner) ∘ τ
  have he : ∀ᶠ n in atTop, ε n = |P.scale inner (τ n)| :=
    (ht.eventually (P.scale_nonzero inner)).mono fun n hn ↦ by
      simp only [ε,Function.comp_apply,actualPackedBoundaryWidth,ite_eq_right hn]
  have hRatio : RadialBelow ε (fun n ↦ d (τ n)/4) := by
    have hh := (hεD.comp ht).mul_const (4:ℝ)
    rw [zero_mul] at hh
    refine hh.congr' ?_
    filter_upwards [he] with n hn
    change (|P.scale inner (τ n)|/d (τ n))*4 = ε n/(d (τ n)/4)
    rw [show ε n = |P.scale inner (τ n)| from hn,div_div_eq_mul_div]
    ring
  obtain ⟨hChild,R₀,hIn⟩ := packed_interior_child_abs_ray_of_actual_domain (Q.terminal inner) hDomIn
    (actualτ.maps inner) (ht.eventually (P.scale_nonzero inner)) (s ∘ τ) (hk ()) (hOrientation ())
  have hHierarchy :
      (¬∃ j, NativeAffineParent (fun j ↦ P.center j ∘ τ) (fun j ↦ P.scale j ∘ τ) P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor (P.refineOriginal τ hτ) inner j ∧
        ∃ V : ℝ, ∀ᶠ n in atTop, ρ (τ n) ≤ V * |P.scale j (τ n)| := by
    refine .inr ⟨outer,(immediateNativeAncestor_refineOriginal_iff P hτ inner outer).2 hNear,
      β,?_⟩
    filter_upwards [ht.eventually hSign] with n hn
    change β*W (τ n) ≤ β*|P.scale outer (τ n)|
    rw [show W (τ n) = |P.scale outer (τ n)| from hn.1]
  exact compact_boundary_root_mixed_native_marks_equal g Qτ Rτ hMax actualτ inner top
    hL hU hCut hNeg hPos hEdge (ht.eventually hData) (ht.eventually hB)
    (fun n ↦ hd (τ n)) (fun n ↦ hρ (τ n)) (hd₀.comp ht) (hρ₀.comp ht)
    hRatio (hdρ.comp ht) hHierarchy he (ht.eventually hD) hx (hParent.comp hParScale) hChild hIn
    (fun t ht' ↦ (hOuter t ht').comp ht)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_actual_sphere_to_nearest_packed_disc_real_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_actual_sphere_to_nearest_packed_disc_real_mark
