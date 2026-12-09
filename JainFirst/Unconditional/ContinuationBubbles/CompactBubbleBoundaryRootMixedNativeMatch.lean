module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedLensAncestors
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedIntermediary
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedRays
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedWideChain
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorPhysicalChain
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestRootLevelOuterRayShape
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestOldBandRoles
import all JainFirst.StripCompactnessRescaling

/-! Compact original boundary-root sphere: identify the actual sphere
mark with the actual filled-level mark across the finite radial
bands around the genuine clearance. Both sides include genuine old
occupied radii and use only clean compact tests for maximality. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StableExtraction StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12800000
set_option maxRecDepth 8192

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ : ℝ} {N₀ N nLevels : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

/-- On mixed compact root rays, both finite physical sides of the actual
clearance fence are connected to the same constant signed intermediary.
This consequence retains the original frozen root and literal clock. -/
theorem compact_boundary_root_mixed_native_marks_equal
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (inner : Fin N) (top : Bool)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (hEdge : (p (Q.root inner)).2 = if top then 1 else 0)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    {ε d ρ : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hρ : ∀ n, 0 < ρ n)
    (hd₀ : Tendsto d atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hεD : RadialBelow ε (fun n ↦ d n/4)) (hdρ : RadialBelow d ρ)
    (hHierarchy :
      (¬∃ j, NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P inner j ∧
        ∃ U : ℝ, ∀ᶠ n in atTop, ρ n ≤ U * |P.scale j n|)
    (he : ∀ᶠ n in atTop, ε n = |P.scale inner n|)
    (hD : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (P.center inner n))
    {x : X} (hx : x ∈ if top then L₁ else L₀)
    {parent child : ℝ → X} {rChild : ℝ}
    (hParent : Tendsto parent (𝓝[>] (0:ℝ)) (𝓝 x))
    (hChild : Tendsto child atTop (𝓝 (Q.terminal inner).payload.attachmentValue))
    (hIn : let s := a (level (Q.root inner)) ∘ R.select
      ∀ t ≥ rChild, Tendsto (fun n ↦ selectedBubbleWindowMap u P.subsequence s n
        (L (P.center inner n-(s n:ℂ)+((ε n*t:ℝ):ℂ)))) atTop (𝓝 (child t)))
    (hOut : let s := a (level (Q.root inner)) ∘ R.select
      let p₀ := p (Q.root inner)
      ∀ t ∈ Ioc (0:ℝ) 1, Tendsto (fun n ↦ selectedBubbleWindowMap u P.subsequence s n
        (boundarySourceAffine top p₀
          (compactSignedNeckCenter top p₀ (P.center inner n-(s n:ℂ))+((ρ n*t:ℝ):ℂ))))
        atTop (𝓝 (parent t))) :
    (Q.terminal inner).payload.attachmentValue = x := by
  let root := Q.root inner
  let p₀ := p root
  let s := a (level root) ∘ R.select
  let c (n : ℕ) := P.center inner n-(s n:ℂ)
  let b (n : ℕ) := compactSignedNeckCenter top p₀ (c n)
  let d₄ (n : ℕ) := d n/4
  have hc : Tendsto c atTop (𝓝 (Complex.equivRealProdCLM.symm p₀)) :=
    (oldActual.shapes.anchors.anchor inner).1
  have hb : Tendsto b atTop (𝓝 0) := compactSignedNeckCenter_tendsto top hc
  have hD' : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c n) := by
    filter_upwards [hD] with n hn
    cases top <;> simpa [c,cylindricalSphereClearance] using hn
  have hInner : Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have hh := (show Tendsto (fun n ↦ ε n/(d n/4)) atTop (𝓝 0) from hεD).div_const (4:ℝ)
    rw [zero_div] at hh
    refine hh.congr' ?_
    filter_upwards [he] with n hn
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (hd n),← hn,div_div]
    rw [show d n / 4 * 4 = d n by ring]
  have hC (j : Fin N) : ∀ᶠ n in atTop, (P.center j n).im ∈ Icc (0:ℝ) 1 := by
    filter_upwards [(oldActual.shapes.shape j).eventually_local_center_in_strip (fun _ ↦ 0)
      (P.scale_nonzero j)] with n hn
    simpa [complexStrip] using hn
  have hHierarchy' :
      (¬∃ j, NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P inner j ∧
        ∃ γ > 0, ∀ᶠ n in atTop, γ*ρ n ≤ |P.scale j n| := by
    rcases hHierarchy with h | ⟨j,hj,U,hU⟩
    · exact .inl h
    · let V := max U 1
      have hV : 0 < V := zero_lt_one.trans_le (le_max_right _ _)
      refine .inr ⟨j,hj,V⁻¹,inv_pos.2 hV,?_⟩
      filter_upwards [hU] with n hn
      rw [←div_eq_inv_mul,div_le_iff₀ hV,mul_comm]
      exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hOutBound (j : Fin N) (hj : NativeAffineParent P.center P.scale P.attachment inner j) :
      ∃ U : ℝ, ∀ᶠ n in atTop, ρ n ≤ U*|P.scale j n| := by
    obtain ⟨γ,hγ,hn⟩ := native_ancestor_outer_width_of_nearest_bound hHierarchy' j hj
    refine ⟨γ⁻¹,?_⟩
    filter_upwards [hn] with n hp
    rw [←div_eq_inv_mul,le_div_iff₀ hγ,mul_comm]
    exact hp
  have hAncestor (j : Fin N) (hj : NativeAffineParent P.center P.scale P.attachment inner j) :
      Tendsto (fun n ↦ d n/P.scale j n) atTop (𝓝 0) := by
    obtain ⟨U,hU⟩ := hOutBound j hj
    exact tendsto_interior_ghost_under_signed_outer_width hd hρ (P.scale_nonzero j) hdρ hU
  obtain ⟨τ,F,hτ,hF,hLens⟩ :=
    exists_compact_boundary_root_mixed_clearance_lens_with_ancestors top P.center P.scale P.domain P.attachment
      inner hd hD hC P.scale_nonzero P.domain_closed hInner (P.pair inner) hAncestor
  let Qt := Q.refineOriginal τ hτ
  let Rt := R.refineOriginal τ hτ
  have hAd (j : Fin N) (z : ℂ) (hz : z ∈ P.attachment j)
      (hZ : Tendsto (fun n ↦ (P.center inner (τ n)-P.center j (τ n))/(P.scale j (τ n):ℂ))
        atTop (𝓝 z))
      (hs : Tendsto (fun n ↦ P.scale inner (τ n)/P.scale j (τ n)) atTop (𝓝 0)) :
      Tendsto (fun n ↦ d (τ n)/P.scale j (τ n)) atTop (𝓝 0) := by
    exact (hAncestor j (nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hτ
      ⟨z,hz,hZ,hs⟩)).comp hτ.tendsto_atTop
  have hCentre (n : ℕ) : (s n : ℂ)+c n = P.center inner n := by dsimp [c]; abel
  have hPivot := compact_boundary_root_mixed_pivot_at_clearance top p₀ hEdge s hd hD'
  simp only [hCentre] at hPivot
  obtain ⟨κ,m,hκ,_,hm,hVal⟩ :=
    compact_boundary_root_mixed_intermediary_values g Qt Rt hMax (oldActual.refineOriginal hτ)
      inner top hL hU hCut hNeg hPos hEdge (hτ.tendsto_atTop.eventually hData)
      (c := b ∘ τ) (d := d ∘ τ) (hb.comp hτ.tendsto_atTop)
      (fun _ ↦ compactSignedNeckCenter_real _ _ _) (fun n ↦ hd (τ n)) (hd₀.comp hτ.tendsto_atTop)
      (hPivot.comp hτ.tendsto_atTop) (hInner.comp hτ.tendsto_atTop)
      hAd F hF hLens (hτ.tendsto_atTop.eventually hB)
  let ν := τ ∘ κ
  have hν : StrictMono ν := hτ.comp hκ
  obtain ⟨ψ,r₀,middle,hψ,hr₀,hMiddle,hMidIn,hMidOut⟩ :=
    compact_boundary_root_mixed_intermediary_rays u (P.subsequence ∘ ν) (s ∘ ν) top hEdge
      (c ∘ ν) (hν.tendsto_atTop.eventually hD') F hVal
  let χ := ν ∘ ψ
  have hχ : StrictMono χ := hν.comp hψ
  let ht := hχ.tendsto_atTop
  let Qχ := Q.refineOriginal χ hχ
  let Rχ := R.refineOriginal χ hχ
  let actualχ := oldActual.refineOriginal hχ
  have hOutBoundχ (j : Fin N) (hj : NativeAffineParent (fun j ↦ P.center j ∘ χ)
      (fun j ↦ P.scale j ∘ χ) P.attachment inner j) :
      ∃ U : ℝ, ∀ᶠ n in atTop, ρ (χ n) ≤ U*|P.scale j (χ n)| := by
    obtain ⟨U,hU⟩ := hOutBound j (nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hχ hj)
    exact ⟨U,ht.eventually hU⟩
  have hHierarchyD :
      (¬∃ j, NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P inner j ∧
        ∃ U : ℝ, ∀ᶠ n in atTop, d₄ n ≤ U * |P.scale j n| := by
    rcases hHierarchy with h | ⟨j,hj,U,hU⟩
    · exact .inl h
    · refine .inr ⟨j,hj,U,?_⟩
      filter_upwards [hdρ.eventually (Iio_mem_nhds zero_lt_one),hU] with n h hn
      have h' : d n < ρ n := by simpa only [one_mul] using (div_lt_iff₀ (hρ n)).1 h
      exact ((show d₄ n ≤ d n by dsimp [d₄]; linarith [hd n]).trans h'.le).trans hn
  have hHierarchyχ := native_ghost_hierarchy_refineOriginal P hχ inner hHierarchyD
  have hd₄ (n : ℕ) : 0 < d₄ n := div_pos (hd n) (by norm_num)
  have hd₄₀ : Tendsto d₄ atTop (𝓝 0) := by simpa only [zero_div] using hd₀.div_const (4:ℝ)
  have hRat : RadialBelow (fun n ↦ |P.scale inner (χ n)|) (d₄ ∘ χ) := by
    refine (hεD.comp ht).congr' ?_
    filter_upwards [ht.eventually he] with n hn
    simp only [Function.comp_apply,hn,d₄]
  have hSmallClear := ht.eventually (compact_boundary_root_mixed_inner_ball_open top hd hd₀ hD')
  have hIn' (t : ℝ) (ht' : rChild ≤ t) :
      Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ χ) (s ∘ χ) n
        (L (c (χ n)+((|P.scale inner (χ n)| *t:ℝ):ℂ)))) atTop (𝓝 (child t)) := by
    refine ((hIn t ht').comp ht).congr' ?_
    filter_upwards [ht.eventually he] with n hn
    simp only [Function.comp_def,selectedBubbleWindowMap_eq,c,s,root,hn]
  obtain ⟨_,_,_,⟨chain⟩⟩ :=
    compact_actual_maximal_interior_physical_neck_chain g Qχ Rχ hMax actualχ hCut hNeg hPos
      inner (ρ := d₄ ∘ χ) (Eventually.of_forall fun n ↦ hd₄ (χ n)) (hd₄₀.comp ht)
      hRat hHierarchyχ hSmallClear (ht.eventually hData) (ht.eventually hB)
      tendsto_const_nhds hChild hr₀ hMidIn hIn'
  have hOutMark : x = m :=
    compact_boundary_root_mixed_wide_marks_equal g Qχ Rχ hMax actualχ inner top
      hL hU hCut hNeg hPos hEdge (ht.eventually hData) (ht.eventually hB)
      (fun n ↦ hd (χ n)) (fun n ↦ hρ (χ n)) (hd₀.comp ht) (hρ₀.comp ht)
      (hdρ.comp ht) hOutBoundχ (ht.eventually hD) (hInner.comp ht) hx hm
      hParent hMiddle (fun t ht' ↦ (hOut t ⟨ht'.1,ht'.2.le⟩).comp ht) hMidOut
  exact chain.mark_eq.trans hOutMark.symm

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mixed_native_marks_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mixed_native_marks_equal
