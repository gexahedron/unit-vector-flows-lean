module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedOuterGap
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedWideReadout
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorLiteralWidths
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostNearestGeometry

/-! Finite signed wide bands of a compact boundary-root sphere.
Actual occupied old distances give finite bypass marks. Actual
successive gaps have clean original mass by maximality. Their finite
composition connects the boundary ray of the true clearance to the
original outer bound without assuming any whole-annular energy. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12800000
set_option maxRecDepth 8192
set_option Elab.async false

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ : ℝ} {N₀ N nLevels : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

theorem compact_boundary_root_mixed_wide_marks_equal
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
    {d ρ : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hρ : ∀ n, 0 < ρ n)
    (hd₀ : Tendsto d atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : RadialBelow d ρ)
    (hAncestor : ∀ j, NativeAffineParent P.center P.scale P.attachment inner j →
      ∃ U : ℝ, ∀ᶠ n in atTop, ρ n ≤ U * |P.scale j n|)
    (hClear : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (P.center inner n))
    (hInner : Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0))
    {x y : X} (hx : x ∈ if top then L₁ else L₀) (hy : y ∈ if top then L₁ else L₀)
    {parent child : ℝ → X}
    (hParent : Tendsto parent (𝓝[>] (0:ℝ)) (𝓝 x)) (hChild : Tendsto child atTop (𝓝 y))
    (hOut : let s := a (level (Q.root inner)) ∘ R.select
      let p₀ := p (Q.root inner)
      ∀ t ∈ Ioo (0:ℝ) 1, Tendsto (fun n ↦ selectedBubbleWindowMap u P.subsequence s n
        (boundarySourceAffine top p₀
          (compactSignedNeckCenter top p₀ (P.center inner n-(s n:ℂ))+((ρ n*t:ℝ):ℂ))))
        atTop (𝓝 (parent t)))
    (hIn : let s := a (level (Q.root inner)) ∘ R.select
      let p₀ := p (Q.root inner)
      ∀ t > 0, Tendsto (fun n ↦ selectedBubbleWindowMap u P.subsequence s n
        (boundarySourceAffine top p₀
          (compactSignedNeckCenter top p₀ (P.center inner n-(s n:ℂ))+((d n*t:ℝ):ℂ))))
        atTop (𝓝 (child t))) :
    x = y := by
  classical
  let root := Q.root inner
  let p₀ := p root
  let s := a (level root) ∘ R.select
  let c₀ (n : ℕ) := P.center inner n-(s n:ℂ)
  let c (n : ℕ) := compactSignedNeckCenter top p₀ (c₀ n)
  have hc : Tendsto c atTop (𝓝 0) :=
    compactSignedNeckCenter_tendsto top (oldActual.shapes.anchors.anchor inner).1
  have hClear₀ : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c₀ n) := by
    filter_upwards [hClear] with n hn
    cases top <;> simpa [c₀,cylindricalSphereClearance] using hn
  obtain ⟨τ,k,w,_old,hτ,_,hk,hw,hw₀,hwFirst,hwLast,_hDist,hRad,hGap⟩ :=
    exists_fin_ordered_literal_native_radial_widths P.center inner hd hρ hd₀ hρ₀ hRatio P.strict
  let J := {i : Fin (k+1) // i ≠ 0 ∧ i ≠ Fin.last k}
  let _ : Fintype J := Fintype.ofFinite _
  let Qτ := Q.refineOriginal τ hτ
  let Rτ := R.refineOriginal τ hτ
  have hAncτ (j : J) (i : Fin N) (hi : NativeAffineParent (fun j ↦ P.center j ∘ τ)
      (fun j ↦ P.scale j ∘ τ) P.attachment inner i) :
      Tendsto (fun n ↦ w j.1 n/P.scale i (τ n)) atTop (𝓝 0) := by
    obtain ⟨U,hU⟩ := hAncestor i
      (nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner i) hτ hi)
    have hGap' := hRad j.1 (Fin.last k) (lt_of_le_of_ne (Fin.le_last _) j.2.2)
    rw [hwLast] at hGap'
    exact tendsto_interior_ghost_under_signed_outer_width (hw j.1) (fun n ↦ hρ (τ n))
      (hτ.tendsto_atTop.eventually (P.scale_nonzero i)) hGap' (hτ.tendsto_atTop.eventually hU)
  have hBelow (j : Fin (k+1)) (hj : j ≠ 0) : RadialBelow (d ∘ τ) (w j) := by
    rw [← hwFirst]
    exact hRad 0 j (Fin.pos_iff_ne_zero.2 hj)
  obtain ⟨κ,xMid,rayMid,hκ,_,hMid⟩ := exists_compact_boundary_root_mixed_wide_band_rays
    g Qτ Rτ hMax (oldActual.refineOriginal hτ) inner top hL hU hCut hNeg hPos hEdge
    (hτ.tendsto_atTop.eventually hData) (hτ.tendsto_atTop.eventually hB)
    (fun n ↦ hd (τ n)) (hτ.tendsto_atTop.eventually hClear) (hInner.comp hτ.tendsto_atTop)
    (fun j : J ↦ w j.1) (fun j ↦ hw j.1) (fun j ↦ hw₀ j.1) (fun j ↦ hBelow j.1 j.2.1) hAncτ
  let sel := τ ∘ κ
  have hSel : StrictMono sel := hτ.comp hκ
  let ht := hSel.tendsto_atTop
  let QS := Q.refineOriginal sel hSel
  let RS := R.refineOriginal sel hSel
  let AS := oldActual.refineOriginal hSel
  have h0L : (0 : Fin (k+1)) ≠ Fin.last k := fun he ↦ (Nat.ne_of_gt hk) (congrArg Fin.val he).symm
  have hNode (j : Fin (k+1)) : ∃ (v : X) (ray : ℝ → X),
      v ∈ (if top then L₁ else L₀) ∧ (j ≠ 0 → Tendsto ray (𝓝[>] (0:ℝ)) (𝓝 v)) ∧
        (j ≠ Fin.last k → Tendsto ray atTop (𝓝 v)) ∧
        (∀ t > 0, (j = Fin.last k → t < 1) →
          Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ sel) (s ∘ sel) n
            (boundarySourceAffine top p₀ (c (sel n)+((w j (κ n)*t:ℝ):ℂ)))) atTop (𝓝 (ray t))) ∧
        (j = 0 → v = y) ∧ (j = Fin.last k → v = x) := by
    by_cases h0 : j = 0
    · subst j
      refine ⟨y,child,hy,fun h ↦ (h rfl).elim,fun _ ↦ hChild,?_,fun _ ↦ rfl,fun h ↦ (h0L h).elim⟩
      intro t ht' _
      simpa only [hwFirst,sel,selectedBubbleWindowMap_eq,c,c₀,s,p₀,root,Function.comp_def] using (hIn t ht').comp ht
    by_cases hL : j = Fin.last k
    · subst j
      refine ⟨x,parent,hx,fun _ ↦ hParent,fun h ↦ (h rfl).elim,?_,fun h ↦ (h0 h).elim,fun _ ↦ rfl⟩
      intro t ht' ht1
      simpa only [hwLast,sel,selectedBubbleWindowMap_eq,c,c₀,s,p₀,root,Function.comp_def] using (hOut t ⟨ht',ht1 rfl⟩).comp ht
    · let i : J := ⟨j,h0,hL⟩
      obtain ⟨hh,hNear,hFar,hVal⟩ := hMid i
      exact ⟨xMid i,rayMid i,hh,fun _ ↦ hNear,fun _ ↦ hFar,fun t ht _ ↦ hVal t ht,
        fun h ↦ (h0 h).elim,fun h ↦ (hL h).elim⟩
  choose v ray hRay using hNode
  have hCentre (n : ℕ) : (s n : ℂ)+c₀ n = P.center inner n := by dsimp [c₀]; abel
  have hEq (i : Fin k) : v i.succ = v i.castSucc := by
    let ℓ := i.castSucc
    let r := i.succ
    have hlr : ℓ < r := Fin.castSucc_lt_succ
    have hℓ : ℓ ≠ Fin.last k := fun he ↦
      (not_lt_of_ge (Fin.le_last r)) (he ▸ hlr)
    have hR : r ≠ 0 := Fin.succ_ne_zero i
    have hRate : RadialBelow (w ℓ) (w r) := hRad _ _ hlr
    have hBand (d' : ℕ → ℝ) := native_radial_gap_exclusion_refine
      (fun j ↦ nativeRadialDistance (fun i ↦ P.center i ∘ τ) inner j (d ∘ τ))
      (hw ℓ) (hw r) hRate (hGap i) hκ (d := d')
    have hDom : ∀ᶠ n in atTop, d (sel n) ≤ (1 : ℝ)*w ℓ (κ n) := by
      by_cases he : ℓ = 0
      · simp [he,hwFirst,sel,Function.comp_apply]
      · filter_upwards [((hBelow ℓ he).comp hκ.tendsto_atTop).eventually
          (Iio_mem_nhds zero_lt_one)] with n hn
        rw [one_mul]
        simpa only [sel,Function.comp_apply,one_mul] using ((div_lt_iff₀ (hw ℓ (κ n))).1 hn).le
    have hRateIn : Tendsto (fun n ↦ P.scale inner (sel n)/w ℓ (κ n)) atTop (𝓝 0) := by
      by_cases he : ℓ = 0
      · simpa only [he,hwFirst,Function.comp_def,sel] using hInner.comp ht
      · have hh := (hInner.comp ht).mul ((hBelow ℓ he).comp hκ.tendsto_atTop)
        rw [zero_mul] at hh
        refine hh.congr fun n ↦ ?_
        change P.scale inner (sel n)/d (sel n)*(d (sel n)/w ℓ (κ n)) = _
        rw [div_mul_div_comm,mul_comm (d (sel n)) (w ℓ (κ n)),mul_div_mul_right _ _ (hd (sel n)).ne']
    have hBound (j : Fin N) (hj : NativeAffineParent (fun j ↦ P.center j ∘ sel)
        (fun j ↦ P.scale j ∘ sel) P.attachment inner j) :
        ∃ γ > 0, ∀ᶠ n in atTop, γ*w r (κ n) ≤ |P.scale j (sel n)| := by
      obtain ⟨U,hU⟩ := hAncestor j
        (nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hSel hj)
      let B := max U 1
      have hBpos : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
      have hW : ∀ᶠ n in atTop, w r (κ n) ≤ ρ (sel n) := by
        by_cases he : r = Fin.last k
        · exact Eventually.of_forall fun n ↦ by simp [he,hwLast,sel,Function.comp_apply]
        · have hh := hRad r (Fin.last k) (lt_of_le_of_ne (Fin.le_last _) he)
          rw [hwLast] at hh
          filter_upwards [(hh.comp hκ.tendsto_atTop).eventually (Iio_mem_nhds zero_lt_one)] with n hn
          simpa only [one_mul] using ((div_lt_iff₀ (hρ (sel n))).1 hn).le
      refine ⟨B⁻¹,inv_pos.2 hBpos,?_⟩
      filter_upwards [hW,ht.eventually hU] with n hn hWn
      rw [←div_eq_inv_mul,div_le_iff₀ hBpos, mul_comm]
      exact (hn.trans hWn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    exact compact_boundary_root_mixed_wide_empty_gap_marks_equal g QS RS hMax AS inner top
      hL hU hCut hNeg hPos hEdge (ht.eventually hData) (c₀ := c₀ ∘ sel) (floor := d ∘ sel)
      (ε := w ℓ ∘ κ) (ρ := w r ∘ κ) (hc.comp ht) (fun n ↦ hw ℓ (κ n))
      (fun n ↦ hw r (κ n)) ((hw₀ ℓ).comp hκ.tendsto_atTop) ((hw₀ r).comp hκ.tendsto_atTop)
      (hRate.comp hκ.tendsto_atTop) (fun n ↦ hd (sel n)) (ht.eventually hClear₀)
      hDom hRateIn (funext fun n ↦ (hCentre (sel n)).symm)
      hBound
      hBand (ht.eventually hB) (hRay r).1 ((hRay r).2.1 hR) ((hRay ℓ).2.2.1 hℓ)
      (fun t ht' ↦ (hRay r).2.2.2.1 t ht'.1 (fun _ ↦ ht'.2))
      (fun t ht' ↦ (hRay ℓ).2.2.2.1 t ht' (fun h ↦ (hℓ h).elim))
  have hAll (i : Fin (k+1)) : v i = v 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i hi => exact (hEq i).trans hi
  exact ((hRay (Fin.last k)).2.2.2.2.2 rfl).symm.trans
    ((hAll (Fin.last k)).trans ((hRay 0).2.2.2.2.1 rfl))

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mixed_wide_marks_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mixed_wide_marks_equal
