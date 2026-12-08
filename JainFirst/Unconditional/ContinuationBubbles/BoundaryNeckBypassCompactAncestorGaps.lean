module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryMaximalGap
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassCompactAncestorFences

/-! Signed packed descendants may have real old ancestors. The outer
bound on those ancestor widths keeps every strictly intervening probe
below their original scales; the original inner width still controls
the opposite comparison. No annular residual assumption is used. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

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

theorem signed_middle_width_ratio_of_outer_bound
    {d ρ r : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hρ : ∀ n, 0 < ρ n)
    (hSmall : RadialBelow d ρ)
    {γ : ℝ} (hγ : 0 < γ) (hW : ∀ᶠ n in atTop, γ*ρ n ≤ |r n|) :
    Tendsto (fun n ↦ d n/r n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.2
  have hh : Tendsto (fun n ↦ d n/ρ n) atTop (𝓝 0) := hSmall
  have hb : Tendsto (fun n ↦ (d n/ρ n)/γ) atTop (𝓝 0) := by
    simpa only [zero_div] using hh.div_const γ
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hb
  filter_upwards [hW] with n hn
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (hd n)]
  calc
    d n/|r n| ≤ d n/(γ*ρ n) :=
      div_le_div_of_nonneg_left (hd n).le (mul_pos hγ (hρ n)) hn
    _ = (d n/ρ n)/γ := by rw [div_div,mul_comm (ρ n) γ]

theorem compact_packed_signed_clean_ring_in_each_gap_of_ancestor_bound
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
    {c : ℕ → ℂ} (hReal : ∀ n,(c n).im = 0) (hc : Tendsto c atTop (𝓝 0))
    (hCentre : P.center inner = fun n ↦ (a (level (Q.root inner)) (R.select n) : ℂ) +
      LInv (boundarySourceAffine top (p (Q.root inner)) (c n)))
    {m : ℕ} (width : Fin (m+1) → ℕ → ℝ) (hw : ∀ i n,0 < width i n)
    (hRad : ∀ i j,i < j → RadialBelow (width i) (width j))
    (hFirst : ∀ᶠ n in atTop,width 0 n = |P.scale inner n|)
    (hOuter : ∀ j, NativeAffineParent P.center P.scale P.attachment inner j →
      ∃ γ > 0, ∀ᶠ n in atTop, γ*width (Fin.last m) n ≤ |P.scale j n|)
    (hGap : ∀ (i : Fin m) (d : ℕ → ℝ), (∀ᶠ n in atTop,d n ≠ 0) →
      RadialBelow (width i.castSucc) d → RadialBelow d (width i.succ) →
      ∀ j,RadialBelow (nativeRadialDistance P.center inner j (width 0)) d ∨
        RadialBelow d (nativeRadialDistance P.center inner j (width 0)))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B) :
    ∀ (i : Fin m) (τ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono τ → (∀ n,0 < d n) →
      Tendsto d atTop (𝓝 0) → RadialBelow (width i.castSucc ∘ τ) d → RadialBelow d (width i.succ ∘ τ) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        let s := a (level (Q.root inner)) ∘ R.select
        let A := boundarySourceAffine top (p (Q.root inner))
        let W n := originalNeckProbeFootprint A (s (τ (κ n)))
          (StableExtraction.planeRescale (c (τ (κ n))) (d (κ n)) '' nativeBoundaryProbeRing)
        (∀ᶠ n in atTop,W n ⊆ closedStrip) ∧ Tendsto (fun n ↦
          ∫ z in W n,continuationDensity D (u (P.subsequence (τ (κ n)))).map z) atTop (𝓝 0) := by
  intro i τ d hτ hd hD₀ hSmall hLarge
  let hτT := hτ.tendsto_atTop
  have hLo : ∀ᶠ n in atTop,width 0 n ≤ width i.castSucc n := by
    rcases lt_or_eq_of_le ( show (0 : Fin (m+1)) ≤ i.castSucc from Fin.zero_le _) with h | h
    · have hR := hRad _ _ h
      filter_upwards [hR.eventually (Iio_mem_nhds one_pos)] with n hn
      have hh : width 0 n / width i.castSucc n < 1 := hn
      simpa only [one_mul] using ((div_lt_iff₀ (hw _ _)).1 hh).le
    · rw [h]
      exact Eventually.of_forall fun _ ↦ le_rfl
  have hFloor : RadialBelow (width 0 ∘ τ) d := by
    apply squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (hw 0 (τ n)).le (hd n).le) ?_ hSmall
    filter_upwards [hτT.eventually hLo] with n hn
    exact div_le_div_of_nonneg_right hn (hd n).le
  have hInner : Tendsto (fun n ↦ P.scale inner (τ n)/d n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    refine hFloor.congr' ?_
    filter_upwards [hτT.eventually hFirst] with n hn
    change width 0 (τ n)/d n = |P.scale inner (τ n)/d n|
    rw [abs_div,abs_of_pos (hd n),hn]
  have hLast : RadialBelow d (width (Fin.last m) ∘ τ) := by
    rcases lt_or_eq_of_le (Fin.le_last i.succ) with h | h
    · exact radialBelow_trans (Eventually.of_forall fun n ↦ (hw _ (τ n)).ne')
        (Eventually.of_forall fun n ↦ (hw _ (τ n)).ne') hLarge ((hRad _ _ h).comp hτT)
    · simpa only [h] using hLarge
  have hAnc (j : Fin N) (hj : NativeAffineParent (fun j ↦ P.center j ∘ τ)
      (fun j ↦ P.scale j ∘ τ) P.attachment inner j) :
      Tendsto (fun n ↦ d n/P.scale j (τ n)) atTop (𝓝 0) := by
    obtain ⟨γ,hγ,hn⟩ := hOuter j
      (nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hτ hj)
    exact signed_middle_width_ratio_of_outer_bound hd (fun n ↦ hw _ (τ n)) hLast hγ (hτT.eventually hn)
  have hRadI := hRad i.castSucc i.succ (by change i.val < i.val+1; omega)
  have hOld := native_radial_gap_exclusion_refine
    (fun j ↦ nativeRadialDistance P.center inner j (width 0))
    (hw i.castSucc) (hw i.succ) hRadI (hGap i) hτ
    (Eventually.of_forall fun n ↦ (hd n).ne') hSmall hLarge
  obtain ⟨κ,hκ,hTests⟩ := native_empty_gap_old_trim_avoidance_of_eventual_width
    (fun j ↦ P.center j ∘ τ) (fun j ↦ P.scale j ∘ τ) P.domain P.attachment inner hd
    (fun j ↦ hτT.eventually (P.scale_nonzero j)) P.domain_closed hInner
    (fun j hj ↦ (P.pair inner j hj).refine hτ) hAnc hFloor hOld
  let ξ := τ ∘ κ
  have hξ : StrictMono ξ := hτ.comp hκ
  let hξT := hξ.tendsto_atTop
  let Qξ := Q.refineOriginal ξ hξ
  let Rξ := R.refineOriginal ξ hξ
  have hAd' (j : Fin N) (q : ℂ) (hq : q ∈ P.attachment j)
      (hPt : Tendsto (fun n ↦ (P.center inner (ξ n)-P.center j (ξ n))/(P.scale j (ξ n):ℂ))
        atTop (𝓝 q)) (hSc : Tendsto (fun n ↦ P.scale inner (ξ n)/P.scale j (ξ n)) atTop (𝓝 0)) :
      Tendsto (fun n ↦ d (κ n)/P.scale j (ξ n)) atTop (𝓝 0) := by
    obtain ⟨γ,hγ,hn⟩ := hOuter j
      (nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hξ ⟨q,hq,hPt,hSc⟩)
    exact signed_middle_width_ratio_of_outer_bound (fun n ↦ hd (κ n)) (fun n ↦ hw _ (ξ n))
      (hLast.comp hκ.tendsto_atTop) hγ (hξT.eventually hn)
  have hF : (({0} : Finset ℂ) : Set ℂ) ⊆ HP := by
    intro z hz
    have he : z = 0 := by simpa only [Finset.coe_singleton,mem_singleton_iff] using hz
    subst z
    change 0 ≤ (0 : ℂ).im
    simp
  have hT : nativeBoundaryProbeRing ⊆ HP \ (({0} : Finset ℂ) : Set ℂ) := by
    simpa only [Finset.coe_singleton] using nativeBoundaryProbeRing_off_zero
  have h0 : (0 : ℂ) ∈ ({0} : Finset ℂ).map (compactBoundaryPhysicalOffsetEmbedding top) := by
    refine Finset.mem_map.2 ⟨0,by simp,?_⟩
    cases top <;> simp [compactBoundaryPhysicalOffsetEmbedding,compactBoundaryPhysicalOffset]
  refine ⟨κ,hκ,?_⟩
  apply compact_boundary_actual_clean_fixed_lens_mass_tendsto_zero
    g Qξ Rξ hMax (oldActual.refineOriginal hξ) inner top hL hU hCut hNeg hPos hEdge
    (hξT.eventually hData) (c := c ∘ ξ) (d := d ∘ κ) (fun n ↦ hReal (ξ n))
    (hc.comp hξT) (fun n ↦ hd (κ n)) (hD₀.comp hκ.tendsto_atTop)
    (by exact congrArg (fun c' ↦ c' ∘ ξ) hCentre) (hInner.comp hκ.tendsto_atTop)
    hAd' {0} hF ?_ (hξT.eventually hB) nativeBoundaryProbeRing_compact hT
  intro A hA hA0 j
  have hn : (0 : ℂ) ∉ A := fun hAin ↦ Set.disjoint_left.mp hA0 hAin h0
  exact hTests A hA hn j

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.signed_middle_width_ratio_of_outer_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.signed_middle_width_ratio_of_outer_bound

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_packed_signed_clean_ring_in_each_gap_of_ancestor_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_packed_signed_clean_ring_in_each_gap_of_ancestor_bound
