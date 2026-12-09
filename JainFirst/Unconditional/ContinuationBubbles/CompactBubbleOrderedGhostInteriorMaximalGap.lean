module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorCleanGap
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleActualFencedCleanLens
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostNearestGeometry
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonGap
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestEmptyGapRefine

/-! True compact interior empty gaps: actual-map maximality, not a
vanishing total annulus assumption, forces the existing endpoint marks
to agree on the original packed selection. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StableExtraction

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
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ : ℝ} {N₀ N nLevels : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

/-- On an adjacent unoccupied interior gap, actual maximal packing
forces exact equality of the two native limiting marks. Lower and
upper widths are genuine positive radii, even at signed parent charts.
The gap premise refers to actual old centre distances, not to their
old derivative scales. -/
theorem compact_actual_maximal_interior_empty_gap_marks_equal
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (hActual : FrozenPayloadPackingActualMaps level a R)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (inner : Fin N) {ε ρ floor : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : RadialBelow ε ρ)
    (hFloorPos : ∀ n, 0 ≤ floor n)
    {C : ℝ} (hLower : ∀ᶠ n in atTop, max |P.scale inner n| (floor n) ≤ C*ε n)
    (hHierarchy :
      (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P inner j ∧
        ∃ U : ℝ, ∀ᶠ n in atTop, ρ n ≤ U * |P.scale j n|)
    (hGap : ∀ d : ℕ → ℝ, (∀ᶠ n in atTop,d n ≠ 0) → RadialBelow ε d → RadialBelow d ρ →
      ∀ j, RadialBelow (nativeRadialDistance P.center inner j floor) d ∨
        RadialBelow d (nativeRadialDistance P.center inner j floor))
    (hClear : let s := a (level (Q.root inner)) ∘ R.select
      ∀ᶠ n in atTop, ball (P.center inner n-(s n:ℂ)) (ρ n) ⊆ OpenC)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B)
    {x y : X} {parent child : ℝ → X}
    (hParent : Tendsto parent (𝓝[>] (0:ℝ)) (𝓝 x)) (hChild : Tendsto child atTop (𝓝 y))
    {rParent rChild : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo (0:ℝ) rParent,
      let s := a (level (Q.root inner)) ∘ R.select
      Tendsto (fun n ↦ selectedBubbleWindowMap u P.subsequence s n
        (L (P.center inner n-(s n:ℂ)+((ρ n*t:ℝ):ℂ)))) atTop (𝓝 (parent t)))
    (hIn : ∀ t ≥ rChild,
      let s := a (level (Q.root inner)) ∘ R.select
      Tendsto (fun n ↦ selectedBubbleWindowMap u P.subsequence s n
        (L (P.center inner n-(s n:ℂ)+((ε n*t:ℝ):ℂ)))) atTop (𝓝 (child t))) : x = y := by
  classical
  let root := Q.root inner
  let s := a (level root) ∘ R.select
  let c (n : ℕ) := P.center inner n-(s n:ℂ)
  have hc : Tendsto c atTop (𝓝 (LInv (p root))) := (hActual.shapes.anchors.anchor inner).1
  refine compact_interior_neck_marks_equal_of_original_clean_ring_mass
    u P.subsequence s (D' root) hData hc hε hρ hε₀ hρ₀ hRatio hClear
    hParent hChild hrParent hOut hIn ?_
  intro τ d hτ hd hd₀ hSmall hLarge
  let τT := hτ.tendsto_atTop
  have hG := native_radial_gap_exclusion_refine
    (fun j ↦ nativeRadialDistance P.center inner j floor) hε hρ hRatio hGap hτ
    (Eventually.of_forall fun n ↦ (hd n).ne') hSmall hLarge
  have hUnder : Tendsto (fun n ↦ C*(ε (τ n)/d n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hSmall.const_mul C
  have hF : RadialBelow (floor ∘ τ) d := by
    apply squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (hFloorPos (τ n)) (hd n).le) ?_ hUnder
    filter_upwards [τT.eventually hLower] with n hn
    change floor (τ n)/d n ≤ C*(ε (τ n)/d n)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((le_max_right _ _).trans hn) (hd n).le
  have hInner : Tendsto (fun n ↦ P.scale inner (τ n)/d n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply squeeze_zero' (Eventually.of_forall fun n ↦ abs_nonneg _) ?_ hUnder
    filter_upwards [τT.eventually hLower] with n hn
    rw [abs_div,abs_of_pos (hd n),← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((le_max_left _ _).trans hn) (hd n).le
  have hAnc (j : Fin N) (hj : NativeAffineParent (fun j ↦ P.center j ∘ τ)
      (fun j ↦ P.scale j ∘ τ) P.attachment inner j) :
      Tendsto (fun n ↦ d n/P.scale j (τ n)) atTop (𝓝 0) := by
    have hj₀ := nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hτ hj
    rcases hHierarchy with hRoot | ⟨k,hNear,U,hW⟩
    · exact (hRoot ⟨j,hj₀⟩).elim
    · have hDk := tendsto_interior_ghost_under_signed_outer_width hd
        (fun n ↦ hρ (τ n)) (τT.eventually (P.scale_nonzero k)) hLarge (τT.eventually hW)
      by_cases hjk : j = k
      · simpa only [hjk] using hDk
      · obtain ⟨_,_,_,hBelow⟩ := hNear.2 j hj₀ hjk
        have hBelow' := hBelow.comp τT
        have hP := hDk.mul hBelow'
        rw [zero_mul] at hP
        refine hP.congr' ?_
        filter_upwards [τT.eventually (P.scale_nonzero k),τT.eventually (P.scale_nonzero j)] with n hk hjn
        change d n/P.scale k (τ n)*(P.scale k (τ n)/P.scale j (τ n)) = d n/P.scale j (τ n)
        field_simp
  have hD (j : Fin N) : RadialBelow (nativeRadialDistance (fun i ↦ P.center i ∘ τ) inner j (floor ∘ τ)) d ∨
      RadialBelow d (nativeRadialDistance (fun i ↦ P.center i ∘ τ) inner j (floor ∘ τ)) := hG j
  have hClosed (j : Fin N) : IsClosed (P.domain j) := by
    rcases P.domain_native j with h | h
    · exact h.symm ▸ isClosed_univ
    · exact h.symm ▸ isClosed_le continuous_const Complex.continuous_im
  obtain ⟨κ,hκ,hAvoid⟩ := native_empty_gap_old_trim_avoidance_of_eventual_width
    (fun j ↦ P.center j ∘ τ) (fun j ↦ P.scale j ∘ τ) P.domain P.attachment inner hd
    (fun j ↦ τT.eventually (P.scale_nonzero j)) hClosed hInner
    (fun j hj ↦ (P.pair inner j hj).refine hτ) hAnc hF hD
  let sel := τ ∘ κ
  have hSel : StrictMono sel := hτ.comp hκ
  let Q' := Q.refineOriginal sel hSel
  let R' := R.refineOriginal sel hSel
  have hSource (T : Set ℂ) (hT : IsCompact T) : ∀ᶠ n in atTop,
      MapsTo (planeRescale (c (sel n)) (d (κ n))) T OpenC := by
    filter_upwards [hSel.tendsto_atTop.eventually hClear,hκ.tendsto_atTop.eventually
      (interior_neck_lens_compact_eventually_in_outer_ball (c := c ∘ τ)
        hd (fun n ↦ hρ (τ n)) hLarge (show (0:ℝ) < 1 by norm_num) hT)] with n hn hTest
    exact hTest.mono_right (by simpa only [one_mul,Function.comp_apply,c,sel,s,root] using hn)
  have hTrim (T : Set ℂ) (hT : IsCompact T) (hDisj : Disjoint T (↑({0} : Finset ℂ) : Set ℂ))
      (m : ℕ) : ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (P.center inner (sel n)) (d (κ n)) T)
        (oldNativeTrimUnion (fun j ↦ P.center j ∘ sel) (fun j ↦ P.scale j ∘ sel) P.domain P.attachment n m) :=
    hAvoid T hT (fun h0 ↦ Set.disjoint_left.1 hDisj h0 (by simp)) m
  have hAd' (j : Fin N) (z : ℂ) (hz : z ∈ P.attachment j)
      (hZ : Tendsto (fun n ↦ (P.center inner (sel n)-P.center j (sel n))/(P.scale j (sel n):ℂ)) atTop (𝓝 z))
      (hr : Tendsto (fun n ↦ P.scale inner (sel n)/P.scale j (sel n)) atTop (𝓝 0)) :
      Tendsto (fun n ↦ d (κ n)/P.scale j (sel n)) atTop (𝓝 0) := by
    have hRef : NativeAffineParent (fun j ↦ (P.center j ∘ τ) ∘ κ)
      (fun j ↦ (P.scale j ∘ τ) ∘ κ) P.attachment inner j := ⟨z,hz,hZ,hr⟩
    have hOld := nativeAffineParent_of_strict_refine (fun j ↦ τT.eventually (P.scale_nonzero j))
      (fun hj ↦ (P.pair inner j hj).refine hτ) hκ hRef
    exact (hAnc j hOld).comp hκ.tendsto_atTop
  have hOff : nativeInteriorProbeRing ⊆ (↑({0} : Finset ℂ) : Set ℂ)ᶜ := by
    intro z hz hMem
    exact Set.disjoint_left.1 nativeInteriorProbeRing_off_zero hz (by simpa only [Finset.coe_singleton] using hMem)
  have hMass := compact_actual_fenced_clean_fixed_lens_physical_mass_tendsto_zero
    g Q' R' hMax (hActual.refineOriginal hSel) hCut hNeg hPos inner (fun n ↦ hd (κ n))
    (hd₀.comp hκ.tendsto_atTop) (hInner.comp hκ.tendsto_atTop) hAd'
    ({0} : Finset ℂ) (by simp) hTrim hSource (hSel.tendsto_atTop.eventually hData)
    (hSel.tendsto_atTop.eventually hB) nativeInteriorProbeRing_compact hOff
  refine ⟨κ,hκ,hMass.congr fun n ↦ ?_⟩
  have hC : c (sel n)+(s (sel n):ℂ) = P.center inner (sel n) := sub_add_cancel _ _
  change (∫ q in physicalBubbleFootprint (P.center inner (sel n)) (d (κ n)) nativeInteriorProbeRing,
      continuationDensity D (u (P.subsequence (sel n))).map q) =
    ∫ q in physicalBubbleFootprint (c (sel n)+(s (sel n):ℂ)) (d (κ n)) nativeInteriorProbeRing,
      continuationDensity D (u (P.subsequence (sel n))).map q
  rw [hC]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_actual_maximal_interior_empty_gap_marks_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_actual_maximal_interior_empty_gap_marks_equal
