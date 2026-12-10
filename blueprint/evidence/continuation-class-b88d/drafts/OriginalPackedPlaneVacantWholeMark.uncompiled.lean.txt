module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingPlaneVacantWholeMark
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrderedChain
import all JainFirst.StripBubble2Separation

/-! The actual packing supplies the clean rings consumed by whole-plane
vacant-band control. This retains the original fixed-clean mass theorem,
all true ancestor rates, old trimmed cores, and the same ordered readout. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0:ℝ) 1)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

local notation "IG" => ModelWithCorners.prod IR I
local notation "Gauge" => ((R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))

/-- Expose the exact clean-ring conclusion already constructed inside
the original plane mark-comparison proof. It uses no total annulus-mass
or target-image premise. Every proposed strict intermediate width is
tested on a further strict refinement of that same original packing. -/
theorem physical_packed_plane_original_clean_rings_of_native_clean_mass
    (P : PhysicalAffinePacking u δ N) (s : ℕ → ℝ) (inner : Fin N)
    (hMass : NativePackedPlaneFixedCleanMass P s inner)
    {ε ρ floor : ℕ → ℝ} (hε : ∀ n,0 < ε n) (hρ : ∀ n,0 < ρ n)
    (hRatio : RadialBelow ε ρ) (hFloorPos : ∀ n,0 ≤ floor n)
    {C : ℝ} (hLower : ∀ᶠ n in atTop,max |P.scale inner n| (floor n) ≤ C*ε n)
    (hHierarchy :
      (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P inner j ∧
        ∃ U : ℝ, ∀ᶠ n in atTop,ρ n ≤ U * |P.scale j n|)
    (hGap : ∀ d : ℕ → ℝ, (∀ᶠ n in atTop,d n ≠ 0) → RadialBelow ε d → RadialBelow d ρ →
      ∀ j, RadialBelow (nativeRadialDistance P.center inner j floor) d ∨
        RadialBelow d (nativeRadialDistance P.center inner j floor))
    (hClear : ∀ᶠ n in atTop,ball (P.center inner n-(s n:ℂ)) (ρ n) ⊆ OpenC) :
    ∀ (τ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono τ → (∀ n,0 < d n) →
      Tendsto d atTop (𝓝 0) → RadialBelow (ε ∘ τ) d → RadialBelow d (ρ ∘ τ) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        Tendsto (fun n ↦ ∫ z in planeRescale
          (P.center inner (τ (κ n))-(s (τ (κ n)):ℂ)) (d (κ n)) '' nativeInteriorProbeRing,
          selectedShiftedBubbleDensity u P.subsequence s (τ (κ n)) z) atTop (𝓝 0) := by
  intro τ d hτ hd hd₀ hSmall hLarge
  let τT := hτ.tendsto_atTop
  let c (n : ℕ) := P.center inner n-(s n:ℂ)
  have hG := native_radial_gap_exclusion_refine
    (fun j ↦ nativeRadialDistance P.center inner j floor) hε hρ hRatio hGap hτ
    (Eventually.of_forall fun n ↦ (hd n).ne') hSmall hLarge
  have hUnder : Tendsto (fun n ↦ C*(ε (τ n)/d n)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using hSmall.const_mul C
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
  have hSource (T : Set ℂ) (hT : IsCompact T) : ∀ᶠ n in atTop,
      MapsTo (planeRescale (c (sel n)) (d (κ n))) T OpenC := by
    filter_upwards [hSel.tendsto_atTop.eventually hClear,hκ.tendsto_atTop.eventually
      (interior_neck_lens_compact_eventually_in_outer_ball (c := c ∘ τ)
        hd (fun n ↦ hρ (τ n)) hLarge (show (0:ℝ) < 1 by norm_num) hT)] with n hn hTest
    exact hTest.mono_right (by simpa only [one_mul,Function.comp_apply,c,sel] using hn)
  have hTrim (T : Set ℂ) (hT : IsCompact T) (hDisj : Disjoint T (↑({0} : Finset ℂ) : Set ℂ))
      (k : ℕ) : ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (P.center inner (sel n)) (d (κ n)) T)
        (oldNativeTrimUnion P.center P.scale P.domain P.attachment (sel n) k) :=
    hAvoid T hT (fun h0 ↦ Set.disjoint_left.1 hDisj h0 (by simp)) k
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
  have hClean := hMass sel hSel (d ∘ κ) (fun n ↦ hd (κ n))
    (hd₀.comp hκ.tendsto_atTop) (hInner.comp hκ.tendsto_atTop) hAd'
    ({0} : Finset ℂ) (by simp) hTrim hSource nativeInteriorProbeRing nativeInteriorProbeRing_compact hOff
  refine ⟨κ,hκ,?_⟩
  have hZero := native_interior_lens_zero_mass_original_footprint nativeInteriorProbeRing_compact
    (fun n ↦ (hd (κ n)).ne') hClean
  simpa only [StripCompactness.affineFootprint,planeRescale,Complex.real_smul,selectedShiftedBubbleDensity,Function.comp_apply,sel] using hZero


variable [FiniteDimensional ℝ E] [I.Boundaryless]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Every vacant band of this actual original plane readout has whole
image convergence to its same outer mark. All clean-ring hypotheses
are discharged from the existing fixed-clean mass output and retained
geometric producer data; no new readout or selection is made. -/
theorem physical_packed_plane_ordered_vacant_whole_mark_of_native_clean_mass
    (hω : form.IsSymplectic) (D' : ContinuationData form) {G : Gauge}
    (P : PhysicalAffinePacking u δ N) (s : ℕ → ℝ) (inner : Fin N)
    (hMass : NativePackedPlaneFixedCleanMass P s inner)
    {q : R2} {K : Set M} (hK : IsCompact K)
    (hData : SelectedBubbleGraphInput hω.isNondegenerate D' G u P.subsequence s (closedBall q 1) K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence s n) closedStrip K)
    {e : R2 × M → W} (he : IsEmbedding e) (hei : IsImmersion IG 𝓘(ℝ,W) ∞ e)
    (hc : Tendsto (fun n ↦ P.center inner n-(s n:ℂ)) atTop (𝓝 (LInv q)))
    {m : ℕ} (w : Fin (m+1) → ℕ → ℝ) (hw : ∀ i n,0 < w i n)
    (hw₀ : ∀ i,Tendsto (w i) atTop (𝓝 0))
    (hRadial : ∀ i j,i < j → RadialBelow (w i) (w j))
    (hW0 : w 0 = fun n ↦ |P.scale inner n|)
    {floor : ℕ → ℝ} (hFloorPos : ∀ n,0 ≤ floor n)
    {C : ℝ} (hFloorCap : ∀ᶠ n in atTop,floor n ≤ C*w 0 n)
    (hHierarchy :
      (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P inner j ∧
        ∃ U : ℝ, ∀ᶠ n in atTop,w (Fin.last m) n ≤ U * |P.scale j n|)
    (hGap : ∀ (i : Fin m) (d : ℕ → ℝ), (∀ᶠ n in atTop,d n ≠ 0) →
      RadialBelow (w i.castSucc) d → RadialBelow d (w i.succ) →
      ∀ j, RadialBelow (nativeRadialDistance P.center inner j floor) d ∨
        RadialBelow d (nativeRadialDistance P.center inner j floor))
    (hClear : ∀ i, ∀ᶠ n in atTop, MapsTo L
      (ball (P.center inner n-(s n:ℂ)) (w i n)) (openStrip ∩ ball q 1))
    {x y : M} {F : InteriorNeckMiddleIndex m → Finset ℂ}
    (R : NativeInteriorOrderedMarkReadout (selectedBubbleWindowMap u P.subsequence s)
      (fun n ↦ P.center inner n-(s n:ℂ)) w K x y F) :
    ∀ (k : Fin m) (U : Set M), U ∈ 𝓝 (R.mark k.succ) →
      ∃ A₀ > 0, ∃ b₀ > 0, ∀ A ≥ A₀, ∀ b ∈ Ioo (0:ℝ) b₀, ∀ᶠ n in atTop,
        MapsTo (fun z ↦ selectedBubbleWindowMap u P.subsequence s n (L z))
          (interiorNeckAnnulus (P.center inner n-(s n:ℂ))
            (w k.castSucc n*A) (w k.succ n*b)) U := by
  have hClr (i : Fin (m+1)) : ∀ᶠ n in atTop,
      ball (P.center inner n-(s n:ℂ)) (w i n) ⊆ OpenC :=
    (hClear i).mono fun _ hn z hz ↦ (hn hz).1
  refine cylindrical_selected_ordered_plane_vacant_whole_mark hω D' hK hData hConf he hei
    hc w hw hw₀ hRadial hClr F R ?_
  have hLe {i j : Fin (m+1)} (hij : i ≤ j) : ∀ᶠ n in atTop,w i n ≤ w j n := by
    rcases eq_or_lt_of_le hij with rfl | h
    · exact Eventually.of_forall fun _ ↦ le_rfl
    · have hT : Tendsto (fun n ↦ w i n/w j n) atTop (𝓝 0) := hRadial _ _ h
      filter_upwards [hT.eventually (Iio_mem_nhds one_pos)] with n hn
      have hN : w i n < w j n := by simpa only [one_mul] using (div_lt_iff₀ (hw j n)).1 hn
      exact hN.le
  intro k
  have hOrd : k.castSucc < k.succ := by change k.val < k.val+1; omega
  have hNonnegative : (0 : Fin (m+1)) ≤ k.castSucc := Fin.le_iff_val_le_val.2 (by simp)
  have hLow : ∀ᶠ n in atTop,max |P.scale inner n| (floor n) ≤ max C 1*w k.castSucc n := by
    filter_upwards [hFloorCap,hLe hNonnegative] with n hn hW
    apply max_le
    · calc
        |P.scale inner n| = w 0 n := (congrFun hW0 n).symm
        _ ≤ w k.castSucc n := hW
        _ = 1*w k.castSucc n := (one_mul _).symm
        _ ≤ max C 1*w k.castSucc n := mul_le_mul_of_nonneg_right (le_max_right _ _) (hw k.castSucc n).le
    · calc
        floor n ≤ C*w 0 n := hn
        _ ≤ max C 1*w 0 n := mul_le_mul_of_nonneg_right (le_max_left _ _) (hw 0 n).le
        _ ≤ max C 1*w k.castSucc n := mul_le_mul_of_nonneg_left hW (zero_le_one.trans (le_max_right _ _))
  have hHier := hHierarchy.imp id (fun ⟨j,hj,U,hU⟩ ↦
    show ∃ j, immediateNativeAncestor P inner j ∧
      ∃ U : ℝ, ∀ᶠ n in atTop,w k.succ n ≤ U * |P.scale j n| from
    ⟨j,hj,U,by
      filter_upwards [hLe (Fin.le_last k.succ),hU] with n hn hm
      exact hn.trans hm⟩)
  exact physical_packed_plane_original_clean_rings_of_native_clean_mass P s inner hMass
    (hw k.castSucc) (hw k.succ) (hRadial _ _ hOrd) hFloorPos hLow hHier (hGap k) (hClr k.succ)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.physical_packed_plane_original_clean_rings_of_native_clean_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.physical_packed_plane_original_clean_rings_of_native_clean_mass

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.physical_packed_plane_ordered_vacant_whole_mark_of_native_clean_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.physical_packed_plane_ordered_vacant_whole_mark_of_native_clean_mass
