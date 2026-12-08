module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneCleanGap
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestEmptyGapRefine
public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatGrowing
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonGap
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostNearestGeometry
import all JainFirst.StripBubble2Separation

/-! Native fixed-clean mass is consumed only on admissible finite
old-site tests. The empty-gap selector supplies the true offsets and
raw tests on one further original strict sequence. -/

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

/-- The actual-map saturation theorem's fixed-test conclusion, at all
strict refinements of the original packing. The occupied finite sites,
old trimmed footprints, open source and native integrand are literal.
It does not assert any shrinking or growing annular total mass. -/
def NativePackedPlaneFixedCleanMass (P : PhysicalAffinePacking u δ N) (s : ℕ → ℝ) (inner : Fin N) : Prop :=
  ∀ (τ : ℕ → ℕ), StrictMono τ → ∀ (d : ℕ → ℝ), (∀ n,0 < d n) → Tendsto d atTop (𝓝 0) →
    Tendsto (fun n ↦ P.scale inner (τ n)/d n) atTop (𝓝 0) →
    (∀ j z, z ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center inner (τ n)-P.center j (τ n))/(P.scale j (τ n):ℂ)) atTop (𝓝 z) →
      Tendsto (fun n ↦ P.scale inner (τ n)/P.scale j (τ n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/P.scale j (τ n)) atTop (𝓝 0)) →
    ∀ F : Finset ℂ, (0:ℂ) ∈ F →
      (∀ U, IsCompact U → Disjoint U (F : Set ℂ) → ∀ k : ℕ,
        ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (P.center inner (τ n)) (d n) U)
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (τ n) k)) →
      (∀ U, IsCompact U → ∀ᶠ n in atTop,
        MapsTo (planeRescale (P.center inner (τ n)-(s (τ n):ℂ)) (d n)) U OpenC) →
      ∀ T, IsCompact T → T ⊆ (↑F : Set ℂ)ᶜ →
        Tendsto (fun n ↦ ∫ z in T,(d n)^2*selectedShiftedBubbleDensity u (P.subsequence ∘ τ) (s ∘ τ) n
          (planeRescale (P.center inner (τ n)-(s (τ n):ℂ)) (d n) z)) atTop (𝓝 0)

/-- Restricting the ordered physical packing cannot change any mass,
attached finite hole, or open-strip test read by the native theorem. -/
theorem NativePackedPlaneFixedCleanMass.refine {P : PhysicalAffinePacking u δ N}
    {s : ℕ → ℝ} {inner : Fin N} (h : NativePackedPlaneFixedCleanMass P s inner)
    {ξ : ℕ → ℕ} (hξ : StrictMono ξ) : NativePackedPlaneFixedCleanMass (P.refineOriginal ξ hξ) (s ∘ ξ) inner := by
  intro τ hτ d hd hd₀ hInner hAd F hF hLens hInside T hT hTF
  exact h (ξ ∘ τ) (hξ.comp hτ) d hd hd₀ hInner hAd F hF hLens hInside T hT hTF

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A real empty gap of the moving native equation gives equality of
its two actual ray marks. Grand total residual energy is not used:
the fixed off-origin ring avoids every actual old trimmed core on a
further original strict selection, with all true ancestor rates. -/
theorem physical_packed_plane_empty_gap_marks_of_native_clean_mass
    (hω : form.IsSymplectic) (D' : ContinuationData form) {G : Gauge}
    (P : PhysicalAffinePacking u δ N) (s : ℕ → ℝ) (inner : Fin N)
    (hMass : NativePackedPlaneFixedCleanMass P s inner)
    {q : R2} {K : Set M} (hK : IsCompact K)
    (hData : SelectedBubbleGraphInput hω.isNondegenerate D' G u P.subsequence s (closedBall q 1) K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence s n) closedStrip K)
    {e : R2 × M → W} (he : IsEmbedding e) (hei : IsImmersion IG 𝓘(ℝ,W) ∞ e)
    (hc : Tendsto (fun n ↦ P.center inner n-(s n:ℂ)) atTop (𝓝 (LInv q)))
    {ε ρ floor : ℕ → ℝ} (hε : ∀ n,0 < ε n) (hρ : ∀ n,0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0)) (hRatio : RadialBelow ε ρ)
    (hFloorPos : ∀ n,0 ≤ floor n)
    {C : ℝ} (hLower : ∀ᶠ n in atTop,max |P.scale inner n| (floor n) ≤ C*ε n)
    (hHierarchy :
      (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P inner j ∧
        ∃ U : ℝ, ∀ᶠ n in atTop,ρ n ≤ U * |P.scale j n|)
    (hGap : ∀ d : ℕ → ℝ, (∀ᶠ n in atTop,d n ≠ 0) → RadialBelow ε d → RadialBelow d ρ →
      ∀ j, RadialBelow (nativeRadialDistance P.center inner j floor) d ∨
        RadialBelow d (nativeRadialDistance P.center inner j floor))
    (hClear : ∀ᶠ n in atTop,ball (P.center inner n-(s n:ℂ)) (ρ n) ⊆ OpenC)
    {x y : M}
    (hRays : NativePackedPlaneInteriorRays (selectedBubbleWindowMap u P.subsequence s)
      (fun n ↦ P.center inner n-(s n:ℂ)) ε ρ K x y) : x = y := by
  refine physical_packed_plane_interior_marks_eq_of_original_clean_ring_mass hω D' hK hData hConf
    he hei hc hε hρ hε₀ hρ₀ hRatio hClear hRays ?_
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

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativePackedPlaneFixedCleanMass.refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativePackedPlaneFixedCleanMass.refine

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.physical_packed_plane_empty_gap_marks_of_native_clean_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.physical_packed_plane_empty_gap_marks_of_native_clean_mass
