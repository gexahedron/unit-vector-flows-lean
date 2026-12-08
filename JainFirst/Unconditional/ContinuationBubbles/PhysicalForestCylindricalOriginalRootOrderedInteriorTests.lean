module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedGeometry
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorCleanGap

/-! Discharge the clock, finite exception, old-scale, and source
requirements for the actual maximality clean tests on an original
moving interior root. The remaining analytic input is *one* fixed
native compact test at a true old-clean lens, not a simultaneous
assumption about the full original neck. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0:ℝ) 1)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {η : ℝ} {N : ℕ}
  {P : PhysicalAffinePacking u η N} {inner : Fin N}

theorem original_moving_root_affine_tests_eventually_interior
    {q : R2} (hq : q ∈ openStrip)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 (LInv q)))
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0)) :
    ∀ T : Set ℂ, IsCompact T → ∀ᶠ n in atTop, MapsTo (planeRescale (c n) (d n)) T OpenC := by
  intro T hT
  have hO : IsOpen OpenC := isOpen_Ioo.preimage Complex.continuous_im
  have hQ : LInv q ∈ OpenC := by
    change (LInv q).im ∈ Ioo (0:ℝ) 1
    rw [show (LInv q).im = q.2 from congrArg Prod.snd (Complex.equivRealProdCLM.apply_symm_apply q)]
    exact hq
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds hQ)
  have hR : Tendsto (fun n ↦ d n / (r/2)) atTop (𝓝 0) := by
    simpa only [zero_div] using hd₀.div_const (r/2)
  have hT' := interior_neck_lens_compact_eventually_in_outer_ball (c := c) hd
    (fun _ ↦ half_pos hr) hR one_pos hT
  filter_upwards [hT',hc.eventually (ball_mem_nhds _ (half_pos hr))] with n hn hC z hz
  have hZ := mem_ball.1 (hn hz)
  have hCn := mem_ball.1 hC
  exact hBall (mem_ball.2 ((dist_triangle (planeRescale (c n) (d n) z) (c n) (LInv q)).trans_lt
    (by linarith only [hCn,hZ])))

/-- The only analytic bridge needed from the maximality proof: an
arbitrary single old-clean compact lens, on its own actual original
selection. The exact ray telescope builds each of its inputs. -/
def OriginalMovingRootInteriorCompactMassExclusion (P : PhysicalAffinePacking u η N)
    (inner : Fin N) (a : ℕ → ℝ) : Prop :=
  ∀ (ν : ℕ → ℕ), StrictMono ν → ∀ (d : ℕ → ℝ),
    (∀ n,0 < d n) → Tendsto d atTop (𝓝 0) →
    Tendsto (fun n ↦ P.scale inner (ν n)/d n) atTop (𝓝 0) →
    (∀ j q, q ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center inner (ν n)-P.center j (ν n))/(P.scale j (ν n):ℂ)) atTop (𝓝 q) →
      Tendsto (fun n ↦ P.scale inner (ν n)/P.scale j (ν n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/P.scale j (ν n)) atTop (𝓝 0)) →
    ∀ F : Finset ℂ, (0:ℂ) ∈ F →
    (∀ T : Set ℂ, IsCompact T → Disjoint T (F : Set ℂ) → ∀ m : ℕ,
      ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (P.center inner (ν n)) (d n) T)
        (oldNativeTrimUnion P.center P.scale P.domain P.attachment (ν n) m)) →
    (∀ T : Set ℂ, IsCompact T → ∀ᶠ n in atTop,
      MapsTo (planeRescale (P.center inner (ν n)-(a (ν n):ℂ)) (d n)) T OpenC) →
    ∀ T : Set ℂ, IsCompact T → T ⊆ (↑F : Set ℂ)ᶜ →
      Tendsto (fun n ↦ ∫ z in physicalBubbleFootprint (P.center inner (ν n)) (d n) T,
        continuationDensity D (u (P.subsequence (ν n))).map z) atTop (𝓝 0)

theorem OriginalMovingRootOrderedBands.interior_compact_tests_of_mass_exclusion
    {ε ρ : ℕ → ℝ} (B : OriginalMovingRootOrderedBands P inner ε ρ)
    (hRoot : ¬∃ j,NativeAffineParent P.center P.scale P.attachment inner j)
    (hε : ∀ᶠ n in atTop, ε n = |P.scale inner n|)
    {a : ℕ → ℝ} {q : R2} (hq : q ∈ openStrip)
    (hAnchor : NativeAffineRootAnchor a (P.center inner) (P.scale inner) q)
    (hMass : OriginalMovingRootInteriorCompactMassExclusion P inner a) :
    (∀ i T, IsCompact T → T ⊆ (↑(B.F i) : Set ℂ)ᶜ →
      Tendsto (fun n ↦ ∫ z in physicalBubbleFootprint (P.center inner (B.select n)) (B.width i.1 n) T,
        continuationDensity D (u (P.subsequence (B.select n))).map z) atTop (𝓝 0)) ∧
    ∀ (i : Fin B.m) (τ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono τ → (∀ n,0 < d n) →
      Tendsto d atTop (𝓝 0) → RadialBelow (B.width i.castSucc ∘ τ) d → RadialBelow d (B.width i.succ ∘ τ) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        Tendsto (fun n ↦ ∫ z in physicalBubbleFootprint (P.center inner (B.select (τ (κ n)))) (d (κ n))
          nativeInteriorProbeRing, continuationDensity D (u (P.subsequence (B.select (τ (κ n))))).map z)
          atTop (𝓝 0) := by
  refine ⟨?_,?_⟩
  · intro i
    have hInner := P.original_moving_root_signed_width_rate inner (τ := B.select) (B.width_pos i.1)
      (show ∀ᶠ n in atTop, B.width 0 n = |P.scale inner (B.select n)| by
        rw [B.first]
        exact B.strict.tendsto_atTop.eventually hε)
      (B.separated 0 i.1 (Fin.pos_iff_ne_zero.2 i.2.1))
    exact hMass B.select B.strict (B.width i.1) (B.width_pos i.1) (B.width_zero i.1) hInner
      (P.original_moving_root_ancestor_rates_after_refine inner hRoot B.strict (B.width i.1))
      (B.F i) (B.zero_mem i) (B.fences i)
      (original_moving_root_affine_tests_eventually_interior hq (hAnchor.1.comp B.strict.tendsto_atTop)
        (B.width_pos i.1) (B.width_zero i.1))
  · intro i τ d hτ hd hD₀ hLo hHi
    obtain ⟨κ,hκ,hSmall,hFence⟩ := B.vacant_fences hRoot hε i hτ hd hLo hHi
    let sel := B.select ∘ τ ∘ κ
    have hSel : StrictMono sel := B.strict.comp (hτ.comp hκ)
    refine ⟨κ,hκ,?_⟩
    exact hMass sel hSel (d ∘ κ) (fun n ↦ hd (κ n)) (hD₀.comp hκ.tendsto_atTop) hSmall
      (P.original_moving_root_ancestor_rates_after_refine inner hRoot hSel (d ∘ κ))
      {0} (Finset.mem_singleton_self _)
      (fun T hT hDis m ↦ hFence T hT (fun h0 ↦ Set.disjoint_left.mp hDis h0 (by simp)) m)
      (original_moving_root_affine_tests_eventually_interior hq (hAnchor.1.comp hSel.tendsto_atTop)
        (fun n ↦ hd (κ n)) (hD₀.comp hκ.tendsto_atTop))
      nativeInteriorProbeRing nativeInteriorProbeRing_compact
        (fun z hz h0 ↦ Set.disjoint_left.mp nativeInteriorProbeRing_off_zero hz (by simpa only [Finset.coe_singleton] using h0))

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.original_moving_root_affine_tests_eventually_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.original_moving_root_affine_tests_eventually_interior

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedBands.interior_compact_tests_of_mass_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedBands.interior_compact_tests_of_mass_exclusion
