module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatMass

/-! Concrete nonrepetition for finite native packing. The residual can
be taken outside an exhausting family of old trimmed tests. A true
residual charge on a candidate's actual compact window then rules out
every old comparable chart, on any common refinement. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

/-- The actual shifted and signed original boundary chart brings every
closed strip point back into the corresponding closed half-plane. -/
theorem signed_physical_boundary_chart_inverse_mapsTo
    (upper : Bool) (shift : ℝ) (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    MapsTo (fun z ↦ (z-((shift : ℂ)+descendantBoundaryAnchor upper c))/
      ((if upper then -ε else ε : ℝ) : ℂ)) complexStrip boundaryHalfPlane := by
  intro z hz
  have he : descendantBoundaryAnchor upper (c+(shift : ℂ)) =
      (shift : ℂ)+descendantBoundaryAnchor upper c := by
    cases upper <;> simp [descendantBoundaryAnchor,Complex.ofReal_add,add_comm,add_left_comm]
  rw [← he]
  exact comparable_neck_boundary_inner_coordinate_mem upper hz (c+(shift : ℂ)) hε

/-- Every fixed compact subset off the true finite attachment set is
contained in each sufficiently large trimmed test. -/
theorem compact_subset_eventually_trimmedBubbleDomain
    {K S : Set ℂ} (hK : IsCompact K) (Z : Finset ℂ)
    (hSub : K ⊆ S \ (Z : Set ℂ)) :
    ∀ᶠ n in atTop, K ⊆ trimmedBubbleDomain S Z n := by
  have hZ := Z.finite_toSet.isClosed
  obtain ⟨δ,hδ,hδZ⟩ := hK.exists_cthickening_subset_open hZ.isOpen_compl
    (fun _ hz ↦ (hSub hz).2)
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨N,hN⟩ := exists_nat_gt R
  have hSmall : ∀ᶠ n : ℕ in atTop, 1/((n : ℝ)+1) < δ :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)
  filter_upwards [eventually_ge_atTop N,hSmall] with n hn hSmalln z hz
  refine ⟨⟨(hSub hz).1,?_⟩,?_⟩
  · apply closedBall_subset_closedBall _ (hR hz)
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · intro hNear
    obtain ⟨w,hw,hW⟩ := mem_thickening_iff.1 hNear
    have := hδZ (mem_cthickening_of_dist_le w z δ K hz (dist_comm z w ▸ (hW.trans hSmalln).le))
    exact this hw

/-- Complementing the growing collection of actual old affine trim
tests gives the fixed old-window avoidance needed for nonrepetition.
A single fixed trim would not suffice. -/
theorem old_compact_test_avoided_by_growing_native_residual
    {ι : Type*} (c : ι → ℕ → ℂ) (r : ι → ℕ → ℝ)
    (S : ι → Set ℂ) (Z : ι → Finset ℂ) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) (residual : ℕ → Set (ℝ × ℝ))
    (hResidual : ∀ᶠ n in atTop, Disjoint
      (⋃ i, physicalBubbleFootprint (c i n) (r i n) (trimmedBubbleDomain (S i) (Z i) (m n)))
      (residual n))
    (i : ι) {K : Set ℂ} (hK : IsCompact K) (hSub : K ⊆ interior (S i) \ (Z i : Set ℂ)) :
    ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (c i n) (r i n) K) (residual n) := by
  have hSub' : K ⊆ S i \ (Z i : Set ℂ) := hSub.trans (sdiff_subset_sdiff interior_subset subset_rfl)
  filter_upwards [hResidual,hm.eventually (compact_subset_eventually_trimmedBubbleDomain hK (Z i) hSub')]
    with n hn hIncl
  exact hn.mono_left ((Set.image_mono (Set.image_mono hIncl)).trans (subset_iUnion (fun j ↦ physicalBubbleFootprint (c j n) (r j n) (trimmedBubbleDomain (S j) (Z j) (m n))) i))

variable {X H M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

/-- A single positive original residual charge on a truly new compact
test excludes every old comparable-scale chart on any refinement.
This produces the exact `NativeAffineChartNonrepetition` consumed by
the common finite packed extension; it also checks the reverse scale
direction using the genuine reciprocal affine coordinate. -/
theorem native_affine_nonrepetition_of_original_residual_charge
    {ι : Type*}
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ)
    (c : Option ι → ℕ → ℂ) (r : Option ι → ℕ → ℝ) (hr : ∀ k n, r k n ≠ 0)
    (S : Option ι → Set ℂ) (Z : ι → Finset ℂ)
    (hOld : ∀ i, S (some i) = univ ∨ S (some i) = boundaryHalfPlane)
    (hPull : ∀ i n, MapsTo (fun z ↦ (z-c (some i) n)/(r (some i) n : ℂ))
      complexStrip (S (some i)))
    (residual : ℕ → Set (ℝ × ℝ))
    (hAvoid : ∀ i (A : Set ℂ), IsCompact A → A ⊆ interior (S (some i)) \ (Z i : Set ℂ) →
      ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (c (some i) n) (r (some i) n) A) (residual n))
    {v : ℂ → M} (hRead : NativeCompactFootprintReadback u σ (c none) (r none) v (S none))
    {B : Set ℂ} (hB : IsCompact B) (hBS : B ⊆ S none)
    (hArea : IntegrableOn (JainFirst.boundaryAreaDensity form v (S none)) B)
    {η : ℝ} (hη : 0 < η)
    (hMass : ∀ᶠ n in atTop, η ≤ ∫ z in physicalBubbleFootprint (c none n) (r none n) B ∩ residual n,
      continuationDensity D (u (σ n)).map z) :
    NativeAffineChartNonrepetition c r := by
  intro i τ hτ
  have hT := hτ.tendsto_atTop
  have hImpossible (p : ℂ) (ratio : ℝ) (hRatio : ratio ≠ 0)
      (hPoint : Tendsto (fun n ↦ (c none (τ n)-c (some i) (τ n))/(r (some i) (τ n) : ℂ)) atTop (𝓝 p))
      (hScale : Tendsto (fun n ↦ r none (τ n)/r (some i) (τ n)) atTop (𝓝 ratio)) : False :=
    native_comparable_residual_charge_impossible u (σ ∘ τ)
      (a := c (some i) ∘ τ) (b := c none ∘ τ) (r := r (some i) ∘ τ) (s := r none ∘ τ)
      (fun n ↦ hr (some i) (τ n)) hRatio hPoint hScale (hOld i) (fun n ↦ hPull i (τ n))
      (Z i) (residual ∘ τ) (fun A hA hA' ↦ hT.eventually (hAvoid i A hA hA'))
      (hRead.refine hτ) hB hBS hArea hη (hT.eventually hMass)
  refine ⟨hImpossible,fun p ratio hRatio hPt hSc ↦ ?_⟩
  obtain ⟨hPt',hSc'⟩ := comparable_affine_limit_reverse
    (fun n ↦ hr none (τ n)) (fun n ↦ hr (some i) (τ n)) hRatio hPt hSc
  exact hImpossible _ _ (inv_ne_zero hRatio) hPt' hSc'

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.signed_physical_boundary_chart_inverse_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.signed_physical_boundary_chart_inverse_mapsTo

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_subset_eventually_trimmedBubbleDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_subset_eventually_trimmedBubbleDomain

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.old_compact_test_avoided_by_growing_native_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.old_compact_test_avoided_by_growing_native_residual

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_affine_nonrepetition_of_original_residual_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_affine_nonrepetition_of_original_residual_charge
