module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootProjection
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootChildRays
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassPackedAnchor
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassCompactAncestorGaps
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestOldBandRoles
import all JainFirst.StripBubble2Separation

/-! Fences at the genuine packed disc centre, below its actual nearest
disc ancestor. These statements move no source point or paid core and
make no assertion of vanishing mass on a growing annulus. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

/-- The outer endpoint is the actual nearest parent's absolute width
on the retained tail, and therefore caps every actual ancestor. -/
theorem PhysicalAffinePacking.cylindrical_packed_disc_outer_width_bound
    (P : PhysicalAffinePacking u δ N) (inner outer : Fin N)
    (hNear : immediateNativeAncestor P inner outer) :
    ∀ j, NativeAffineParent P.center P.scale P.attachment inner j →
      ∃ γ > 0, ∀ᶠ n in atTop, γ*actualPackedBoundaryWidth (P.scale outer) n ≤ |P.scale j n| := by
  apply native_ancestor_outer_width_of_nearest_bound (P := P) (i := inner)
  refine Or.inr ⟨outer,hNear,1,one_pos,?_⟩
  filter_upwards [P.scale_nonzero outer] with n hn
  simp only [one_mul,actualPackedBoundaryWidth,ite_eq_right hn,le_refl]

/-- An actual signed source footprint is the positive-width test of the
same old centre after the literal signed half-turn. -/
theorem cylindrical_packed_disc_signed_physical_footprint
    (top : Bool) (z : ℂ) (d : ℝ) (T : Set ℂ) :
    physicalBubbleFootprint z (if top then -d else d) T =
      physicalBubbleFootprint z d (compactBoundaryPhysicalOffset top '' T) := by
  unfold physicalBubbleFootprint affineFootprint
  simp only [image_image]
  apply congrArg (fun f : ℂ → R2 ↦ f '' T)
  funext t
  cases top <;> simp [compactBoundaryPhysicalOffset]

/-- On every actual consecutive vacant interval, the one physical
probe-width subsequence has both the old-core fence and the actual
scale ratio to each ancestor. -/
theorem PhysicalAffinePacking.cylindrical_packed_disc_vacant_gap_fences
    (P : PhysicalAffinePacking u δ N) (inner : Fin N)
    {m : ℕ} (width : Fin (m+1) → ℕ → ℝ) (hw : ∀ i n, 0 < width i n)
    (hRad : ∀ i j,i < j → RadialBelow (width i) (width j))
    (hFirst : ∀ᶠ n in atTop,width 0 n = |P.scale inner n|)
    (hOuter : ∀ j, NativeAffineParent P.center P.scale P.attachment inner j →
      ∃ γ > 0, ∀ᶠ n in atTop, γ*width (Fin.last m) n ≤ |P.scale j n|)
    (hGap : ∀ (i : Fin m) (d : ℕ → ℝ), (∀ᶠ n in atTop,d n ≠ 0) →
      RadialBelow (width i.castSucc) d → RadialBelow d (width i.succ) →
      ∀ j,RadialBelow (nativeRadialDistance P.center inner j (width 0)) d ∨
        RadialBelow d (nativeRadialDistance P.center inner j (width 0)))
    (i : Fin m) (τ : ℕ → ℕ) (d : ℕ → ℝ) (hτ : StrictMono τ) (hd : ∀ n, 0 < d n)
    (hSmall : RadialBelow (width i.castSucc ∘ τ) d)
    (hLarge : RadialBelow d (width i.succ ∘ τ)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ StrictMono (P.subsequence ∘ (τ ∘ κ)) ∧
      Tendsto (fun n ↦ P.scale inner (τ (κ n))/d (κ n)) atTop (𝓝 0) ∧
      (∀ j, NativeAffineParent (fun j ↦ P.center j ∘ (τ ∘ κ))
        (fun j ↦ P.scale j ∘ (τ ∘ κ)) P.attachment inner j →
        Tendsto (fun n ↦ d (κ n)/P.scale j (τ (κ n))) atTop (𝓝 0)) ∧
      ∀ T : Set ℂ, IsCompact T → (0 : ℂ) ∉ T → ∀ k : ℕ, ∀ᶠ n in atTop,
        Disjoint (physicalBubbleFootprint (P.center inner (τ (κ n))) (d (κ n)) T)
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (τ (κ n)) k) := by
  let hτT := hτ.tendsto_atTop
  have hLo : ∀ᶠ n in atTop,width 0 n ≤ width i.castSucc n := by
    rcases lt_or_eq_of_le (Fin.zero_le i.castSucc) with h | h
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
  have hInner := P.original_moving_root_signed_width_rate inner hd (hτT.eventually hFirst) hFloor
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
  have hOld := native_radial_gap_exclusion_refine
    (fun j ↦ nativeRadialDistance P.center inner j (width 0))
    (hw i.castSucc) (hw i.succ) (hRad _ _ Fin.castSucc_lt_succ) (hGap i) hτ
    (Eventually.of_forall fun n ↦ (hd n).ne') hSmall hLarge
  obtain ⟨κ,hκ,hTests⟩ := native_empty_gap_old_trim_avoidance_of_eventual_width
    (fun j ↦ P.center j ∘ τ) (fun j ↦ P.scale j ∘ τ) P.domain P.attachment inner hd
    (fun j ↦ hτT.eventually (P.scale_nonzero j)) P.domain_closed hInner
    (fun j hj ↦ (P.pair inner j hj).refine hτ) hAnc hFloor hOld
  let ξ := τ ∘ κ
  have hξ : StrictMono ξ := hτ.comp hκ
  refine ⟨κ,hκ,P.strict.comp hξ,hInner.comp hκ.tendsto_atTop,?_,hTests⟩
  intro j hj
  obtain ⟨γ,hγ,hn⟩ := hOuter j
    (nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hξ hj)
  exact signed_middle_width_ratio_of_outer_bound (fun n ↦ hd (κ n)) (fun n ↦ hw _ (ξ n))
    (hLast.comp hκ.tendsto_atTop) hγ (hξ.tendsto_atTop.eventually hn)

/-- On the exact saved signed edge there is no projected-centre drift:
the fixed original signed test is precisely the old positive-width
test with the native half-turn. -/
theorem PhysicalAffinePacking.cylindrical_packed_disc_original_signed_footprint
    (P : PhysicalAffinePacking u δ N) (inner : Fin N)
    (hShape : NativePhysicalChartShape (P.center inner) (P.scale inner) (P.domain inner))
    (top : Bool) (hEdge : hShape.edge = some top) (q : R2)
    (hq : q.2 = if top then 1 else 0) (s : ℕ → ℝ) (d : ℕ → ℝ) (T : Set ℂ) :
    ∀ᶠ n in atTop,
      originalNeckProbeFootprint (boundarySourceAffine top q) (s n)
        (planeRescale (compactSignedNeckCenter top q (P.center inner n-(s n:ℂ))) (d n) '' T) =
      physicalBubbleFootprint (P.center inner n) (d n) (compactBoundaryPhysicalOffset top '' T) := by
  filter_upwards [native_original_root_boundary_center_eq s hShape hEdge hq] with n hn
  rw [original_moving_root_signed_lens_footprint_eq,originalMovingRootProjectedCentre,hn,
    cylindrical_packed_disc_signed_physical_footprint]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.cylindrical_packed_disc_outer_width_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.cylindrical_packed_disc_outer_width_bound

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_packed_disc_signed_physical_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_packed_disc_signed_physical_footprint

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.cylindrical_packed_disc_vacant_gap_fences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.cylindrical_packed_disc_vacant_gap_fences

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.cylindrical_packed_disc_original_signed_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.cylindrical_packed_disc_original_signed_footprint
