module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestInteriorCommonFences
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalPackingResidual
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestEmptyGapRefine
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryActualSmallerProbe
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootChildRays
public import Mathlib.Topology.MetricSpace.Thickening

/-! Old-core fences for genuine original roots. At a represented
intermediate scale no larger old chart can be an ancestor of a true
root. The finite old-point exceptions and strict index selection are
the actual ones, including after the signed projection to the edge. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

/-- The checked selected packing itself supplies all the separation,
source and nonzero-scale premises. Since the old child is a true
root, any required ancestor inequality is vacuous even after
the common strict reindexing. -/
theorem PhysicalAffinePacking.exists_original_moving_root_native_fences
    (P : PhysicalAffinePacking u δ N) (inner : Fin N)
    (hRoot : ¬∃ j, NativeAffineParent P.center P.scale P.attachment inner j)
    {A : Type} [Fintype A] (d : A → ℕ → ℝ)
    (hd : ∀ i n, 0 < d i n)
    (hInner : ∀ i, Tendsto (fun n ↦ P.scale inner n/d i n) atTop (𝓝 0)) :
    ∃ (τ : ℕ → ℕ) (F : A → Finset ℂ),
      StrictMono τ ∧ StrictMono (P.subsequence ∘ τ) ∧ (∀ i, (0 : ℂ) ∈ F i) ∧
      ∀ i T, IsCompact T → Disjoint T (F i : Set ℂ) → ∀ m : ℕ, ∀ᶠ n in atTop,
        Disjoint (physicalBubbleFootprint (P.center inner (τ n)) (d i (τ n)) T)
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (τ n) m) :=
  exists_interior_common_finite_old_fences P.center P.scale P.domain P.attachment inner d
    hd P.scale_nonzero P.domain_closed hInner (P.pair inner)
    (fun _ j q hq hC hR ↦ (hRoot ⟨j,q,hq,hC,hR⟩).elim) P.strict

/-- On a genuine vacant interval between the actual old radial
widths, no off-zero compact test meets any old fixed trimmed core.
This stronger fence does not remove other sites when the interval
is occupied and does not itself assert that its mass vanishes. -/
theorem PhysicalAffinePacking.exists_original_moving_root_empty_gap_fences
    (P : PhysicalAffinePacking u δ N) (inner : Fin N)
    (hRoot : ¬∃ j, NativeAffineParent P.center P.scale P.attachment inner j)
    {d floor : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hInner : Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0))
    (hFloor : RadialBelow floor d)
    (hGap : ∀ j, RadialBelow (nativeRadialDistance P.center inner j floor) d ∨
      RadialBelow d (nativeRadialDistance P.center inner j floor)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (P.subsequence ∘ τ) ∧
      ∀ T : Set ℂ, IsCompact T → (0 : ℂ) ∉ T → ∀ m : ℕ, ∀ᶠ n in atTop,
        Disjoint (physicalBubbleFootprint (P.center inner (τ n)) (d (τ n)) T)
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (τ n) m) := by
  obtain ⟨τ,hτ,hAvoid⟩ := native_empty_gap_old_trim_avoidance_of_eventual_width
    P.center P.scale P.domain P.attachment inner hd P.scale_nonzero P.domain_closed hInner
    (P.pair inner) (fun j hj ↦ (hRoot ⟨j,hj⟩).elim) hFloor hGap
  exact ⟨τ,hτ,P.strict.comp hτ,hAvoid⟩

/-- The selected native ancestor premise of the clean-mass
extractor is vacuous for a true root even after further refinement. -/
theorem PhysicalAffinePacking.original_moving_root_ancestor_rates_after_refine
    (P : PhysicalAffinePacking u δ N) (inner : Fin N)
    (hRoot : ¬∃ j, NativeAffineParent P.center P.scale P.attachment inner j)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) (d : ℕ → ℝ)
    (j : Fin N) (q : ℂ) (hq : q ∈ P.attachment j)
    (hPt : Tendsto (fun n ↦ (P.center inner (τ n)-P.center j (τ n))/(P.scale j (τ n):ℂ))
      atTop (𝓝 q))
    (hSc : Tendsto (fun n ↦ P.scale inner (τ n)/P.scale j (τ n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ d n/P.scale j (τ n)) atTop (𝓝 0) :=
  (hRoot ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hτ
    ⟨q,hq,hPt,hSc⟩⟩).elim

/-- The literal absolute first width supplies the required vanishing
signed scale ratio. No replacement of the actual stored scale occurs. -/
theorem PhysicalAffinePacking.original_moving_root_signed_width_rate
    (P : PhysicalAffinePacking u δ N) (inner : Fin N)
    {τ : ℕ → ℕ} {d floor : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hFloor : ∀ᶠ n in atTop, floor n = |P.scale inner (τ n)|)
    (hRatio : RadialBelow floor d) :
    Tendsto (fun n ↦ P.scale inner (τ n)/d n) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  refine hRatio.congr' ?_
  filter_upwards [hFloor] with n hn
  change floor n/d n = |P.scale inner (τ n)/d n|
  rw [hn,abs_div,abs_of_pos (hd n)]

/-- A signed test centred at the actual projected edge has the same
physical footprint as the positive-width test with its real half-turn
and normalized translating offset. Compact thickening is used solely
to fit these exact tests into one already fenced compact set. -/
private theorem moving_root_projected_footprint_subset_thickening
    (top : Bool) {c c' : ℂ} {d : ℝ} (hd : 0 < d)
    {T : Set ℂ} {ℓ : ℂ} {η : ℝ}
    (hDrift : ‖(c'-c)/(d : ℂ)-ℓ‖ ≤ η) :
    physicalBubbleFootprint c' (if top then -d else d) T ⊆
      physicalBubbleFootprint c d
        (cthickening η ((fun z ↦ compactBoundaryPhysicalOffset top z+ℓ) '' T)) := by
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  let v := (c'-c)/(d : ℂ)
  let t := compactBoundaryPhysicalOffset top z
  have hDist : dist (t+v) (t+ℓ) ≤ η := by
    rw [dist_eq_norm,add_sub_add_left_eq_sub]
    exact hDrift
  have hMem := mem_cthickening_of_dist_le (t+v) (t+ℓ) η
    ((fun z ↦ compactBoundaryPhysicalOffset top z+ℓ) '' T) ⟨z,hz,rfl⟩ hDist
  refine ⟨_,⟨t+v,hMem,?_⟩,rfl⟩
  have hdz : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  have he : (((if top then -d else d : ℝ) : ℂ)*z) = (d : ℂ)*t := by
    cases top <;> simp [t,compactBoundaryPhysicalOffset]
  change c + (d:ℂ)*(t+v) = c' + ((if top then -d else d : ℝ):ℂ)*z
  rw [he,mul_add]
  have hv : (d : ℂ)*v = c'-c := by
    dsimp only [v]
    rw [mul_comm,div_mul_cancel₀ _ hdz]
  rw [hv]
  abel

/-- All occupied projected signed widths can be fenced on one common
strict refinement. The finite normalized translation is included
in the excluded old points. In particular at the clearance scale
the inner point may move to the interior point of the half-plane;
strictly above clearance the translation is zero. -/
theorem PhysicalAffinePacking.exists_original_moving_root_projected_signed_fences
    (P : PhysicalAffinePacking u δ N) (inner : Fin N)
    (hRoot : ¬∃ j, NativeAffineParent P.center P.scale P.attachment inner j)
    {A : Type} [Fintype A] (top : Bool) (d : A → ℕ → ℝ)
    (hd : ∀ i n, 0 < d i n)
    (hInner : ∀ i, Tendsto (fun n ↦ P.scale inner n/d i n) atTop (𝓝 0))
    (c' : ℕ → ℂ) (ℓ : A → ℂ)
    (hDrift : ∀ i, Tendsto (fun n ↦ (c' n-P.center inner n)/(d i n : ℂ)) atTop (𝓝 (ℓ i))) :
    ∃ (τ : ℕ → ℕ) (F₀ F : A → Finset ℂ), StrictMono τ ∧ StrictMono (P.subsequence ∘ τ) ∧
      (∀ i, (0 : ℂ) ∈ F₀ i) ∧ (∀ i, (F i : Set ℂ) ⊆ HP) ∧ (∀ i, (0 : ℂ) ∈ F i) ∧
      (∀ i z, z ∈ HP → z ∉ F i → compactBoundaryPhysicalOffset top z+ℓ i ∉ F₀ i) ∧
      (∀ i T, IsCompact T → Disjoint T (F₀ i : Set ℂ) → ∀ m : ℕ, ∀ᶠ n in atTop,
        Disjoint (physicalBubbleFootprint (P.center inner (τ n)) (d i (τ n)) T)
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (τ n) m)) ∧
      ∀ i T, IsCompact T → T ⊆ HP \ (F i : Set ℂ) → ∀ m : ℕ, ∀ᶠ n in atTop,
        Disjoint (physicalBubbleFootprint (c' (τ n)) (if top then -d i (τ n) else d i (τ n)) T)
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (τ n) m) := by
  classical
  obtain ⟨τ,F,hτ,hστ,hF0,hAvoid⟩ := P.exists_original_moving_root_native_fences inner hRoot d hd hInner
  let ηset (i : A) := (insert 0 ((F i).image (fun x ↦ compactBoundaryPhysicalOffset top (x-ℓ i)))).filter
    (fun x ↦ x ∈ HP)
  have hz : (0 : ℂ) ∈ HP := by change 0 ≤ (0 : ℂ).im; simp
  have hAway (i : A) (z : ℂ) (hzHP : z ∈ HP) (hzNot : z ∉ ηset i) :
      compactBoundaryPhysicalOffset top z + ℓ i ∉ F i := by
    intro hzF
    have hm : compactBoundaryPhysicalOffset top
        ((compactBoundaryPhysicalOffset top z + ℓ i)-ℓ i) = z := by
      rw [add_sub_cancel_right]
      cases top <;> simp [compactBoundaryPhysicalOffset]
    exact hzNot (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨compactBoundaryPhysicalOffset top z+ℓ i,hzF,hm⟩),hzHP⟩)
  refine ⟨τ,F,ηset,hτ,hστ,hF0,(fun i _ hx ↦ (Finset.mem_filter.1 hx).2),
    (fun i ↦ Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _,hz⟩),hAway,hAvoid,?_⟩
  intro i T hT hTP m
  let f (z : ℂ) := compactBoundaryPhysicalOffset top z + ℓ i
  have hf : Continuous f := by
    have hc : Continuous (compactBoundaryPhysicalOffset top) := by
      cases top
      · exact continuous_id
      · exact continuous_neg
    exact hc.add_const _
  have hXF : f '' T ⊆ (F i : Set ℂ)ᶜ := by
    rintro _ ⟨z,hzT,rfl⟩
    exact hAway i z (hTP hzT).1 (hTP hzT).2
  obtain ⟨η,hη,hηF⟩ := (hT.image hf).exists_cthickening_subset_open
    (F i).finite_toSet.isClosed.isOpen_compl hXF
  have hdLim : Tendsto (fun n ↦ ‖(c' (τ n)-P.center inner (τ n))/(d i (τ n):ℂ)-ℓ i‖)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply,sub_self,norm_zero] using
      (((hDrift i).comp hτ.tendsto_atTop).sub_const (ℓ i)).norm
  have hK := (hT.image hf).cthickening (r := η)
  filter_upwards [hAvoid i _ hK (Set.disjoint_left.2 fun _ hx hF ↦ hηF hx hF) m,
    hdLim.eventually (Iio_mem_nhds hη)] with n hDis hn
  exact hDis.mono_left (moving_root_projected_footprint_subset_thickening top (hd i (τ n))
    (T := T) (ℓ := ℓ i) hn.le)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_moving_root_native_fences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_moving_root_native_fences

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_moving_root_projected_signed_fences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_moving_root_projected_signed_fences


/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_moving_root_empty_gap_fences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_moving_root_empty_gap_fences

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.original_moving_root_ancestor_rates_after_refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.original_moving_root_ancestor_rates_after_refine

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.original_moving_root_signed_width_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.original_moving_root_signed_width_rate
