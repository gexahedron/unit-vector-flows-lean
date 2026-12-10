module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedGeometry
public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatGrowing
import all JainFirst.Unconditional.ContinuationBubbles.DescendantNeckFiniteRefinement

/-! All occupied interior widths admit simultaneous honest old-core
fences. Every finite exceptional set is obtained by the actual old
centre selection; its origin is kept for the actual inner chart. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

/-- Select the actual intrusive centres and test avoidance for every
chosen interior lens width on one common further original sequence.
This is geometry of the original old charts only, and in particular
does not assert that a full annulus has zero residual energy. -/
theorem exists_interior_common_finite_old_fences_with_sources
    {J I : Type*} [Fintype J] [Fintype I]
    (c : J → ℕ → ℂ) (r : J → ℕ → ℝ) (S : J → Set ℂ) (Z : J → Finset ℂ)
    (inner : J) (d : I → ℕ → ℝ)
    (hd : ∀ i n, 0 < d i n) (hr : ∀ j, ∀ᶠ n in atTop, r j n ≠ 0) (hS : ∀ j, IsClosed (S j))
    (hInner : ∀ i, Tendsto (fun n ↦ r inner n/d i n) atTop (𝓝 0))
    (hPair : ∀ j, inner ≠ j → BubbleChartPair c r Z inner j)
    (hAnc : ∀ i j q, q ∈ Z j →
      Tendsto (fun n ↦ (c inner n-c j n)/(r j n : ℂ)) atTop (𝓝 q) →
      Tendsto (fun n ↦ r inner n/r j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d i n/r j n) atTop (𝓝 0))
    {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    ∃ (τ : ℕ → ℕ) (points : I → J → Option ℂ) (F : I → Finset ℂ),
      StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      (∀ i j, IntermediateLensOldChart (c inner ∘ τ) (c j ∘ τ)
        (d i ∘ τ) (r j ∘ τ) (Z j) (points i j)) ∧
      (∀ i z, z ∈ F i ↔ z = 0 ∨ ∃ j, points i j = some z) ∧
      ∀ i T, IsCompact T → Disjoint T (F i : Set ℂ) → ∀ m : ℕ,
        ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (c inner (τ n)) (d i (τ n)) T)
          (oldNativeTrimUnion c r S Z (τ n) m) := by
  classical
  let P (i : I) (τ : ℕ → ℕ) := ∃ (points : J → Option ℂ) (F : Finset ℂ),
      (∀ j, IntermediateLensOldChart (c inner ∘ τ) (c j ∘ τ)
        (d i ∘ τ) (r j ∘ τ) (Z j) (points j)) ∧
      (∀ z, z ∈ F ↔ z = 0 ∨ ∃ j, points j = some z) ∧
      ∀ T, IsCompact T → Disjoint T (F : Set ℂ) → ∀ m : ℕ,
        ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (c inner (τ n)) (d i (τ n)) T)
          (oldNativeTrimUnion c r S Z (τ n) m)
  have hStep (i : I) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ P i (ψ ∘ ψ') := by
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (eventually_all.2 (fun j ↦ hψ.tendsto_atTop.eventually (hr j)))
    let ν (n : ℕ) := n+N
    have hν : StrictMono ν := fun _ _ hab ↦ Nat.add_lt_add_right hab _
    have hθν : StrictMono (ψ ∘ ν) := hψ.comp hν
    have hNZ (j : J) (n : ℕ) : r j ((ψ ∘ ν) n) ≠ 0 := hN (ν n) (Nat.le_add_left _ _) j
    have hAnc' := fun j q hq hpt hsc ↦ intermediate_lens_ancestor_rates_refine_eventual
      inner hr hPair (hAnc i) hθν j q hq hpt hsc
    obtain ⟨κ,points,A,hκ,hSources,hA,hAvoid⟩ := intermediate_lens_common_old_trim_avoidance
      (fun j ↦ c j ∘ ψ ∘ ν) (fun j ↦ r j ∘ ψ ∘ ν) S Z inner
      (fun n ↦ hd i ((ψ ∘ ν) n)) hNZ hS
      ((hInner i).comp hθν.tendsto_atTop)
      (fun j hj ↦ (hPair j hj).refine hθν) hAnc'
    refine ⟨ν ∘ κ,hν.comp hκ,points,insert 0 A,hSources,?_,?_⟩
    · intro z
      simpa only [Finset.mem_insert] using or_congr (Iff.rfl : (z = 0) ↔ (z = 0)) (hA z)
    · intro T hT hTA m
      have hTA' : Disjoint T (A : Set ℂ) := Set.disjoint_left.2 fun z hz hzA ↦
        Set.disjoint_left.1 hTA hz (Finset.mem_insert_of_mem hzA)
      exact hAvoid T hT hTA' m
  have hKeep (i : I) (ψ κ : ℕ → ℕ) (hκ : StrictMono κ) (h : P i ψ) : P i (ψ ∘ κ) := by
    obtain ⟨points,F,hSources,hF,h⟩ := h
    exact ⟨points,F,(fun j ↦ (hSources j).refine hκ),hF,
      fun T hT hDis m ↦ hκ.tendsto_atTop.eventually (h T hT hDis m)⟩
  obtain ⟨τ,hτ,hAll⟩ := simultaneous_strict_refinement (s := (Finset.univ : Finset I)) (P := P)
    (fun i _ ψ hψ ↦ hStep i ψ hψ)
    (fun i _ ψ κ hκ h ↦ hKeep i ψ κ hκ h)
  choose points F hSources hF hAvoid using fun i ↦ hAll i (Finset.mem_univ i)
  exact ⟨τ,points,F,hτ,hσ.comp hτ,hSources,hF,hAvoid⟩

section ActualRoot

open Floer ContinuationRemovable StableExtraction

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

/-- The checked selected packing itself supplies all the separation,
source and nonzero-scale premises. Since the old child is a true
root, any required ancestor inequality is vacuous even after
the common strict reindexing. -/
theorem PhysicalAffinePacking.exists_original_moving_root_native_fences_with_sources
    (P : PhysicalAffinePacking u δ N) (inner : Fin N)
    (hRoot : ¬∃ j, NativeAffineParent P.center P.scale P.attachment inner j)
    {A : Type} [Fintype A] (d : A → ℕ → ℝ)
    (hd : ∀ i n, 0 < d i n)
    (hInner : ∀ i, Tendsto (fun n ↦ P.scale inner n/d i n) atTop (𝓝 0)) :
    ∃ (τ : ℕ → ℕ) (points : A → Fin N → Option ℂ) (F : A → Finset ℂ),
      StrictMono τ ∧ StrictMono (P.subsequence ∘ τ) ∧
      (∀ i j, IntermediateLensOldChart (P.center inner ∘ τ) (P.center j ∘ τ)
        (d i ∘ τ) (P.scale j ∘ τ) (P.attachment j) (points i j)) ∧
      (∀ i z, z ∈ F i ↔ z = 0 ∨ ∃ j, points i j = some z) ∧
      ∀ i T, IsCompact T → Disjoint T (F i : Set ℂ) → ∀ m : ℕ, ∀ᶠ n in atTop,
        Disjoint (physicalBubbleFootprint (P.center inner (τ n)) (d i (τ n)) T)
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (τ n) m) :=
  exists_interior_common_finite_old_fences_with_sources P.center P.scale P.domain P.attachment inner d
    hd P.scale_nonzero P.domain_closed hInner (P.pair inner)
    (fun _ j q hq hC hR ↦ (hRoot ⟨j,q,hq,hC,hR⟩).elim) P.strict

/-- The order and all existing occupied-site fences fit one original
subsequence, with no change to the pack, labels or selected maps. -/
theorem PhysicalAffinePacking.exists_original_moving_root_ordered_bands_with_sources
    (P : PhysicalAffinePacking u δ N) (inner : Fin N)
    (hRoot : ¬∃ j,NativeAffineParent P.center P.scale P.attachment inner j)
    {ε ρ : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hFirst : ∀ᶠ n in atTop, ε n = |P.scale inner n|) (hSep : RadialBelow ε ρ) :
    ∃ (B : OriginalMovingRootOrderedBands P inner ε ρ)
      (points : InteriorNeckMiddleIndex B.m → Fin N → Option ℂ),
      (∀ i j, IntermediateLensOldChart (P.center inner ∘ B.select) (P.center j ∘ B.select)
        (B.width i.1) (P.scale j ∘ B.select) (P.attachment j) (points i j)) ∧
      (∀ i z, z ∈ B.F i ↔ z = 0 ∨ ∃ j, points i j = some z) := by
  obtain ⟨τ,m,w,old,hτ,_,hm,hw,hw₀,hwFirst,hwLast,hOld,hwRad,hGap⟩ :=
    exists_fin_ordered_literal_native_radial_widths P.center inner hε hρ hε₀ hρ₀ hSep P.strict
  let P' := P.refineOriginal τ hτ
  let _ : Fintype (InteriorNeckMiddleIndex m) := Fintype.ofFinite _
  have hRoot' : ¬∃ j,NativeAffineParent P'.center P'.scale P'.attachment inner j := by
    rintro ⟨j,hj⟩
    exact hRoot ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hτ hj⟩
  have hInner (i : InteriorNeckMiddleIndex m) :
      Tendsto (fun n ↦ P'.scale inner n/w i.1 n) atTop (𝓝 0) := by
    apply P.original_moving_root_signed_width_rate inner (τ := τ) (floor := w 0) (hw i.1)
    · rw [hwFirst]
      exact hτ.tendsto_atTop.eventually hFirst
    · exact hwRad 0 i.1 (Fin.pos_iff_ne_zero.2 i.2.1)
  obtain ⟨κ,points,F,hκ,_,hSources,hF,hTests⟩ :=
    P'.exists_original_moving_root_native_fences_with_sources inner hRoot' (fun i : InteriorNeckMiddleIndex m ↦ w i.1) (fun i ↦ hw i.1) hInner
  let sel := τ ∘ κ
  let W (i : Fin (m+1)) := w i ∘ κ
  have hSel : StrictMono sel := hτ.comp hκ
  have hWFirst : W 0 = ε ∘ sel := by
    funext n
    exact congrFun hwFirst (κ n)
  have hWLast : W (Fin.last m) = ρ ∘ sel := by
    funext n
    exact congrFun hwLast (κ n)
  refine ⟨⟨sel,hSel,m,hm,W,(fun i n ↦ hw i (κ n)),(fun i ↦ (hw₀ i).comp hκ.tendsto_atTop),
    hWFirst,hWLast,(fun i j h ↦ (hwRad i j h).comp hκ.tendsto_atTop),old,
    (fun i ↦ congrArg (fun r ↦ r ∘ κ) (hOld i)),F,
    (fun i ↦ (hF i 0).2 (Or.inl rfl)),?_,?_⟩,points,hSources,hF⟩
  · intro i A hA hAF k
    exact hTests i A hA hAF k
  · intro i d hd hd₁ hd₂
    have hh := native_radial_gap_exclusion_refine
      (fun j ↦ nativeRadialDistance (fun j ↦ P.center j ∘ τ) inner j (ε ∘ τ))
      (hw i.castSucc) (hw i.succ) (hwRad _ _ (by change i.val < i.val+1; omega))
      (hGap i) hκ hd hd₁ hd₂
    intro j
    have hEq : nativeRadialDistance (fun j ↦ P.center j ∘ sel) inner j (W 0) =
        nativeRadialDistance (fun j ↦ P.center j ∘ τ) inner j (ε ∘ τ) ∘ κ := by
      funext n
      simp only [nativeRadialDistance,Function.comp_def,hWFirst,sel]
    rw [hEq]
    exact hh j

end ActualRoot

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_interior_common_finite_old_fences_with_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_interior_common_finite_old_fences_with_sources

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_moving_root_native_fences_with_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_moving_root_native_fences_with_sources

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_moving_root_ordered_bands_with_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_moving_root_ordered_bands_with_sources
