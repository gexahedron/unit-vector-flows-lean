module

public import JainFirst.Topology.ProperRay
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Algebra.CharP.Defs
import JainFirst.Pairwise.NativeCylindricalWeightBoundaryParity
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Tactic.Linarith

/-!
# Weighted ends of a locally real space

Cut the original space one unit inside pairwise disjoint open ray images.
An exact strict-tail identity transfers the sequential hypothesis from the
given curves to the cut. In particular no injectivity of those curves or
topology on an enlarged set of ends is required.
-/

open Filter Function Set Topology TopologicalSpace TauCeti
open scoped Manifold

namespace JainFirst.Topology

open ProperRay

variable {X B R : Type*} [TopologicalSpace X] {c : B → HalfRay → X}

private theorem times_cofinal {u : HalfRay → X} (r : ExactProperRay u) :
    Tendsto r.times atTop atTop := by
  have lower (n : ℕ) : (n : ℝ) ≤ (r.times n).val := by
    induction n with
    | zero => rw [Nat.cast_zero]; exact (r.times 0).property
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (add_le_add_left ih 1).trans (r.times_step n)
  refine tendsto_atTop.2 fun t ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_gt t.val
  filter_upwards [eventually_ge_atTop m] with n hn
  exact show t.val ≤ (r.times n).val from
    hm.le.trans ((Nat.cast_le.mpr hn).trans (lower n))

omit [TopologicalSpace X] in
private theorem tail_mono (u : HalfRay → X) {s t : HalfRay} (h : s ≤ t) :
    oldTail u t ⊆ oldTail u s :=
  image_mono (preimage_mono (Ioi_subset_Ioi (show s.val ≤ t.val from h)))

private def tail (r : ∀ i, ExactProperRay (c i)) (n : ℕ) (i : B) : Set X :=
  (r i).gamma '' rayAbove n

private theorem tail_open (loc : LocallyReal X) (r : ∀ i, ExactProperRay (c i))
    (n : ℕ) (i : B) : IsOpen (tail r n i) := by
  have eq : tail r n i = range ((r i).gamma ∘ aboveRayInclusion n) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u.val, hu⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨aboveRayInclusion n t, t.property, rfl⟩
  rw [eq]
  exact (isOpenEmbedding_aboveRay loc (r i).gamma_continuous (r i).gamma_injective n).isOpen_range

/-- At one common integer, all strict tails are disjoint and already
carry their assigned weights. The thresholds may initially depend on
each ordered pair of ends. -/
private theorem choose_cut [Fintype B] (r : ∀ i, ExactProperRay (c i))
    (sep : ∀ i j, i ≠ j → ∃ s t, Disjoint (oldTail (c i) s) (oldTail (c j) t))
    {w : X → R} {v : B → R}
    (wt : ∀ i, ∀ᶠ t in atTop, w (c i t) = v i) :
    ∃ n : ℕ, Pairwise (Disjoint on tail r n) ∧ ∀ i, ∀ x ∈ tail r n i, w x = v i := by
  have hsep : ∀ᶠ n in atTop, Pairwise (Disjoint on tail r n) := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hne ↦ (hne h).elim
    obtain ⟨s, t, hd⟩ := sep i j h
    filter_upwards [(times_cofinal (r i)).eventually (eventually_ge_atTop s),
      (times_cofinal (r j)).eventually (eventually_ge_atTop t)] with n hi hj
    intro _
    change Disjoint ((r i).gamma '' rayAbove n) ((r j).gamma '' rayAbove n)
    rw [(r i).strict_tails, (r j).strict_tails]
    exact hd.mono (tail_mono _ hi) (tail_mono _ hj)
  have hw : ∀ᶠ n in atTop, ∀ i, ∀ x ∈ tail r n i, w x = v i := by
    refine eventually_all.mpr fun i ↦ ?_
    obtain ⟨s, hs⟩ := eventually_atTop.1 (wt i)
    filter_upwards [(times_cofinal (r i)).eventually (eventually_ge_atTop s)] with n hn
    unfold tail
    rw [(r i).strict_tails]
    rintro _ ⟨t, ht, rfl⟩
    exact hs t (hn.trans (show (r i).times n < t from ht).le)
  exact (hsep.and hw).exists

private def core (r : ∀ i, ExactProperRay (c i)) (n : ℕ) : Set X :=
  (⋃ i, tail r (n + 1) i)ᶜ

/-- Only the original tail alternatives are used to prevent escape from
the core. Countable compactness suffices by second countability. -/
private theorem core_compact [SecondCountableTopology X] (loc : LocallyReal X)
    (r : ∀ i, ExactProperRay (c i)) (n : ℕ)
    (exhaust : ∀ u : ℕ → X, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∃ x, Tendsto (u ∘ σ) atTop (𝓝 x)) ∨
       ∃ i, ∀ t, ∀ᶠ k in atTop, u (σ k) ∈ oldTail (c i) t)) :
    IsCompact (core r n) := by
  have closed : IsClosed (core r n) :=
    (isOpen_iUnion (tail_open loc r (n + 1))).isClosed_compl
  have seq : IsSeqCompact (core r n) := by
    intro u hu
    obtain ⟨σ, hσ, h | ⟨i, h⟩⟩ := exhaust u
    · obtain ⟨x, hx⟩ := h
      exact ⟨x, closed.mem_of_tendsto hx (Eventually.of_forall fun k ↦ hu (σ k)), σ, hσ, hx⟩
    · obtain ⟨k, hk⟩ := (h ((r i).times (n + 1))).exists
      rw [← (r i).strict_tails] at hk
      exact (hu (σ k) (mem_iUnion.mpr ⟨i, hk⟩)).elim
  exact seq.isCountablyCompact.isCompact

/-- In an open tail the cut keeps exactly the preceding half-closed
unit interval. No other end can remove a point of this interval. -/
private theorem mem_core_iff (r : ∀ i, ExactProperRay (c i)) (n : ℕ)
    (hd : Pairwise (Disjoint on tail r n)) (i : B) {t : HalfRay} (ht : (n : ℝ) < t.val) :
    (r i).gamma t ∈ core r n ↔ t.val ≤ ((n + 1 : ℕ) : ℝ) := by
  constructor
  · intro h
    exact le_of_not_gt fun hgt ↦ h (mem_iUnion.mpr ⟨i, t, hgt, rfl⟩)
  · intro h hx
    obtain ⟨j, u, hu, eq⟩ := mem_iUnion.mp hx
    have hu' : ((n + 1 : ℕ) : ℝ) < u.val := hu
    by_cases hij : i = j
    · subst j
      exact hu'.not_ge (((r i).gamma_injective eq).symm ▸ h)
    · have hnu : (n : ℝ) < u.val := lt_trans (by simp) hu'
      exact disjoint_left.mp (hd hij) ⟨t, ht, rfl⟩ ⟨u, hnu, eq⟩

private def back (n : ℕ) (u : Ico (0 : ℝ) 1) : HalfRay :=
  ⟨((n + 1 : ℕ) : ℝ) - u.val, sub_nonneg.mpr (u.property.2.le.trans (by simp))⟩

private theorem back_gt (n : ℕ) (u : Ico (0 : ℝ) 1) : (n : ℝ) < (back n u).val := by
  change (n : ℝ) < ((n + 1 : ℕ) : ℝ) - u.val
  rw [Nat.cast_succ]
  linarith [u.property.2]

private theorem back_embedding (n : ℕ) : IsEmbedding (back n) := by
  apply (IsEmbedding.subtypeVal (p := fun s : ℝ ↦ s ∈ Ici (0 : ℝ))).of_comp_iff.mp
  exact (Homeomorph.subLeft ((n + 1 : ℕ) : ℝ)).isEmbedding.comp IsEmbedding.subtypeVal

/-- The embedding of the half interval into the core has open range
there because it is exactly the intersection with the earlier open tail. -/
private theorem cut_chart (loc : LocallyReal X) (r : ∀ i, ExactProperRay (c i))
    (n : ℕ) (hd : Pairwise (Disjoint on tail r n)) (i : B)
    {x : core r n} (hx : x.val = (r i).gamma (rayNat (n + 1))) :
    ∃ N ∈ 𝓝 x, ∃ (ε : ℝ) (hε : 0 < ε) (e : Ico (0 : ℝ) ε ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hε⟩ : core r n) = x := by
  let f (u : Ico (0 : ℝ) 1) : core r n :=
    ⟨(r i).gamma (back n u), (mem_core_iff r n hd i (back_gt n u)).2
      (sub_le_self _ u.property.1)⟩
  have he : IsClosedEmbedding (r i).gamma :=
    .of_continuous_injective_isClosedMap (r i).gamma_continuous
      (r i).gamma_injective (r i).gamma_proper.isClosedMap
  have hf : IsEmbedding f :=
    (he.isEmbedding.comp (back_embedding n)).codRestrict (core r n) _
  have hr : range f = (Subtype.val : core r n → X) ⁻¹' tail r n i := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨back n u, back_gt n u, rfl⟩
    · rintro ⟨t, ht, heq⟩
      have ht' : (n : ℝ) < t.val := ht
      have hle := (mem_core_iff r n hd i ht').1 (heq.symm ▸ y.property)
      let u : Ico (0 : ℝ) 1 := ⟨((n + 1 : ℕ) : ℝ) - t.val, sub_nonneg.mpr hle, by
        rw [Nat.cast_succ]; linarith⟩
      have hback : back n u = t := Subtype.ext (sub_sub_cancel _ _)
      exact ⟨u, Subtype.ext ((congrArg (r i).gamma hback).trans heq)⟩
  have ho : IsOpen (range f) := hr ▸ (tail_open loc r n i).preimage continuous_subtype_val
  have hz : f ⟨0, left_mem_Ico.2 zero_lt_one⟩ = x := by
    apply Subtype.ext
    rw [hx]
    exact congrArg (r i).gamma (Subtype.ext (sub_zero _))
  exact ⟨range f, ho.mem_nhds ⟨_, hz⟩, 1, zero_lt_one, hf.toHomeomorph, hz⟩

/-- Away from the cut points the closed tails can all be avoided
simultaneously. Restrict an original real chart to this open set. -/
private theorem other_chart [Fintype B] (loc : LocallyReal X)
    (r : ∀ i, ExactProperRay (c i)) (n : ℕ) (x : core r n)
    (hx : ∀ i, x.val ≠ (r i).gamma (rayNat (n + 1))) :
    ∃ N ∈ 𝓝 x, ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N) := by
  let D := ⋃ i, (r i).gamma '' rayAtLeast (n + 1)
  have hc : IsClosed D := isClosed_iUnion_of_finite fun i ↦
    (r i).gamma_proper.isClosedMap _ (isClosed_Ici.preimage continuous_subtype_val)
  have hD : Dᶜ ⊆ core r n := by
    intro y hy h
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp h
    exact hy (mem_iUnion.mpr ⟨i, t, (show ((n + 1 : ℕ) : ℝ) < t.val from ht).le, rfl⟩)
  have hxd : x.val ∈ Dᶜ := by
    intro h
    obtain ⟨i, t, ht, eq⟩ := mem_iUnion.mp h
    rcases (show ((n + 1 : ℕ) : ℝ) ≤ t.val from ht).eq_or_lt with h' | h'
    · exact hx i (eq.symm.trans (congrArg (r i).gamma (Subtype.ext h'.symm)))
    · exact x.property (mem_iUnion.mpr ⟨i, t, h', eq⟩)
  obtain ⟨W, hW, hxW, p, hp⟩ := loc x.val
  let A := W ∩ Dᶜ
  have ho : IsOpen A := hW.inter hc.isOpen_compl
  let j : A → core r n := Set.inclusion (inter_subset_right.trans hD)
  have hj : IsOpenEmbedding j := .inclusion _ (ho.preimage continuous_subtype_val)
  have hi : IsOpenEmbedding (Set.inclusion (show A ⊆ W from inter_subset_left)) :=
    .inclusion _ (ho.preimage continuous_subtype_val)
  have hφ := hp.comp hi
  exact ⟨range j, hj.isOpen_range.mem_nhds ⟨⟨x.val, hxW, hxd⟩, rfl⟩, _,
    hφ.isOpen_range, ⟨hφ.isEmbedding.toHomeomorph.symm.trans hj.isEmbedding.toHomeomorph⟩⟩

/-- **Cutting off weighted ends.** A sequence has a subsequence converging
in the original space or eventually in every prescribed strict tail of one
fixed end. Each given curve may retrace its path. Only distinct ends must
have disjoint sufficiently late tails. -/
public theorem cut_weighted_ends [T2Space X] [SecondCountableTopology X]
    [Fintype B] [CommRing R] [CharP R 2] (loc : LocallyReal X)
    (w : X → R) (hw : IsLocallyConstant w) (v : B → R)
    (c : B → HalfRay → X) (hc : ∀ i, Continuous (c i))
    (escape : ∀ i, EscapesCompacts (c i))
    (wt : ∀ i, ∀ᶠ t in atTop, w (c i t) = v i)
    (sep : ∀ i j, i ≠ j → ∃ s t, Disjoint (oldTail (c i) s) (oldTail (c j) t))
    (exhaust : ∀ u : ℕ → X, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∃ x, Tendsto (u ∘ σ) atTop (𝓝 x)) ∨
       ∃ i, ∀ t, ∀ᶠ k in atTop, u (σ k) ∈ oldTail (c i) t)) :
    ∑ i, v i = 0 := by
  let r (i : B) := Classical.choice (exists_exactProperRay loc (c i) (hc i) (escape i))
  obtain ⟨n, hd, hwv⟩ := choose_cut r sep wt
  have hn : (n : ℝ) < (rayNat (n + 1)).val := by simp
  let b (i : B) : core r n :=
    ⟨(r i).gamma (rayNat (n + 1)), (mem_core_iff r n hd i hn).2 le_rfl⟩
  have hb (i : B) : (b i).val ∈ tail r n i := ⟨_, hn, rfl⟩
  have hinj : Injective b := by
    intro i j h
    exact of_not_not fun hne ↦ disjoint_left.mp (hd hne) (hb i) (h.symm ▸ hb j)
  let : CompactSpace (core r n) := isCompact_iff_compactSpace.mp (core_compact loc r n exhaust)
  obtain ⟨atlas, boundary⟩ := exists_chartedSpace_euclideanHalfSpace_one_boundary_eq
    (F := ℝ) (B := range b) (Module.finrank_self ℝ)
    (by rintro _ ⟨i, rfl⟩; exact cut_chart loc r n hd i rfl)
    (fun x hx ↦ other_chart loc r n x fun i hi ↦ hx ⟨i, Subtype.ext hi.symm⟩)
  let : TopologicalSpace R := ⊥
  let : DiscreteTopology R := ⟨rfl⟩
  calc
    ∑ i, v i = ∑ i, w (b i).val :=
      Finset.sum_congr rfl fun i _ ↦ (hwv i _ (hb i)).symm
    _ = 0 := Pairwise.NativeCylindricalWeightedBoundary.weight_sum_eq_zero b hinj boundary
      (w ∘ Subtype.val) (hw.continuous.comp continuous_subtype_val)

end JainFirst.Topology
