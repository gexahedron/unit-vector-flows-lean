module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Subpath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arcs contained in paths in locally real Hausdorff spaces

Finite interval subdivision reduces the original path to pieces contained
in real coordinate charts. The intermediate value theorem extracts an arc
from each original piece. Last-intersection trimming concatenates these
arcs without retaining loops. The final arc stays in the image of the
original path.

The elementary injective-concatenation and last-visit arguments are adapted
from TauCeti/Topology/Path/Basic.lean, source 6aee8e6b5fa1e9e5eb743d6010cc6623ef6370a8
(Apache 2.0, The Tau Ceti contributors). That later module is not present at
the project's pinned TauCeti revision; no dependency pin is changed here.
-/

public section

open Function Set
open scoped unitInterval Topology Convex

namespace JainFirst.Unconditional.CompactPathArcs

variable {X : Type*} [TopologicalSpace X]

private theorem convexComb_injective {a b : I} (hab : a ≠ b) :
    Injective (Icc.convexComb a b) := by
  intro s t h
  apply Subtype.ext
  have hab' : (b : ℝ) - (a : ℝ) ≠ 0 := by
    intro heq
    exact hab (Subtype.ext (sub_eq_zero.mp heq).symm)
  have heq := congrArg Subtype.val h
  simp only [Icc.coe_convexComb] at heq
  have hmul : ((s : ℝ) - (t : ℝ)) * ((b : ℝ) - (a : ℝ)) = 0 := by
    nlinarith [heq]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hab')

private theorem subpath_injective {x y : X} {γ : Path x y}
    (hγ : Injective γ) {s t : I} (hst : s ≠ t) :
    Injective (γ.subpath s t) :=
  hγ.comp (convexComb_injective hst)

private theorem range_subpath_subset {x y : X} (γ : Path x y) (s t : I) :
    range (γ.subpath s t) ⊆ range γ := by
  rw [γ.range_subpath]
  exact image_subset_range _ _

omit [TopologicalSpace X] in
private theorem value_eq_of_inter_singleton {A B : Type*}
    {f : A → X} {g : B → X} {p : X}
    (hmeet : range f ∩ range g = {p}) {s : A} {t : B}
    (h : f s = g t) : f s = p := by
  have hm : f s ∈ range f ∩ range g := ⟨⟨s, rfl⟩, ⟨t, h.symm⟩⟩
  simpa only [hmeet, mem_singleton_iff] using hm

private theorem injective_trans {x y z : X} {α : Path x y} {β : Path y z}
    (hα : Injective α) (hβ : Injective β)
    (hmeet : range α ∩ range β = {y}) : Injective (α.trans β) := by
  intro s t hst
  rw [Path.trans_apply, Path.trans_apply] at hst
  split_ifs at hst with hs ht ht
  · have h : (2 : ℝ) * s = 2 * t := congrArg Subtype.val (hα hst)
    exact Subtype.ext (by linarith)
  · have h2t : 2 * (t : ℝ) - 1 = 0 := congrArg Subtype.val
      (hβ ((hst.symm.trans (value_eq_of_inter_singleton hmeet hst)).trans β.source.symm))
    exact False.elim (ht (by linarith))
  · have h2s : 2 * (s : ℝ) - 1 = 0 := congrArg Subtype.val
      (hβ ((hst.trans (value_eq_of_inter_singleton hmeet hst.symm)).trans β.source.symm))
    exact False.elim (hs (by linarith))
  · have h : 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 := congrArg Subtype.val (hβ hst)
    exact Subtype.ext (by linarith)

/-- Last-intersection trimming joins two contained arcs, retaining only an
arc from the first source to the final target. -/
private theorem join_arcs [T2Space X] {x y z : X}
    (α : Path x y) (β : Path y z) (hα : Injective α) (hβ : Injective β)
    (hxz : x ≠ z) :
    ∃ δ : Path x z, Injective δ ∧ range δ ⊆ range α ∪ range β := by
  classical
  by_cases hz : z ∈ range α
  · obtain ⟨s, hs⟩ := hz
    have hs0 : s ≠ 0 := by
      intro hs0
      apply hxz
      simpa only [hs0, α.source] using hs
    let δ : Path x z := (α.subpath 0 s).cast α.source.symm hs.symm
    refine ⟨δ, subpath_injective hα (Ne.symm hs0), ?_⟩
    exact (range_subpath_subset α 0 s).trans subset_union_left
  · have hclosed : IsClosed (range α) := (isCompact_range α.continuous).isClosed
    have hcomp : IsCompact (β ⁻¹' range α) :=
      (hclosed.preimage β.continuous).isCompact
    have hne : (β ⁻¹' range α).Nonempty := by
      refine ⟨0, ?_⟩
      simpa only [mem_preimage, β.source] using α.target_mem_range
    obtain ⟨r, hr, hmax⟩ := hcomp.exists_isMaxOn hne continuous_id.continuousOn
    have hlast : ∀ q : I, r < q → β q ∉ range α := by
      intro q hq hmem
      exact (not_le_of_gt hq) (hmax hmem)
    obtain ⟨s, hs⟩ := hr
    have hr1 : r ≠ 1 := by
      intro hr1
      apply hz
      exact ⟨s, by simpa only [hr1, β.target] using hs⟩
    let B : Path (α s) z := (β.subpath r 1).cast hs β.target.symm
    have hB : Injective B := subpath_injective hβ hr1
    have hBrange : range B ⊆ range β := range_subpath_subset β r 1
    by_cases hs0 : s = 0
    · have hsource : x = α s := by simp only [hs0, α.source]
      exact ⟨B.cast hsource rfl, hB, hBrange.trans subset_union_right⟩
    · let A : Path x (α s) := (α.subpath 0 s).cast α.source.symm rfl
      have hA : Injective A := subpath_injective hα (Ne.symm hs0)
      have hArange : range A ⊆ range α := range_subpath_subset α 0 s
      have hmeet : range A ∩ range B = {α s} := by
        refine eq_singleton_iff_unique_mem.mpr ⟨⟨A.target_mem_range, B.source_mem_range⟩, ?_⟩
        intro v hv
        have hvα : v ∈ range α := hArange hv.1
        have hvB : v ∈ range (β.subpath r 1) := hv.2
        rw [β.range_subpath_of_le r 1 (unitInterval.le_one _)] at hvB
        obtain ⟨q, hq, hqv⟩ := hvB
        have hqr : q = r := by
          refine le_antisymm (le_of_not_gt ?_) hq.1
          intro hlt
          exact hlast q hlt (by simpa only [hqv] using hvα)
        exact hqv.symm.trans ((congrArg β hqr).trans hs.symm)
      refine ⟨A.trans B, injective_trans hA hB hmeet, ?_⟩
      rw [Path.trans_range]
      exact union_subset_union hArange hBrange

/-- In one real chart, IVT puts the straight coordinate segment inside the
image of the original path. Mapping it back gives the required arc. -/
private theorem arc_in_chart {x y : X} (γ : Path x y)
    (e : OpenPartialHomeomorph X ℝ) (hsource : ∀ t : I, γ t ∈ e.source)
    (hxy : x ≠ y) :
    ∃ α : Path x y, Injective α ∧ range α ⊆ range γ := by
  have hx : x ∈ e.source := by simpa only [γ.source] using hsource 0
  have hy : y ∈ e.source := by simpa only [γ.target] using hsource 1
  have hcoord : Continuous (fun t : I => e (γ t)) :=
    e.continuousOn.comp_continuous γ.continuous hsource
  have hpre : IsPreconnected (range (fun t : I => e (γ t))) :=
    isPreconnected_range hcoord
  have hsegment : uIcc (e x) (e y) ⊆ range (fun t : I => e (γ t)) :=
    hpre.ordConnected.uIcc_subset
      ⟨0, congrArg e γ.source⟩ ⟨1, congrArg e γ.target⟩
  let L : Path (e x) (e y) := Path.segment (e x) (e y)
  have hLrange : range L ⊆ range (fun t : I => e (γ t)) := by
    simpa only [L, Path.range_segment, segment_eq_uIcc] using hsegment
  have htarget : range L ⊆ e.target := by
    rintro a ha
    obtain ⟨t, rfl⟩ := hLrange ha
    exact e.map_source (hsource t)
  let α : Path x y := (L.map' (e.symm.continuousOn.mono htarget)).cast
    (e.left_inv hx).symm (e.left_inv hy).symm
  have hxy' : e x ≠ e y := fun h => hxy (e.injOn hx hy h)
  refine ⟨α, ?_, ?_⟩
  · intro s t h
    apply Path.segment_injective_of_ne hxy'
    exact e.symm.injOn (htarget (mem_range_self s)) (htarget (mem_range_self t)) h
  · rintro a ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := hLrange (mem_range_self t)
    refine ⟨s, ?_⟩
    change γ s = e.symm (L t)
    rw [← hs, e.left_inv (hsource s)]

/-- Every path with distinct endpoints in a Hausdorff locally real space
contains an injective path with those same endpoints. The range is only
required to be contained in the original range; the path may have loops. -/
theorem exists_injective_path_range_subset [T2Space X]
    (hloc : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℝ, x ∈ e.source)
    {x y : X} (γ : Path x y) (hxy : x ≠ y) :
    ∃ α : Path x y, Injective α ∧ range α ⊆ range γ := by
  classical
  choose e he using hloc
  obtain ⟨t, ht0, htmono, ⟨N, hN⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun z => (e z).open_source.preimage γ.continuous)
      (fun u _ => mem_iUnion.mpr ⟨γ u, he (γ u)⟩)
  have hall (n : ℕ) : x = γ (t n) ∨
      ∃ α : Path x (γ (t n)), Injective α ∧ range α ⊆ range γ := by
    induction n with
    | zero =>
      left
      simp only [ht0, γ.source]
    | succ n ih =>
      by_cases hnext : x = γ (t (n + 1))
      · exact Or.inl hnext
      right
      obtain ⟨z, hz⟩ := hsub n
      let β : Path (γ (t n)) (γ (t (n + 1))) := γ.subpath (t n) (t (n + 1))
      have hβsource : ∀ u : I, β u ∈ (e z).source := by
        intro u
        exact hz ⟨Icc.le_convexComb (htmono (Nat.le_succ n)) u,
          Icc.convexComb_le (htmono (Nat.le_succ n)) u⟩
      rcases ih with hold | ⟨α, hα, hαrange⟩
      · have hends : γ (t n) ≠ γ (t (n + 1)) := fun h => hnext (hold.trans h)
        obtain ⟨B, hB, hBrange⟩ := arc_in_chart β (e z) hβsource hends
        exact ⟨B.cast hold rfl, hB,
          hBrange.trans (range_subpath_subset γ (t n) (t (n + 1)))⟩
      · by_cases hends : γ (t n) = γ (t (n + 1))
        · exact ⟨α.cast rfl hends.symm, hα, hαrange⟩
        · obtain ⟨B, hB, hBrange⟩ := arc_in_chart β (e z) hβsource hends
          obtain ⟨A, hA, hArange⟩ := join_arcs α B hα hB hnext
          exact ⟨A, hA, hArange.trans (union_subset hαrange
            (hBrange.trans (range_subpath_subset γ (t n) (t (n + 1)))))⟩
  have hlast : γ (t N) = y := by
    rw [hN N le_rfl]
    exact γ.target
  rcases hall N with h | ⟨α, hα, hrange⟩
  · exact (hxy (h.trans hlast)).elim
  · exact ⟨α.cast rfl hlast.symm, hα, hrange⟩

/-- Original compact-interval contract: a continuous map from a closed
nondegenerate interval with distinct endpoint values contains an injective
unit-interval path joining those exact values. -/
theorem exists_injective_path_of_compact_interval [T2Space X]
    (hloc : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℝ, x ∈ e.source)
    {a b : ℝ} (hab : a < b) (h : Icc a b → X) (hh : Continuous h)
    (hne : h ⟨a, le_rfl, hab.le⟩ ≠ h ⟨b, hab.le, le_rfl⟩) :
    ∃ α : Path (h ⟨a, le_rfl, hab.le⟩) (h ⟨b, hab.le, le_rfl⟩),
      Injective α ∧ range α ⊆ range h := by
  let A : Icc a b := ⟨a, le_rfl, hab.le⟩
  let B : Icc a b := ⟨b, hab.le, le_rfl⟩
  let γ : Path (h A) (h B) := {
    toFun := fun t => h (Icc.convexComb A B t)
    continuous_toFun := hh.comp (Icc.continuous_convexComb A B)
    source' := by simp only [Icc.convexComb_zero]
    target' := by simp only [Icc.convexComb_one] }
  obtain ⟨α, hα, hrange⟩ := exists_injective_path_range_subset hloc γ hne
  refine ⟨α, hα, hrange.trans ?_⟩
  rintro x ⟨t, rfl⟩
  exact ⟨Icc.convexComb A B t, rfl⟩

end JainFirst.Unconditional.CompactPathArcs
