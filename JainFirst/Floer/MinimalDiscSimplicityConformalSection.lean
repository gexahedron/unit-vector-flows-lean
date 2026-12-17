module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Topology.Compactness.Lindelof

/-!
# Conformal sections on a full-measure open set

A holomorphic map with a regular preimage at every point of an open target set admits a
single conformal section after removing a null set. The construction chooses one local inverse
on each of a countable collection of disjoint open pieces.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace JainFirst.Floer

private theorem exists_conformal_section_ae_of_local_sections {p : ℂ → ℂ} {U T : Set ℂ}
    (hlocal : ∀ z ∈ T, ∃ (r : ℝ) (g : ℂ → ℂ), 0 < r ∧ ball z r ⊆ T ∧
      DifferentiableOn ℂ g (ball z r) ∧ MapsTo g (ball z r) U ∧
      EqOn (p ∘ g) id (ball z r)) :
    ∃ (s : Set ℂ) (f : ℂ → ℂ), IsOpen s ∧ s ⊆ T ∧ volume (T \ s) = 0 ∧
      DifferentiableOn ℂ f s ∧ InjOn f s ∧ MapsTo f s U ∧ EqOn (p ∘ f) id s := by
  classical
  obtain rfl | hT := T.eq_empty_or_nonempty
  · exact ⟨∅, fun _ ↦ 0, isOpen_empty, Subset.rfl, by simp, differentiableOn_empty,
      injOn_empty _, mapsTo_empty _ _, eqOn_empty _ _⟩
  have : Nonempty T := hT.to_subtype
  choose r g hr hball hg hmap hcomp using fun x : T ↦ hlocal x x.property
  obtain ⟨c, hc⟩ := (HereditarilyLindelofSpace.isLindelof T).indexed_countable_subcover
    (fun x : T ↦ ball x.val (r x)) (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩)
  let B (n : ℕ) := ball (c n).val (r (c n))
  let C (n : ℕ) := closedBall (c n).val (r (c n))
  let P (n : ℕ) := B n \ ⋃ i ∈ Finset.range n, C i
  let s := ⋃ n, P n
  have hP (n : ℕ) : IsOpen (P n) :=
    isOpen_ball.sdiff (isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall)
  have hinj : Pairwise (Disjoint on P) := by
    suffices hlt : ∀ i j, i < j → Disjoint (P i) (P j) by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact hlt i j h
      · exact (hlt j i h).symm
    intro i j hij
    exact disjoint_left.2 fun z hzi hzj ↦
      hzj.2 (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨Finset.mem_range.2 hij,
        ball_subset_closedBall hzi.1⟩⟩)
  have hsub : s ⊆ T := by
    intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.1 hz
    exact hball (c n) hn.1
  have hnull : volume (T \ s) = 0 := by
    refine measure_mono_null (t := ⋃ n, sphere (c n).val (r (c n))) ?_
      (measure_iUnion_null fun _ ↦ volume.addHaar_sphere _ _)
    intro z hz
    by_contra hzfront
    have hex : ∃ n, z ∈ B n := mem_iUnion.1 (hc hz.1)
    apply hz.2
    refine mem_iUnion.2 ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    intro hzclosed
    obtain ⟨i, hi⟩ := mem_iUnion.1 hzclosed
    obtain ⟨hi, hzi⟩ := mem_iUnion.1 hi
    have hlt := Finset.mem_range.1 hi
    have hnot : z ∉ B i := fun h ↦ (not_le_of_gt hlt) (Nat.find_min' hex h)
    exact hzfront (mem_iUnion.2 ⟨i, by
      rw [← closedBall_sdiff_ball]
      exact ⟨hzi, hnot⟩⟩)
  let f (z : ℂ) := if hz : z ∈ s then g (c (Classical.choose (mem_iUnion.1 hz))) z else 0
  have hval (n : ℕ) : EqOn f (g (c n)) (P n) := by
    intro z hz
    have hzs : z ∈ s := mem_iUnion.2 ⟨n, hz⟩
    dsimp only [f]
    rw [dite_eq_left hzs]
    let i := Classical.choose (mem_iUnion.1 hzs)
    have hi : z ∈ P i := Classical.choose_spec (mem_iUnion.1 hzs)
    have heq : i = n := by
      by_contra hne
      exact disjoint_left.mp (hinj hne) hi hz
    change g (c i) z = g (c n) z
    rw [heq]
  have hright : EqOn (p ∘ f) id s := by
    intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.1 hz
    exact (congrArg p (hval n hn)).trans (hcomp (c n) hn.1)
  refine ⟨s, f, isOpen_iUnion hP, hsub, hnull, ?_, ?_, ?_, hright⟩
  · intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.1 hz
    have hd : DifferentiableOn ℂ f (P n) := ((hg (c n)).mono sdiff_subset).congr (hval n)
    exact ((hd z hn).differentiableAt ((hP n).mem_nhds hn)).differentiableWithinAt
  · intro y hy z hz h
    exact (hright hy).symm.trans ((congrArg p h).trans (hright hz))
  · intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.1 hz
    rw [hval n hn]
    exact hmap (c n) hn.1

/-- A regular preimage of each target point gives a holomorphic right inverse on a full-measure
open subset of the target. The inverse is injective and takes values in the given open source. -/
theorem exists_conformal_section_ae_of_regular_fibres {p : ℂ → ℂ} {U T : Set ℂ}
    (hU : IsOpen U) (hT : IsOpen T) (hp : DifferentiableOn ℂ p U)
    (hreg : T ⊆ p '' {z ∈ U | deriv p z ≠ 0}) :
    ∃ (s : Set ℂ) (f : ℂ → ℂ), IsOpen s ∧ s ⊆ T ∧ volume (T \ s) = 0 ∧
      DifferentiableOn ℂ f s ∧ InjOn f s ∧ MapsTo f s U ∧ EqOn (p ∘ f) id s := by
  apply exists_conformal_section_ae_of_local_sections
  intro y hy
  obtain ⟨z, hz, rfl⟩ := hreg hy
  let V := {w ∈ U | deriv p w ≠ 0}
  have ha := hp.analyticOnNhd hU
  have hV : IsOpen V := ha.deriv.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  have hd := (ha z hz.1).hasStrictDerivAt.hasStrictFDerivAt_equiv hz.2
  let e := hd.toOpenPartialHomeomorph p
  have he : (e : ℂ → ℂ) = p := hd.toOpenPartialHomeomorph_coe
  have hye : p z ∈ e.target := hd.image_mem_toOpenPartialHomeomorph_target
  have hVe : e.symm (p z) ∈ V := by
    rw [← he, e.left_inv hd.mem_toOpenPartialHomeomorph_source]
    exact hz
  have hW : IsOpen (T ∩ (e.target ∩ e.symm ⁻¹' V)) :=
    hT.inter (e.isOpen_inter_preimage_symm hV)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds ⟨hy, hye, hVe⟩)
  refine ⟨r, e.symm, hr, hsub.trans inter_subset_left, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨_, hwt, hVw⟩ := hsub hw
    have hd' := (ha _ hVw.1).hasStrictDerivAt.hasStrictFDerivAt_equiv hVw.2
    have heq : p =ᶠ[𝓝 (e.symm w)] (e : ℂ → ℂ) := Eventually.of_forall (congrFun he.symm)
    exact (e.hasStrictFDerivAt_symm hwt (hd'.congr_of_eventuallyEq heq)).differentiableAt
      |>.differentiableWithinAt
  · intro w hw
    exact (hsub hw).2.2.1
  · intro w hw
    change p (e.symm w) = w
    rw [← he]
    exact e.right_inv (hsub hw).2.1

end JainFirst.Floer
