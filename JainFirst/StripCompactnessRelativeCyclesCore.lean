module

public import JainFirst.RelativeEvaluationCore
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
import all JainFirst.RelativeEvaluationCore
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Closed labelled classes are sums of relative disc classes

If the ambient first integral homology vanishes, a closed class in the labelled
polygon complex is a sum of classes supported on the individual boundary labels.
The labels remain distinct, including for a repeated Lagrangian. No geometric
compactness, prism, area identity, or index comparison is assumed here.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits HomologicalComplex TauCeti
open HomologicalComplex.homotopyCofiber
open scoped BigOperators

namespace JainFirst.StripCompactness

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ

variable {ι : Type} {X : TopCat.{0}} (L : ι → Set X)

private def projection [DecidableEq ι] (j : ι) :
    labelledChains X L ⟶ Cₛ (TopCat.of (L j)) :=
  Sigma.desc fun k ↦ if h : k = j then eqToHom (congrArg (fun a ↦ Cₛ (TopCat.of (L a))) h)
    else 0

private theorem side_projection [DecidableEq ι] (j k : ι) (n : ℕ) :
    PolygonClass.side L k n ≫ (projection L j).f n =
      if h : k = j then eqToHom (congrArg (fun a ↦ (Cₛ (TopCat.of (L a))).X n) h)
      else 0 := by
  change (Sigma.ι (fun a ↦ Cₛ (TopCat.of (L a))) k).f n ≫ _ = _
  rw [← comp_f, projection, Sigma.ι_comp_desc]
  split_ifs with h
  · subst k
    simp
  · simp

set_option backward.isDefEq.respectTransparency false in
private theorem sum_projection_side [Fintype ι] [DecidableEq ι] (n : ℕ) :
    ∑ j, (projection L j).f n ≫ PolygonClass.side L j n = 𝟙 _ := by
  rw [← cancel_epi (sigmaComparison (eval _ _ n) (fun a ↦ Cₛ (TopCat.of (L a))))]
  apply Sigma.hom_ext
  intro k
  simp only [Preadditive.comp_sum, ι_comp_sigmaComparison_assoc]
  change (∑ j, PolygonClass.side L k n ≫
    ((projection L j).f n ≫ PolygonClass.side L j n)) = PolygonClass.side L k n
  rw [Finset.sum_eq_single k]
  · rw [← Category.assoc, side_projection]
    simp
  · intro j _ hj
    rw [← Category.assoc, side_projection]
    simp [Ne.symm hj]
  · simp

private theorem exists_ofChains (a : PolygonClass X L) :
    ∃ (c : (Cₛ X).X 2) (l : (labelledChains X L).X 1),
      a = PolygonClass.ofChains L c l := by
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective ((polygonComplex X L).pOpcycles 2)).mp
    inferInstance a
  let f := labelledInclusion X L
  have hsplit : fstX f 2 1 rfl ≫ inlX f 1 2 rfl + sndX f 2 ≫ inrX f 2 = 𝟙 _ := by
    apply ext_to_X f 2 1 rfl <;>
      simp only [Preadditive.add_comp, Category.assoc, inlX_fstX f 1 2 rfl,
        inrX_fstX f 2 1 rfl, inlX_sndX f 1 2 rfl, inrX_sndX, Category.comp_id,
        comp_zero, add_zero, zero_add, Category.id_comp]
  refine ⟨sndX f 2 x, -fstX f 2 1 rfl x, ?_⟩
  rw [← hx]
  change (polygonComplex X L).pOpcycles 2 x = (polygonComplex X L).pOpcycles 2 _
  congr 1
  have h := ConcreteCategory.congr_hom hsplit x
  change inlX f 1 2 rfl (fstX f 2 1 rfl x) + inrX f 2 (sndX f 2 x) = x at h
  rw [map_neg, sub_neg_eq_add, add_comm]
  exact h.symm

private theorem exists_filling_of_exactAt_one (hX : (Cₛ X).ExactAt 1)
    (c : (Cₛ X).X 1) (hc : (Cₛ X).d 1 0 c = 0) :
    ∃ b : (Cₛ X).X 2, (Cₛ X).d 2 1 b = c := by
  rw [(Cₛ X).exactAt_iff' 2 1 0 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hX
  exact hX c hc

set_option backward.isDefEq.respectTransparency false in
/-- In an ambient space with zero first integral homology, a closed labelled class
is a sum of ordinary relative classes on the individual labels. One label suffices
to absorb the remaining absolute class. -/
theorem exists_disc_sum_of_boundary_eq_zero [Fintype ι] (j₀ : ι)
    (hX : (Cₛ X).ExactAt 1) (a : PolygonClass X L)
    (ha : PolygonClass.boundary L a = 0) :
    ∃ z : ∀ j, ↥((TopPair.ofSubset (L j)).singularHomology Zₘ 2),
      a = ∑ j, PolygonClass.disc L j (z j) := by
  classical
  obtain ⟨c, l, rfl⟩ := exists_ofChains L a
  let f := labelledInclusion X L
  rw [PolygonClass.boundary_ofChains] at ha
  change inrX f 1 ((Cₛ X).d 2 1 c - f.f 1 l) +
      inlX f 0 1 rfl ((labelledChains X L).d 1 0 l) = 0 at ha
  have hdc : (Cₛ X).d 2 1 c = f.f 1 l := by
    have h := congrArg (sndX f 1) ha
    rw [map_add, ← ModuleCat.comp_apply (inrX f 1),
      ← ModuleCat.comp_apply (inlX f 0 1 rfl), inrX_sndX, inlX_sndX f 0 1 rfl] at h
    simpa using (sub_eq_zero.mp (show (Cₛ X).d 2 1 c - f.f 1 l = 0 by simpa using h))
  have hdl : (labelledChains X L).d 1 0 l = 0 := by
    have h := congrArg (fstX f 1 0 rfl) ha
    rw [map_add, ← ModuleCat.comp_apply (inrX f 1),
      ← ModuleCat.comp_apply (inlX f 0 1 rfl), inrX_fstX f 1 0 rfl,
      inlX_fstX f 0 1 rfl] at h
    simpa using h
  let q (j : ι) := (projection L j).f 1 l
  have hq (j : ι) : (Cₛ (TopCat.of (L j))).d 1 0 (q j) = 0 := by
    change ((projection L j).f 1 ≫ (Cₛ (TopCat.of (L j))).d 1 0) l = 0
    rw [(projection L j).comm, ModuleCat.comp_apply, hdl, map_zero]
  let i (j : ι) : (Cₛ (TopCat.of (L j))) ⟶ Cₛ X :=
    SSet.chainComplexMap
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (L j)))) Zₘ
  have hfill (j : ι) : ∃ b : (Cₛ X).X 2, (Cₛ X).d 2 1 b = (i j).f 1 (q j) := by
    apply exists_filling_of_exactAt_one hX
    rw [← ModuleCat.comp_apply, (i j).comm, ModuleCat.comp_apply, hq, map_zero]
  choose b hb using hfill
  have hsplit : ∑ j, PolygonClass.side L j 1 (q j) = l := by
    have h := ConcreteCategory.congr_hom (sum_projection_side L 1) l
    simpa only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.comp_apply,
      ModuleCat.id_apply] using h
  have hincl (j : ι) : PolygonClass.side L j 1 ≫ f.f 1 = (i j).f 1 := by
    change (Sigma.ι (fun a ↦ Cₛ (TopCat.of (L a))) j).f 1 ≫ _ = _
    rw [← comp_f]
    dsimp only [f, labelledInclusion, i]
    rw [Sigma.ι_comp_desc]
  have hrem : (Cₛ X).d 2 1 (c - ∑ j, b j) = 0 := by
    rw [map_sub, map_sum, hdc]
    apply sub_eq_zero.mpr
    rw [← hsplit, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hb, ← ModuleCat.comp_apply, hincl]
  obtain ⟨r, _, hr⟩ := PolygonClass.disc_ofChains L j₀ (c - ∑ j, b j) 0
    (by
      change (Cₛ X).d 2 1 (c - ∑ j, b j) = (i j₀).f 1 0
      rw [map_zero]
      exact hrem)
  have hz (j : ι) := PolygonClass.disc_ofChains L j (b j) (q j) (hb j)
  choose z _ hz using hz
  let w (j : ι) : ↥((TopPair.ofSubset (L j)).singularHomology Zₘ 2) :=
    ((TopPair.ofSubset (L j)).singularChainComplex Zₘ).homologyπ 2 (z j)
  let r' := ((TopPair.ofSubset (L j₀)).singularChainComplex Zₘ).homologyπ 2 r
  refine ⟨Function.update w j₀ (w j₀ + r'), ?_⟩
  have hupdate (j : ι) :
      PolygonClass.disc L j (Function.update w j₀ (w j₀ + r') j) =
        PolygonClass.disc L j (w j) + if j = j₀ then PolygonClass.disc L j₀ r' else 0 := by
    by_cases h : j = j₀
    · subst j
      simp only [Function.update_self, map_add, ↓reduceIte]
    · simp only [Function.update_of_ne h, h, ↓reduceIte, add_zero]
  rw [show (∑ j, PolygonClass.disc L j (Function.update w j₀ (w j₀ + r') j)) =
      (∑ j, PolygonClass.disc L j (w j)) + PolygonClass.disc L j₀ r' by
        simp only [hupdate, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]]
  have hsum : (∑ j, PolygonClass.ofChains L (b j) (PolygonClass.side L j 1 (q j))) =
      PolygonClass.ofChains L (∑ j, b j) l := by
    rw [← hsplit]
    unfold PolygonClass.ofChains
    simp only [map_sum, map_sub, Finset.sum_sub_distrib]
  change _ = (∑ j, PolygonClass.disc L j
    (((TopPair.ofSubset (L j)).singularChainComplex Zₘ).homologyπ 2 (z j))) + _
  simp only [hz]
  rw [hsum, show PolygonClass.disc L j₀ r' = PolygonClass.ofChains L (c - ∑ j, b j) 0 by
    simpa only [map_zero] using hr, ← PolygonClass.ofChains_add]
  congr 1 <;> abel

/-- Simply connected ambient spaces have an exact integral singular chain complex
in degree one. This discharges the topological premise of the disc decomposition. -/
theorem exactAt_one_of_simplyConnected [SimplyConnectedSpace X] (x : X) :
    (Cₛ X).ExactAt 1 := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  let : Subsingleton (Group.Abelianization (FundamentalGroup X x)) :=
    (Group.Abelianization.surjective_of _).subsingleton
  change IsZero (((singularChains ℤ).obj X).homology 1)
  have := (HurewiczOne.hurewiczHomologyAddEquiv (X := X) x).surjective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- A closed labelled class in a simply connected ambient space is a sum of
relative classes on its individual labels. There is no extraction hypothesis. -/
theorem exists_disc_sum_of_simplyConnected [Fintype ι] [SimplyConnectedSpace X]
    (x : X) (j₀ : ι) (a : PolygonClass X L) (ha : PolygonClass.boundary L a = 0) :
    ∃ z : ∀ j, ↥((TopPair.ofSubset (L j)).singularHomology Zₘ 2),
      a = ∑ j, PolygonClass.disc L j (z j) :=
  exists_disc_sum_of_boundary_eq_zero L j₀ (exactAt_one_of_simplyConnected x) a ha

/-- Periods on the individual relative groups control differences of labelled
classes with identical end data. In particular, common relative monotonicity
gives discrete periods without assuming an energy-index identity for strips. -/
theorem exists_int_period_of_boundary_eq [Fintype ι] (j₀ : ι)
    (hX : (Cₛ X).ExactAt 1) (area : PolygonClass X L →+ ℝ) (q : ℝ)
    (hperiod : ∀ j (z : ↥((TopPair.ofSubset (L j)).singularHomology Zₘ 2)),
      ∃ k : ℤ, area (PolygonClass.disc L j z) = q * k)
    {a b : PolygonClass X L} (hboundary : PolygonClass.boundary L a =
      PolygonClass.boundary L b) :
    ∃ k : ℤ, area a - area b = q * k := by
  have hab : PolygonClass.boundary L (a - b) = 0 := by
    rw [map_sub, hboundary, sub_self]
  obtain ⟨z, hz⟩ := exists_disc_sum_of_boundary_eq_zero L j₀ hX (a - b) hab
  choose k hk using fun j ↦ hperiod j (z j)
  refine ⟨∑ j, k j, ?_⟩
  rw [← map_sub, hz, map_sum]
  simp only [hk, Int.cast_sum, Finset.mul_sum]

end JainFirst.StripCompactness
