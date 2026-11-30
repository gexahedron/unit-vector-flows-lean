module

public import JainFirst.StripRelativeClassSquare
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Contractible
import all JainFirst.RelativeEvaluation
import all JainFirst.StripRelativeClassSquare
import all TauCeti.Algebra.Homology.HomotopyCofiber
import all TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import all Mathlib.AlgebraicTopology.SingularHomology.Basic
import all Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic

/-!
# Integral labelled filling for the strip subdivision problem

The universal source of a sewn strip is a square with two contractible horizontal
labels. Positive-degree singular cycles in these three spaces bound, by the
integrated singular-chain acyclicity theorem. The resulting explicit cone boundary
shows that any closed two-chain with cyclic labelled sides has zero full integral
labelled class. No area or Maslov quotient is used.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits HomologicalComplex TauCeti
open HomologicalComplex.homotopyCofiber

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ

private theorem d_side_two {X : TopCat.{0}} (L : Fin 2 → Set X) (j : Fin 2)
    (m : (Cₛ (TopCat.of (L j))).X 2) :
    (labelledChains X L).d 2 1 (PolygonClass.side L j 2 m) =
      PolygonClass.side L j 1 ((Cₛ (TopCat.of (L j))).d 2 1 m) := by
  change (labelledChains X L).d 2 1
      ((Sigma.ι (fun j ↦ Cₛ (TopCat.of (L j))) j).f 2 m) = _
  rw [← ModuleCat.comp_apply, (Sigma.ι (fun j ↦ Cₛ (TopCat.of (L j))) j).comm 2 1,
    ModuleCat.comp_apply]
  rfl

/-- Contractible ambient and labelled source spaces fill the entire integral cone
class, provided its actual displayed side chains are cycles and its ambient boundary
is their actual inclusion. These are chain equalities, not assigned class values. -/
theorem ofChains_eq_zero_of_contractible_sides {X : TopCat.{0}} [ContractibleSpace X]
    (L : Fin 2 → Set X) [∀ j, ContractibleSpace (L j)]
    (c : (Cₛ X).X 2) (l₀ : (Cₛ (TopCat.of (L 0))).X 1)
    (l₁ : (Cₛ (TopCat.of (L 1))).X 1)
    (h₀ : (Cₛ (TopCat.of (L 0))).d 1 0 l₀ = 0)
    (h₁ : (Cₛ (TopCat.of (L 1))).d 1 0 l₁ = 0)
    (hc : (Cₛ X).d 2 1 c = (labelledInclusion X L).f 1
      (PolygonClass.side L 0 1 l₀ + PolygonClass.side L 1 1 l₁)) :
    PolygonClass.ofChains L c
      (PolygonClass.side L 0 1 l₀ + PolygonClass.side L 1 1 l₁) = 0 := by
  obtain ⟨m₀, hm₀⟩ := singularChains_exists_d_eq_of_d_eq_zero (k := ℤ)
    (TopCat.of (L 0)) 0 l₀ h₀
  obtain ⟨m₁, hm₁⟩ := singularChains_exists_d_eq_of_d_eq_zero (k := ℤ)
    (TopCat.of (L 1)) 0 l₁ h₁
  change (Cₛ (TopCat.of (L 0))).X 2 at m₀
  change (Cₛ (TopCat.of (L 1))).X 2 at m₁
  change (Cₛ (TopCat.of (L 0))).d 2 1 m₀ = l₀ at hm₀
  change (Cₛ (TopCat.of (L 1))).d 2 1 m₁ = l₁ at hm₁
  let m : (labelledChains X L).X 2 :=
    PolygonClass.side L 0 2 m₀ + PolygonClass.side L 1 2 m₁
  have hm : (labelledChains X L).d 2 1 m =
      PolygonClass.side L 0 1 l₀ + PolygonClass.side L 1 1 l₁ := by
    dsimp only [m]
    rw [map_add, d_side_two, d_side_two, hm₀, hm₁]
  let f := labelledInclusion X L
  have hcycle : (Cₛ X).d 2 1 (c - f.f 2 m) = 0 := by
    rw [map_sub, hc, ← ModuleCat.comp_apply, f.comm 2 1, ModuleCat.comp_apply, hm]
    exact sub_self _
  obtain ⟨n, hn⟩ := singularChains_exists_d_eq_of_d_eq_zero (k := ℤ) X 1
    (c - f.f 2 m) hcycle
  change (Cₛ X).X 3 at n
  change (Cₛ X).d 3 2 n = c - f.f 2 m at hn
  let W : (polygonComplex X L).X 3 := inrX f 3 n + inlX f 2 3 rfl m
  have hW : (polygonComplex X L).d 3 2 W =
      inrX f 2 c - inlX f 1 2 rfl
        (PolygonClass.side L 0 1 l₀ + PolygonClass.side L 1 1 l₁) := by
    change d f 3 2 (inrX f 3 n + inlX f 2 3 rfl m) = _
    rw [map_add, ← ModuleCat.comp_apply (inrX f 3),
      ← ModuleCat.comp_apply (inlX f 2 3 rfl), inrX_d,
      inlX_d f 3 2 1 rfl rfl]
    change inrX f 2 ((Cₛ X).d 3 2 n) +
      (-inlX f 1 2 rfl ((labelledChains X L).d 2 1 m) + inrX f 2 (f.f 2 m)) = _
    rw [hn, hm, map_sub]
    abel
  have heq := JainFirst.ofChains_eq_of_eq_add_d c 0
    (PolygonClass.side L 0 1 l₀ + PolygonClass.side L 1 1 l₁) 0 W (by
      simpa only [map_zero, sub_zero] using hW.symm)
  simpa only [PolygonClass.ofChains, map_zero, sub_zero] using heq

end JainFirst.Native.BlockG2
