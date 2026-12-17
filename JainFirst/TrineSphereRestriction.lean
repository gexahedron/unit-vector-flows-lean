module

public import JainFirst.TrineExactSequence
public import JainFirst.TrineIntersectionSphere
import Mathlib.Tactic.Abel

/-! # Determining relative trine homomorphisms on spheres (§4.1) -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicTopology TauCeti
namespace JainFirst

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Zc" => ModuleCat.of ℤ ℤ
local notation "π₂" => (trinePair.singularHomologyπ Zc 2).hom

/-- The boundary is valued in H₁(SO(3)) = ℤ/2. Twice every relative
class therefore lifts to an ambient sphere class by exactness. -/
theorem trine_double_lifts (x : ↥(trinePair.singularHomology Zc 2)) :
    ∃ a : IntegralSecondHomology TrineProduct, π₂ a = x + x := by
  let δ := (trinePair.singularHomologyδ Zc 2 1).hom
  let e := singularHomologyOneIntOfRealProjectiveThree trineHomeomorphRealProjectiveThree
  apply (ShortComplex.moduleCat_exact_iff _).mp shortExact_trinePair.exact
  change δ (x + x) = 0
  apply e.injective
  calc
    e (δ (x + x)) = e (δ x) + e (δ x) :=
      (congrArg e (δ.map_add x x)).trans (e.map_add _ _)
    _ = 0 := CharTwo.add_self_eq_zero _
    _ = e 0 := e.map_zero.symm

/-- In particular integer-valued Maslov and intersection maps and real-valued
area maps are determined by their restrictions to ambient homology. -/
theorem trine_relative_ext {B : Type} [AddCommGroup B]
    (hd : Function.Injective (fun b : B => b + b))
    (f g : ↥(trinePair.singularHomology Zc 2) →ₗ[ℤ] B)
    (hs : ∀ a, f (π₂ a) = g (π₂ a)) : f = g := by
  ext x
  obtain ⟨a, ha⟩ := trine_double_lifts x
  apply hd
  exact (f.map_add x x).symm.trans ((congrArg f ha).symm.trans
    ((hs a).trans ((congrArg g ha).trans (g.map_add x x))))

end JainFirst
