module

public import JainFirst.Native.BlockC2SphereChern
public import JainFirst.NativeInterface.V2.Application
import all JainFirst.Native.BlockC2SphereChern
import all JainFirst.NativeInterface.V2.Application
import all TauCeti.AlgebraicTopology.Singular.Contractible

/-!
# Minimal actual Chern number two in the vertex block

The pairing is precisely V2's sum of the tangent-line Euler pairings. Evenness
comes from the sphere fundamental class computation, and a single factor sphere
attains two. Constant projections vanish in actual degree-two singular homology.
No strip index, compactness, or sphere evaluation regularity is inferred here.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Module TauCeti
open JainFirst.Floer
open scoped BigOperators ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private abbrev liftedH2 :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))

private def sphereProjection (N : ℕ) (i : Fin N) : C(Fin N → UnitSphere, OnePoint ℂ) :=
  ⟨fun x ↦ OnePoint.homeomorphSphere.symm (x i),
    OnePoint.homeomorphSphere.symm.continuous.comp (continuous_apply i)⟩

private theorem productChern_eq_sum (N : ℕ)
    (B : NativeInterface.V2.IntegralChernHomology N) :
    NativeInterface.V2.sphereProductChern N B =
      ∑ i : Fin N, liftedSphereTangentChern
        ((liftedH2.map (TopCat.ofHom (sphereProjection N i))).hom B) := rfl

private def firstFactor : C(OnePoint ℂ, Fin 3 → UnitSphere) :=
  ⟨fun z i ↦ OnePoint.homeomorphSphere (if i = 0 then z else ((0 : ℂ) : OnePoint ℂ)),
    continuous_pi fun i ↦ OnePoint.homeomorphSphere.continuous.comp
      (by split_ifs <;> fun_prop)⟩

private theorem projection_firstFactor (i : Fin 3) :
    (sphereProjection 3 i).comp firstFactor =
      if i = 0 then ContinuousMap.id (OnePoint ℂ)
      else ContinuousMap.const (OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) := by
  ext z
  by_cases hi : i = 0 <;> simp [sphereProjection, firstFactor, hi]

private theorem liftedH2_const (p : OnePoint ℂ) (C : LiftedSphereH2) :
    (liftedH2.map (TopCat.ofHom (ContinuousMap.const (OnePoint ℂ) p))).hom C = 0 := by
  let f := ContinuousMap.const (OnePoint ℂ) (PUnit.unit : PUnit.{1})
  let g := ContinuousMap.const (PUnit.{1}) p
  have he : TopCat.ofHom (ContinuousMap.const (OnePoint ℂ) p) =
      TopCat.ofHom f ≫ TopCat.ofHom g := rfl
  have hs : Subsingleton (liftedH2.obj (TopCat.of PUnit.{1})) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (isZero_singularHomologyFunctor_of_contractibleSpace
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of PUnit.{1}) (by decide))
  rw [he, Functor.map_comp]
  change (liftedH2.map (TopCat.ofHom g)).hom
    ((liftedH2.map (TopCat.ofHom f)).hom C) = 0
  rw [Subsingleton.elim ((liftedH2.map (TopCat.ofHom f)).hom C) 0, map_zero]

private theorem firstFactor_projection_class (i : Fin 3) (C : LiftedSphereH2) :
    (liftedH2.map (TopCat.ofHom (sphereProjection 3 i))).hom
      ((liftedH2.map (TopCat.ofHom firstFactor)).hom C) = if i = 0 then C else 0 := by
  change ((liftedH2.map (TopCat.ofHom firstFactor) ≫
    liftedH2.map (TopCat.ofHom (sphereProjection 3 i))).hom C) = _
  rw [← Functor.map_comp, ← TopCat.ofHom_comp, projection_firstFactor]
  by_cases hi : i = 0
  · simp only [hi, ite_true, TopCat.ofHom_id]
    erw [liftedH2.map_id]
    rfl
  · simp only [hi, ite_false]
    exact liftedH2_const _ C

/-- Every actual product-tangent Chern evaluation in the block is even. -/
theorem block_sphereProductChern_even (B : NativeInterface.V2.IntegralChernHomology 3) :
    Even (NativeInterface.V2.sphereProductChern 3 B) := by
  rw [productChern_eq_sum]
  exact Finset.even_sum _ fun i _ ↦ lifted_tangentChern_even _

/-- An actual single factor sphere realizes Chern number two in V2's convention. -/
theorem block_sphereProductChern_two :
    ∃ B : NativeInterface.V2.IntegralChernHomology 3,
      NativeInterface.V2.sphereProductChern 3 B = 2 := by
  refine ⟨(liftedH2.map (TopCat.ofHom firstFactor)).hom
    (complexFundamentalClass (OnePoint ℂ)), ?_⟩
  rw [productChern_eq_sum]
  simp only [firstFactor_projection_class, Fin.sum_univ_three]
  norm_num [lifted_tangentEuler_fundamental, map_zero]

/-- The actual block satisfies the frozen minimal-Chern-number-two acceptance proposition. -/
theorem block_sphereChernTwo_v2 : NativeInterface.V2.SphereChernTwo 3 :=
  ⟨by norm_num, block_sphereProductChern_even, block_sphereProductChern_two⟩

end JainFirst.Native.Slice.Block
