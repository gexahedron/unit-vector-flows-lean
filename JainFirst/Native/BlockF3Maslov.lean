module

public import JainFirst.Native.BlockF3Data
public import JainFirst.Native.BlockF3AreaRestrictions
public import JainFirst.StripCompactnessMonotonePeriods
import all JainFirst.Native.BlockGDiscCoordinates
import all JainFirst.RelativeEvaluation

/-!
# Integral Maslov differences with the block's actual area normalization

SLC2's labelled area has period `π` times the native Maslov map on each disc
summand. Since the target is simply connected, it determines a unique integral
homomorphism on closed labelled classes. Its value on every disc is the native
Maslov index. Same-endpoint strip differences are closed, even for time-dependent
compatible structures, so their integral difference is additive.

The comparison with the integer Fredholm index of an actual strip derivative
is a further analytic index theorem. It is not replaced here by defining an
operator index to be an area quotient. The energy comparison below explicitly
requires the area normalization for the two time-dependent native strips.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The closed part of the actual integral labelled block class group. -/
@[expose]
def ClosedClasses (t : ℝ) : Submodule ℤ (Native.BlockG.StripRelativeClass t) :=
  (PolygonClass.boundary (X := TopCat.of (Fin 3 → UnitSphere))
    (stripLabels (vertexTorus t) trine)).ker

/-- A closed labelled class has an integral-pi area period, without an index hypothesis. -/
theorem exists_int_area_closed {t : ℝ} (B : ClosedClasses t) :
    ∃ m : ℤ, blockClassArea t B.val = Real.pi * m := by
  let := simplyConnected_block
  let x : Fin 3 → UnitSphere := fun _ ↦ roundSphereNorth
  have hB : PolygonClass.boundary (X := TopCat.of (Fin 3 → UnitSphere))
      (stripLabels (vertexTorus t) trine) B.val =
        PolygonClass.boundary (X := TopCat.of (Fin 3 → UnitSphere))
          (stripLabels (vertexTorus t) trine) 0 := by
    rw [map_zero]
    exact B.property
  obtain ⟨m, hm⟩ := StripCompactness.exists_int_period_of_boundary_eq
    (X := TopCat.of (Fin 3 → UnitSphere)) (stripLabels (vertexTorus t) trine) false
    (StripCompactness.exactAt_one_of_simplyConnected x)
    (blockClassArea t).toAddMonoidHom Real.pi (area_disc_period t)
    (a := B.val) (b := 0) hB
  exact ⟨m, by simpa using hm⟩

private def closedValue {t : ℝ} (B : ClosedClasses t) : ℤ :=
  (exists_int_area_closed B).choose

private theorem closedValue_spec {t : ℝ} (B : ClosedClasses t) :
    blockClassArea t B.val = Real.pi * (closedValue B : ℝ) :=
  (exists_int_area_closed B).choose_spec

private theorem int_eq_of_pi_mul_eq {a b : ℤ}
    (h : Real.pi * (a : ℝ) = Real.pi * (b : ℝ)) : a = b := by
  exact_mod_cast mul_left_cancel₀ Real.pi_ne_zero h

/-- The integral homomorphism on closed labelled classes, characterized by area and
agreeing with the native Maslov indices on all ordinary disc summands. -/
def closedMaslov (t : ℝ) : ClosedClasses t →+ ℤ where
  toFun := closedValue
  map_zero' := int_eq_of_pi_mul_eq (by simpa using (closedValue_spec (0 : ClosedClasses t)).symm)
  map_add' A B := int_eq_of_pi_mul_eq (by
    rw [← closedValue_spec, Int.cast_add, mul_add, ← closedValue_spec, ← closedValue_spec]
    exact map_add (blockClassArea t) A.val B.val)

/-- The exact monotonicity normalization is `π`, on the actual integral class group. -/
theorem area_eq_pi_closedMaslov {t : ℝ} (B : ClosedClasses t) :
    blockClassArea t B.val = Real.pi * (closedMaslov t B : ℝ) := closedValue_spec B

/-- A relative disc inclusion lies in the actual closed labelled class group. -/
def closedDisc (t : ℝ) (j : Bool)
    (B : ↥((TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere))
      (stripLabels (vertexTorus t) trine j)).singularHomology Zₘ 2)) : ClosedClasses t := by
  let X := TopCat.of (Fin 3 → UnitSphere)
  let L : Bool → Set X := stripLabels (vertexTorus t) trine
  refine ⟨PolygonClass.disc (X := X) L j B, ?_⟩
  change PolygonClass.boundary (X := X) L (PolygonClass.disc (X := X) L j B) = 0
  exact PolygonClass.boundary_disc (X := X) L j B

/-- The closed-class homomorphism restricts to the literal lower Maslov index. -/
theorem closedMaslov_lower (t : ℝ) (B : DiscClass (vertexTorus t)) :
    closedMaslov t (closedDisc t false B) =
      Native.BlockG.lowerMaslov t B :=
  int_eq_of_pi_mul_eq ((area_eq_pi_closedMaslov _).symm.trans
    (area_disc_lower t B))

/-- The closed-class homomorphism restricts to the literal upper Maslov index. -/
theorem closedMaslov_upper (t : ℝ) (B : DiscClass (M := Fin 3 → UnitSphere) trine) :
    closedMaslov t (closedDisc t true B) =
      Native.BlockG.upperMaslov B :=
  int_eq_of_pi_mul_eq ((area_eq_pi_closedMaslov _).symm.trans
    (area_disc_upper t B))

variable {A : BlockPairData} {t : ℝ}
  {input output : HamiltonianChord A (vertexTorus t) trine}

/-- Same-endpoint native strips give a closed labelled difference for every smooth path. -/
def stripClassDifference (u v : NativeInterface.Strip input output) : ClosedClasses t :=
  ⟨u.polygonClass - v.polygonClass, by
    change PolygonClass.boundary _ (u.polygonClass - v.polygonClass) = 0
    rw [map_sub, u.boundary_polygonClass_eq v, sub_self]⟩

/-- The actual integral Maslov difference for two native strips with the same ends. -/
def stripMaslovDifference (u v : NativeInterface.Strip input output) : ℤ :=
  closedMaslov t (stripClassDifference u v)

/-- Integral strip differences add before any Fredholm-index comparison. -/
theorem stripMaslovDifference_add (u v w : NativeInterface.Strip input output) :
    stripMaslovDifference u w = stripMaslovDifference u v + stripMaslovDifference v w := by
  have heq : stripClassDifference u w = stripClassDifference u v + stripClassDifference v w := by
    apply Subtype.ext
    change u.polygonClass - w.polygonClass =
      (u.polygonClass - v.polygonClass) + (v.polygonClass - w.polygonClass)
    abel
  exact (congrArg (closedMaslov t) heq).trans (map_add _ _ _)

/-- The same strip has zero integral difference. -/
@[simp] theorem stripMaslovDifference_self (u : NativeInterface.Strip input output) :
    stripMaslovDifference u u = 0 := by
  have heq : stripClassDifference u u = 0 := Subtype.ext (sub_self _)
  change closedMaslov t (stripClassDifference u u) = 0
  rw [heq, map_zero]

/-- SLC2's area normalization, once extended to the actual time-dependent strips,
gives the exact affine energy-Maslov difference with coefficient `π`. -/
theorem energy_difference_eq_pi_maslovDifference (u v : NativeInterface.Strip input output)
    (hu : u.energy = blockClassArea t u.polygonClass)
    (hv : v.energy = blockClassArea t v.polygonClass) :
    u.energy - v.energy = Real.pi * stripMaslovDifference u v := by
  rw [hu, hv, ← map_sub]
  exact area_eq_pi_closedMaslov (stripClassDifference u v)

end JainFirst.Native.Slice.Block.F3
