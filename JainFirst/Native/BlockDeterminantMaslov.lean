module

public import JainFirst.Native.BlockLabelledDeterminant
public import JainFirst.Native.BlockLowerDeterminantMaslov
public import JainFirst.Native.BlockUpperDeterminantMaslov
public import JainFirst.ClosedLabelledMaslovComparison
import all JainFirst.Native.BlockF3Maslov
import all JainFirst.Native.BlockF3AreaRestrictions

/-! The two native Maslov evaluations are the restrictions of the common tangent winding. -/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.Floer JainFirst.TiltedTorus

namespace JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

local notation "M₃" => (Fin 3 → UnitSphere)
local notation "A₃" => TopCat.of M₃
local notation "L[" t "]" => stripLabels (vertexTorus t) trine

/-- Restriction of the geometric winding to classes with zero end chain. -/
def blockClosedDeterminantMaslov (t : ℝ) : F3.ClosedClasses t →+ ℤ :=
  (blockDeterminantMaslov t).comp (F3.ClosedClasses t).subtype.toAddMonoidHom

/-- The native lower Maslov evaluation is the restriction on the tilted torus. -/
theorem blockClosedDeterminantMaslov_lower (t : ℝ) (B : DiscClass (vertexTorus t)) :
    blockClosedDeterminantMaslov t (F3.closedDisc t false B) = Native.BlockG.lowerMaslov t B := by
  change blockDeterminantMaslov t (PolygonClass.disc (X := A₃) L[t] false B) = _
  rw [blockDeterminantMaslov_disc, blockLabelDeterminant_false]
  exact blockLowerDeterminantWinding_eq_lowerMaslov t B

/-- Since both sections use the same ambient line, agreement on the lower relative classes
also fixes the upper evaluation after the integral doubling of trine relative classes. -/
theorem blockClosedDeterminantMaslov_upper (t : ℝ) (B : DiscClass (M := M₃) trine) :
    blockClosedDeterminantMaslov t (F3.closedDisc t true B) = Native.BlockG.upperMaslov B :=
  Native.BlockG.closedMaslov_upper_of_lower t (blockClosedDeterminantMaslov t)
    (fun A => (blockClosedDeterminantMaslov_lower t A).trans (F3.closedMaslov_lower t A).symm) B

/-- The actual upper tangent section has exactly the native trine Maslov evaluation. -/
theorem blockUpperDeterminantWinding_eq_upperMaslov (B : DiscClass (M := M₃) trine) :
    complexLineSectionWinding blockUpperDeterminantPairMap B = Native.BlockG.upperMaslov B := by
  have h := blockDeterminantMaslov_disc 0 true B
  rw [blockLabelDeterminant_true] at h
  exact h.symm.trans (blockClosedDeterminantMaslov_upper 0 B)

/-- The geometric determinant winding agrees with the existing Maslov evaluation on the
entire closed labelled class group. -/
theorem blockClosedDeterminantMaslov_eq_closedMaslov (t : ℝ) :
    blockClosedDeterminantMaslov t = F3.closedMaslov t := by
  let : SimplyConnectedSpace M₃ := F3.simplyConnected_block
  apply StripCompactness.closedLabelledHom_ext_of_disc (X := A₃) L[t] false
    (StripCompactness.exactAt_one_of_simplyConnected (fun _ : Fin 3 => roundSphereNorth))
  intro j B
  cases j
  · exact (blockClosedDeterminantMaslov_lower t B).trans (F3.closedMaslov_lower t B).symm
  · exact (blockClosedDeterminantMaslov_upper t B).trans (F3.closedMaslov_upper t B).symm

variable {A : F3.BlockPairData} {t : ℝ}
  {i o : HamiltonianChord A (vertexTorus t) trine}

/-- For two actual strips with identical ordered ends, the tangent determinant winding
evaluates their difference as the native integer Maslov difference. -/
theorem blockDeterminantMaslov_sub_eq_stripMaslovDifference
    (u v : NativeInterface.Strip i o) :
    blockDeterminantMaslov t u.polygonClass - blockDeterminantMaslov t v.polygonClass =
      F3.stripMaslovDifference u v := by
  rw [← map_sub]
  change blockClosedDeterminantMaslov t (F3.stripClassDifference u v) = _
  rw [blockClosedDeterminantMaslov_eq_closedMaslov]
  rfl

end JainFirst.Native.Slice.Block
