module

public import JainFirst.Native.SliceStationaryStrips
public import JainFirst.Native.SliceTriangleCounts
public import JainFirst.Native.SliceTorusWeights

/-!
# The disc fibres attached to the four native corners

At each actual corner there are six torus-side and three triangle-side marked
disc classes. The constant main strip is already native and unique among
stationary strips. The torus coefficient is the Laurent potential, and the
triangle coefficient is zero for compatible weights.

The disjoint union below records the two actual disc evaluation fibres. It is
not asserted to be the boundary of a compactified strip moduli space. Such an
identification, its gluing collars, and the rigid strip counts remain unproved.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti JainFirst.Floer JainFirst.Floer.V4
open scoped BigOperators

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false

/-- The actual corner, read in the established nested triangle coordinates. -/
def cornerTriangle {t : ℝ} (p : Corner t) : triangle := by
  refine ⟨(p.val 0, p.val 1, p.val 2), ?_⟩
  apply (trineMomentCoordinates_eq_zero_iff_mem_trine _).2
  convert p.property.2 using 1
  funext i
  fin_cases i <;> rfl

/-- The inverse-rotated corner lies on the original Clifford three-torus. -/
def cornerTorusBasePoint {t : ℝ} (p : Corner t) : cliffordTorus (Fin 3) :=
  ⟨(TiltedTorus.productRotation (Torus.vertexRotations t)).symm p.val,
    TiltedTorus.mapsTo_inverseRotation (Torus.vertexRotations t) (cliffordTorus (Fin 3))
      (by rw [Torus.movedSupport_vertexRotations]; exact p.property.1)⟩

/-- The tilted torus evaluation point is precisely the original corner. -/
theorem moved_cornerTorusBasePoint {t : ℝ} (p : Corner t) :
    (Torus.movedPoint (Torus.vertexRotations t) (cornerTorusBasePoint p)).val = p.val := by
  change TiltedTorus.productRotation (Torus.vertexRotations t)
    ((TiltedTorus.productRotation (Torus.vertexRotations t)).symm p.val) = p.val
  exact (TiltedTorus.productRotation (Torus.vertexRotations t)).apply_symm_apply p.val

/-- The actual torus-side one-marked disc evaluation fibre at a corner. -/
abbrev LowerCornerFiber {t : ℝ} (p : Corner t) :=
  MaslovTwoEvaluationFiber (potentialProductStructure (Fin 3))
    (TiltedTorus.rotatedMaslov (Torus.vertexRotations t) (cliffordTorus (Fin 3)) Torus.maslov)
    (Torus.movedPoint (Torus.vertexRotations t) (cornerTorusBasePoint p))

/-- The actual triangle-side one-marked disc evaluation fibre at a corner. -/
abbrev UpperCornerFiber {t : ℝ} (p : Corner t) :=
  MaslovTwoEvaluationFiber (L := triangle) triangleProductStructure
    (fun B ↦ trineRelativeMaslov B) (cornerTriangle p)

/-- The two labelled disc evaluation fibres attached to the constant corner strip. -/
abbrev CornerBubbleFiber {t : ℝ} (p : Corner t) := LowerCornerFiber p ⊕ UpperCornerFiber p

/-- The lower fibre has six elements, the upper fibre three, and their labelled union nine. -/
theorem card_cornerBubbleFibers {t : ℝ} (p : Corner t) :
    Nat.card (LowerCornerFiber p) = 6 ∧ Nat.card (UpperCornerFiber p) = 3 ∧
      Nat.card (CornerBubbleFiber p) = 9 := by
  have hl := Torus.card_rotatedEvaluationFiber (Torus.vertexRotations t)
    (cornerTorusBasePoint p)
  have hu := card_triangleMaslovTwoFiber (cornerTriangle p)
  refine ⟨hl, hu, ?_⟩
  rw [Nat.card_sum, hl, hu]

/-- The universal torus bubble sum at the actual corner is the vertex Laurent potential. -/
theorem lowerCornerCoefficient_eq_potential {k : Type} [Field k]
    {t : ℝ} (q : Fin 3 → kˣ) (p : Corner t) :
    Torus.rotatedUniversalBubbleCount (Torus.vertexRotations t) q (cornerTorusBasePoint p) =
      EquatorJacobian.laurentPotential (fun i ↦ (q i : k)) :=
  Torus.rotatedUniversalBubbleCount_eq_laurentPotential _ _ _

/-- The actual triangle bubble coefficient at every corner vanishes for compatible weights. -/
theorem upperCornerCoefficient_eq_zero {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {t : ℝ} (p : Corner t) {w : Fin 3 → kˣ}
    (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive kˣ)) (trineSphereBackground w))
    (hw : ∑ i, ((w i : k)⁻¹) = 0) :
    discPotential (L := triangle) triangleProductStructure β
      (fun B ↦ trineRelativeMaslov B) (cornerTriangle p) = 0 :=
  j0R5_triangle_discPotential_product_eq_zero (cornerTriangle p) β hw

end JainFirst.Native.Slice.Block
