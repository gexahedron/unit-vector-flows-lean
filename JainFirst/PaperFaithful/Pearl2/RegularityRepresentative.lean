module

public import JainFirst.PaperFaithful.Pearl2.RegularityEvaluation
public import JainFirst.J0TriangleRotations
public import JainFirst.DiscLinearizationTrine
import all JainFirst.Native.SliceTriangleCounts
import all JainFirst.TriangleFactorSymmetryNaturality
import all JainFirst.TrineRotatedDiscs
import all JainFirst.Floer.Disc
import all JainFirst.Floer.Triangle

/-!
# Explicit homogeneous representatives of every actual minimal triangle orbit

Each actual one-marked Maslov-two class fibre has a representative obtained by
physical rotation of the corresponding explicit cyclic model. The source mark
is exactly one. Thus native chart transport to all such orbits only needs the
holomorphic target rotation, with no unknown source-normalization map left over.
No Sobolev or native raw-jet transport is inferred by the coverage statement.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private def referenceZero :
    MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis 0) where
  map := ⟨Native.Slice.Block.explicitDisc, Native.Slice.Block.explicitDisc_holomorphic⟩
  class_eq := Native.Slice.Block.explicitDisc_class
  mark := ⟨fun _ ↦ ⟨1, by simp [discBoundary]⟩,
    fun _ _ _ ↦ Subsingleton.elim _ _⟩

private def rotateReference {i : Fin 3}
    (u : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i)) :
    MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis (i + 1)) :=
  MarkedDisc.mapDiffeo triangleRotate mapsTo_triangleRotate
    pullback_triangleRotate_triangleProductStructure.symm
    (diffeoClassMap_triangleRotate_diagonalBasis i) u

/-- CE03/AD03, adaptation. The three explicit cyclic minimal triangle discs with
one actual boundary mark, retaining their exact integral relative classes. -/
def triangleReferenceMarkedDisc (i : Fin 3) :
    MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i) := by
  let u₁ := rotateReference referenceZero
  let u₂ := rotateReference u₁
  exact Fin.cases referenceZero (Fin.cases u₁ (Fin.cases u₂ (fun j ↦ Fin.elim0 j))) i

/-- CE03/AD03, adaptation. Each actual reference representative is marked at one. -/
theorem triangleReferenceMarkedDisc_mark (i : Fin 3) :
    ((triangleReferenceMarkedDisc i).mark 0 : ℂ) = 1 := by
  fin_cases i <;> rfl

/-- CE03/AD03, adaptation. The reference representative is literally the explicit
cyclic disc in round coordinates on the entire source, with no orbit choice. -/
theorem triangleReferenceMarkedDisc_apply (i : Fin 3) (z : ℂ) :
    (triangleReferenceMarkedDisc i).map.val z =
      riemannTrineToRound (rotatedTrineDisc i z) := by
  fin_cases i <;> rfl

/-- CE03/AD03, adaptation. A physical target rotation of an actual reference disc
remains an actual J0 representative in the same integral relative class. -/
def triangleRotatedReference (i : Fin 3) (g : TriangleRotationGroup) :
    MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i) :=
  MarkedDisc.mapDiffeo (triangleProjectiveRotation g) (mapsTo_triangleProjectiveRotation g)
    (pullback_triangleProjectiveRotation_triangleProductStructure g).symm
    (diffeoClassMap_triangleProjectiveRotation g (trineDiagonalBasis i))
    (triangleReferenceMarkedDisc i)

/-- CE03/AD03, adaptation. The homogeneous reference transport does not change
the actual source mark. -/
theorem triangleRotatedReference_mark (i : Fin 3) (g : TriangleRotationGroup) :
    ((triangleRotatedReference i g).mark 0 : ℂ) = 1 :=
  triangleReferenceMarkedDisc_mark i

/-- CE03/AD03, adaptation. The transported actual source map is the literal physical
rotation of the corresponding explicit cyclic model disc. -/
theorem triangleRotatedReference_apply (i : Fin 3) (g : TriangleRotationGroup) (z : ℂ) :
    (triangleRotatedReference i g).map.val z =
      triangleProjectiveRotation g (riemannTrineToRound (rotatedTrineDisc i z)) := by
  exact congrArg (triangleProjectiveRotation g) (triangleReferenceMarkedDisc_apply i z)

/-- CE03/AD03, adaptation. The actual rotated representative lies in the transported
holomorphic product target chart on the entire source. -/
theorem triangleRotatedReference_mem_productChart
    (i : Fin 3) (g : TriangleRotationGroup) (z : ℂ) :
    riemannTrineToRound.symm ((triangleProjectiveRotation g).symm
      ((triangleRotatedReference i g).map.val z)) ∈ (triangleProductChart i).source := by
  rw [triangleRotatedReference_apply, Diffeomorph.symm_apply_apply,
    Homeomorph.symm_apply_apply]
  exact rotatedTrineDisc_mem_triangleProductChart i z

/-- CE03/AD03, adaptation. In the transported actual target chart, the representative
has exactly the model disc coordinates used by the constructed regular Sobolev chart. -/
theorem triangleRotatedReference_chartCoordinates
    (i : Fin 3) (g : TriangleRotationGroup) (z : ℂ) :
    triangleProductChart i (riemannTrineToRound.symm
      ((triangleProjectiveRotation g).symm ((triangleRotatedReference i g).map.val z))) =
        triangleDiscCoordinates i z := by
  rw [triangleRotatedReference_apply, Diffeomorph.symm_apply_apply,
    Homeomorph.symm_apply_apply, triangleProductChart_rotatedTrineDisc]

/-- CE03/AD03, adaptation. The actual trine in the transported target chart has
the identical nonlinear boundary equation used by the regular model-map chart. -/
theorem triangleChartLagrangian_physicalRotation (i : Fin 3) (g : TriangleRotationGroup)
    (v : TrineComplexCoordinates) :
    v ∈ triangleChartLagrangian i ↔
      triangleProjectiveRotation g
        (riemannTrineToRound ((triangleProductChart i).symm v)) ∈ triangle := by
  constructor
  · intro hv
    exact mapsTo_triangleProjectiveRotation g ((mem_triangleChartLagrangian i v).1 hv)
  · intro hv
    have h := mapsTo_triangleProjectiveRotation_symm g hv
    rw [Diffeomorph.symm_apply_apply] at h
    exact (mem_triangleChartLagrangian i v).2 h

/-- CE03/AD03, adaptation. Every actual diagonal-class J0 evaluation orbit admits
a representative that is a physical rotation of the corresponding explicit cyclic
model, with mark exactly one. No source reparametrization or chart premise remains. -/
theorem exists_triangleRotatedReference (i : Fin 3) (p : triangle)
    (q : DiscEvaluationFiber (L := triangle) triangleProductStructure (trineDiagonalBasis i) p) :
    ∃ g : TriangleRotationGroup,
      (Quotient.mk _ (triangleRotatedReference i g) :
        DiscModuli (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i)) =
        q.val ∧ ((triangleRotatedReference i g).mark 0 : ℂ) = 1 := by
  let p₀ := (triangleReferenceMarkedDisc i).map.val.eval
    ((triangleReferenceMarkedDisc i).mark 0)
  obtain ⟨g, hg⟩ := exists_triangleProjectiveRotationPoint_eq p₀ p
  refine ⟨g, ?_, triangleRotatedReference_mark i g⟩
  apply (triangleClassEvaluation_bijective i).1
  exact hg.trans q.property.symm

end JainFirst.PaperFaithful.Pearl2
