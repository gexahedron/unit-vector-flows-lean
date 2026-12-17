module

public import JainFirst.NativeInterface.V2.DiscEndpoints
public import JainFirst.PaperFaithful.Pearl2.RegularityRepresentative
import all JainFirst.NativeInterface.V2.DiscEndpoints
import all JainFirst.PaperFaithful.Pearl2.RegularityRepresentative
import all JainFirst.PaperFaithful.Pearl2.RegularityEvaluation
import all JainFirst.J0TriangleRotations
import all JainFirst.TriangleFactorSymmetryNaturality
import all JainFirst.Floer.Disc

/-!
# Evaluation topology of the actual one-marked trine disc quotient

For each exact diagonal class, evaluation identifies the actual round
one-marked disc quotient with the trine. The topology is the quotient of
the existing compact-open map-and-mark topology. A continuously chosen
physical rotation of the reference disc gives the inverse.

This construction does not use a Sobolev source-composition operator or a
continuous choice of collision normalization. Nonlinear native tubular
charts and their derivative identification remain separate constructions.
-/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section Evaluation

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Set M} (J : SmoothAlmostComplexStructure I M)
  {k : ℕ} (B : DiscClass L) (j : Fin k)

/-- Evaluation at a moving boundary mark is continuous in the actual native
map-and-mark topology. -/
theorem continuous_markedDisc_eval :
    Continuous (fun u : MarkedDisc (L := L) J k B ↦ u.map.val.eval (u.mark j)) := by
  have hmap : Continuous (fun u : MarkedDisc (L := L) J k B ↦
      (u.map.val.closedMap, u.mark.toFun)) := continuous_induced_dom
  let markInDisc : discBoundary → closedDisc :=
    fun w ↦ ⟨w, sphere_subset_closedBall w.property⟩
  have hm : Continuous markInDisc := continuous_subtype_val.subtype_mk _
  have he : Continuous (fun u : MarkedDisc (L := L) J k B ↦ u.map.val (u.mark j)) :=
    continuous_eval.comp (hmap.fst.prodMk (hm.comp ((continuous_apply j).comp hmap.snd)))
  exact he.subtype_mk (fun u ↦ u.map.val.boundary (u.mark j).property)

/-- The literal native marked-quotient evaluation is continuous for the
quotient topology used by disc endpoint acceptance. -/
theorem continuous_discModuli_eval :
    Continuous (DiscModuli.eval (L := L) (J := J) (B := B) j) := by
  exact (continuous_markedDisc_eval J B j).quotient_lift _

end Evaluation

private def trineReferencePoint (i : Fin 3) : triangle :=
  (triangleReferenceMarkedDisc i).map.val.eval ((triangleReferenceMarkedDisc i).mark 0)

/-- The unique physical rotation carrying the reference marked value to the
prescribed trine point, chosen by the existing `SO(3)` coordinates. -/
private def trineEvaluationRotation (i : Fin 3) (p : triangle) : TriangleRotationGroup :=
  SU2.psuEquivSO3.symm
    (trineHomeomorphSO3 p * (trineHomeomorphSO3 (trineReferencePoint i))⁻¹)

private theorem continuous_trineEvaluationRotation (i : Fin 3) :
    Continuous (trineEvaluationRotation i) :=
  SU2.psuEquivSO3.symm.continuous.comp
    (trineHomeomorphSO3.continuous.mul continuous_const)

private theorem trineEvaluationRotation_point (i : Fin 3) (p : triangle) :
    triangleProjectiveRotationPoint (trineEvaluationRotation i p) (trineReferencePoint i) = p := by
  apply trineHomeomorphSO3.injective
  rw [trineHomeomorphSO3_triangleProjectiveRotationPoint]
  change SU2.psuEquivSO3 (SU2.psuEquivSO3.symm
    (trineHomeomorphSO3 p * (trineHomeomorphSO3 (trineReferencePoint i))⁻¹)) *
      trineHomeomorphSO3 (trineReferencePoint i) = trineHomeomorphSO3 p
  rw [ContinuousMulEquiv.apply_symm_apply]
  simp [mul_assoc]

private theorem continuous_triangleRotatedReference (i : Fin 3) :
    Continuous (triangleRotatedReference i) := by
  apply (continuous_induced_rng (f := fun u : MarkedDisc (L := triangle)
    triangleProductStructure 1 (trineDiagonalBasis i) ↦
      (u.map.val.closedMap, u.mark.toFun))).2
  dsimp only [Function.comp_def, triangleRotatedReference, MarkedDisc.mapDiffeo]
  apply Continuous.prodMk _ continuous_const
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h : Continuous (fun x : TriangleRotationGroup × closedDisc ↦
      triangleProjectiveRotation x.1 ((triangleReferenceMarkedDisc i).map.val.closedMap x.2)) := by
    exact continuous_triangleProjectiveRotation.comp
      (f := fun x : TriangleRotationGroup × closedDisc ↦
        (x.1, (triangleReferenceMarkedDisc i).map.val.closedMap x.2))
      (continuous_fst.prodMk ((triangleReferenceMarkedDisc i).map.val.closedMap.continuous.comp
        continuous_snd))
  simpa only [Disc.closedMap, Disc.mapDiffeo, Function.comp_def, Function.uncurry_def,
    ContinuousMap.coe_mk] using h

/-- A continuous representative of each actual classwise evaluation fibre,
with boundary mark exactly one and with its full integral class retained. -/
def triangleClassMarkedSection (i : Fin 3) (p : triangle) :
    MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i) :=
  triangleRotatedReference i (trineEvaluationRotation i p)

theorem continuous_triangleClassMarkedSection (i : Fin 3) :
    Continuous (triangleClassMarkedSection i) :=
  (continuous_triangleRotatedReference i).comp (continuous_trineEvaluationRotation i)

@[simp] theorem triangleClassMarkedSection_mark (i : Fin 3) (p : triangle) :
    ((triangleClassMarkedSection i p).mark 0 : ℂ) = 1 :=
  triangleRotatedReference_mark i _

@[simp] theorem triangleClassMarkedSection_eval (i : Fin 3) (p : triangle) :
    (triangleClassMarkedSection i p).map.val.eval ((triangleClassMarkedSection i p).mark 0) = p := by
  exact trineEvaluationRotation_point i p

/-- The actual one-marked round trine-disc quotient in each exact diagonal
class is homeomorphic to the trine by its literal boundary evaluation. -/
def triangleClassEvaluationHomeomorph (i : Fin 3) :
    DiscModuli (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i) ≃ₜ triangle where
  toFun := DiscModuli.eval 0
  invFun p := Quotient.mk _ (triangleClassMarkedSection i p)
  left_inv u := (triangleClassEvaluation_bijective i).1
    (triangleClassMarkedSection_eval i (DiscModuli.eval 0 u))
  right_inv p := triangleClassMarkedSection_eval i p
  continuous_toFun := continuous_discModuli_eval triangleProductStructure (trineDiagonalBasis i) 0
  continuous_invFun := (continuous_quotient_mk'
    (s := MarkedDisc.reparametrization (L := triangle) triangleProductStructure 1
      (trineDiagonalBasis i))).comp (continuous_triangleClassMarkedSection i)

@[simp] theorem triangleClassEvaluationHomeomorph_apply (i : Fin 3)
    (u : DiscModuli (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i)) :
    triangleClassEvaluationHomeomorph i u = DiscModuli.eval 0 u := by
  simp only [triangleClassEvaluationHomeomorph, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]

@[simp] theorem triangleClassEvaluationHomeomorph_symm_apply (i : Fin 3) (p : triangle) :
    (triangleClassEvaluationHomeomorph i).symm p =
      Quotient.mk _ (triangleClassMarkedSection i p) := by
  simp only [triangleClassEvaluationHomeomorph, Homeomorph.homeomorph_mk_coe_symm,
    Equiv.symm_mk, Equiv.coe_fn_mk]

end JainFirst.NativeInterface.V2
