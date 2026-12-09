module

public import JainFirst.PaperFaithful.Pearl2.RegTrineParamCharts
public import JainFirst.PaperFaithful.Pearl2.RegularityEvaluation
import all JainFirst.PaperFaithful.Pearl2.RegTrineParamCharts
import all JainFirst.PaperFaithful.Pearl2.RegularityRepresentative
import all JainFirst.J0MarkedSourceSlice
import all JainFirst.J0TriangleRotations
import all JainFirst.Floer.Triangle
import all JainFirst.Floer.Disc
import all JainFirst.TrineRotatedDiscs
import all JainFirst.TrineHolomorphicDisc

/-!
# Weak-chart regularity for every actual parametrized Maslov-two trine disc

The actual collision/mark normalization determines the source Blaschke factor.
Normalized quotient uniqueness determines the physical target rotation. Thus
the literal closed-source map of every actual disc has the explicit model
coordinates, retaining its full integral relative class. The already constructed
rational-frame boundary chart applies directly in that actual target chart.
No completed Sobolev source-composition operator is required or assumed.
Native raw-jet identification and source-automorphism slices remain separate.
-/

public noncomputable section

open Complex Function Metric Set TauCeti
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ComplexConjugate ContDiff ENNReal NNReal Manifold

namespace JainFirst.PaperFaithful.Pearl2

namespace Parametric

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000

private def firstMark : discBoundary := ⟨1, by simp⟩

private theorem rotation_riemann (g : TriangleRotationGroup) (p : RiemannTrineProduct) :
    triangleProjectiveRotation g (riemannTrineToRound p) =
      riemannTrineToRound (g.val • p) := by
  apply riemannTrineToRound.symm.injective
  have h := triangleProjectiveRotation_coordinates g (riemannTrineToRound p)
  simpa only [triangleCoordinates_apply, Homeomorph.symm_apply_apply] using h

/-- CE03/AD03, adaptation. Every physically rotated cyclic reference
representative is normalized by collision zero and first mark one. -/
theorem triangleRotatedReference_normalized (i : Fin 3) (g : TriangleRotationGroup) :
    TriangleMarkedNormalized i (triangleRotatedReference i g) := by
  refine ⟨triangleRotatedReference_mark i g, ?_⟩
  obtain ⟨a, _, ha⟩ := triangle_basis_unique_collision
    (triangleRotatedReference i g).map (triangleRotatedReference i g).class_eq
  have h₀ : (0 : ℂ) ∈ (triangleRotatedReference i g).map.val.triangleDiagonalPoints i := by
    refine ⟨by simp [openDisc], ?_⟩
    rw [triangleRotatedReference_apply, rotation_riemann]
    fin_cases i <;>
      simp [rotatedTrineDisc, JainFirst.rotateTriple, Function.iterate_succ_apply',
        trineDisc, riemannTrineToRound, trineDiagonalProjection]
  have h : a = 0 := by simpa only [ha, mem_singleton_iff, eq_comm] using h₀
  simpa only [h] using ha

/-- CE03/AD03, adaptation. Every actual parametrized Maslov-two J0 trine
disc is the literal cyclic model composed with an explicit source Blaschke
parameter and an actual physical target rotation, on the whole closed source.
The exact integral relative class is retained. -/
theorem exists_trineMobiusRepresentation
    (u : HolomorphicDisc triangleModel triangle triangleProductStructure)
    (hμ : trineRelativeMaslov u.val.relClass = 2) :
    ∃ (i : Fin 3) (g : TriangleRotationGroup) (a : Complex.UnitDisc) (c : Circle),
      u.val.relClass = trineDiagonalBasis i ∧
        EqOn u.val (fun z ↦ triangleProjectiveRotation g
          (riemannTrineToRound (rotatedTrineDisc i (sourceParameter a c z)))) closedDisc := by
  obtain ⟨i, hi⟩ := triangle_product_maslovTwo_support u hμ
  let u₁ : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i) :=
    ⟨u, hi, ⟨fun _ ↦ firstMark, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  obtain ⟨az, haz, hcol⟩ := triangle_basis_unique_collision u hi
  let a : Complex.UnitDisc := Complex.UnitDisc.mk az (mem_ball_zero_iff.1 haz)
  obtain ⟨v, hv, huv⟩ := exists_normalized_triangleMarkedDisc i u₁
  obtain ⟨f, hmap, hmark⟩ := huv
  have hf₀ : f.toFun a = 0 := by
    have hc : az ∈ u.val.triangleDiagonalPoints i := hcol.symm ▸ mem_singleton az
    have hvcol : f.toFun az ∈ v.map.val.triangleDiagonalPoints i := by
      refine ⟨f.interior haz, ?_⟩
      have he := hmap (ball_subset_closedBall haz)
      change u.val az = v.map.val (f.toFun az) at he
      rw [← he]
      exact hc.2
    change f.toFun az = 0
    simpa only [hv.2, mem_singleton_iff] using hvcol
  have hf₁ : f.toFun firstMark = 1 := (hmark 0).trans hv.1
  let n := DiscAutomorphism.markedNormalization a firstMark
  have hfn : EqOn f.toFun n.toFun closedDisc :=
    DiscAutomorphism.eqOn_of_same_normalization f n a firstMark hf₀
      (DiscAutomorphism.markedNormalization_center a firstMark) hf₁
      (DiscAutomorphism.markedNormalization_mark a firstMark)
  let t : Circle := ⟨blaschkeFactor (a : ℂ) (1 : ℂ), mem_sphere_zero_iff_norm.2
    (norm_blaschkeFactor_eq_one a.norm_lt_one.le (by simp))⟩
  let c : Circle := t⁻¹
  have hn (z : ℂ) : n.toFun z = sourceParameter a c z := by
    rw [DiscAutomorphism.markedNormalization_apply]
    simp [sourceParameter, c, t, firstMark]
  have huparam (z : ℂ) (hz : z ∈ closedDisc) :
      u.val z = v.map.val (sourceParameter a c z) :=
    (hmap hz).trans (congrArg (fun w : ℂ ↦ v.map.val w) ((hfn hz).trans (hn z)))
  let p₀ := (triangleReferenceMarkedDisc i).map.val.eval ((triangleReferenceMarkedDisc i).mark 0)
  let p := v.map.val.eval (v.mark 0)
  obtain ⟨g, hg⟩ := exists_triangleProjectiveRotationPoint_eq p₀ p
  have heval : v.map.val.eval (v.mark 0) =
      (triangleRotatedReference i g).map.val.eval ((triangleRotatedReference i g).mark 0) := by
    change p = triangleProjectiveRotationPoint g p₀
    exact hg.symm
  have hvref := triangleNormalized_eqOn_of_evaluation_eq i v (triangleRotatedReference i g)
    hv (triangleRotatedReference_normalized i g) heval
  refine ⟨i, g, a, c, hi, fun z hz ↦ ?_⟩
  have hclosed : sourceParameter a c z ∈ closedDisc := by
    rw [← hn z, ← hfn hz]
    exact f.mapsTo_closed hz
  exact (huparam z hz).trans ((hvref hclosed).trans
    (triangleRotatedReference_apply i g (sourceParameter a c z)))

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)

/-- CE01/CE03/AD03, construction-existence and adaptation. Every actual
parametrized Maslov-two J0 trine disc has actual holomorphic product covering
coordinates and one genuine nonlinear weak boundary chart. Its base represents
that very closed-source coordinate map; its actual derivative is regular of
index five and every single boundary evaluation is regular. No source-chart
precomposition, splitting-frame or nonlinear-chart premise remains. -/
theorem exists_trineRegularBoundaryChart_of_maslovTwo
    (u : HolomorphicDisc triangleModel triangle triangleProductStructure)
    (hμ : trineRelativeMaslov u.val.relClass = 2) :
    ∃ (i : Fin 3) (g : TriangleRotationGroup) (a : Complex.UnitDisc) (c : Circle)
        (v : boundaryMapSet hp (triangleChartLagrangian i))
        (e : OpenPartialHomeomorph (boundaryModel hp (trineMobiusTangentPlanes i a c))
          (boundaryMapSet hp (triangleChartLagrangian i))),
      u.val.relClass = trineDiagonalBasis i ∧
        (∀ z ∈ closedDisc,
          riemannTrineToRound.symm ((triangleProjectiveRotation g).symm (u.val z)) ∈
            (triangleProductChart i).source) ∧
        (∀ z : closedBall (0 : ℂ) 1,
          representativeL hp v.val z = triangleProductChart i
            (riemannTrineToRound.symm ((triangleProjectiveRotation g).symm (u.val z)))) ∧
        TrineMobiusRegularBoundaryChart hp i a c v e := by
  obtain ⟨i, g, a, c, hi, hmap⟩ := exists_trineMobiusRepresentation u hμ
  obtain ⟨v, e, hreg⟩ := exists_trineMobiusRegularBoundaryChart hp i a c
  have hcoord (z : ℂ) (hz : z ∈ closedDisc) :
      riemannTrineToRound.symm ((triangleProjectiveRotation g).symm (u.val z)) =
        rotatedTrineDisc i (sourceParameter a c z) := by
    rw [hmap hz, Diffeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  refine ⟨i, g, a, c, v, e, hi, ?_, ?_, hreg⟩
  · intro z hz
    rw [hcoord z hz]
    exact rotatedTrineDisc_mem_triangleProductChart i _
  · intro z
    rw [hcoord z z.property, triangleProductChart_rotatedTrineDisc]
    exact hreg.1 z

end Parametric

end JainFirst.PaperFaithful.Pearl2
