module

public import JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoWeakChart
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoWeakChart
import all JainFirst.TriangleDiscRegularity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The tangential trace in the weak implicit chart locally pins the
literal first boundary evaluation on the nonlinear trine level. -/

public noncomputable section

open Filter Function Metric Set TauCeti
open JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local notation "V" => TrineComplexCoordinates

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

private def markedBoundaryShear (i : Fin 3) : V ≃L[ℝ] (Fin 3 → ℂ) :=
  let P : V ≃L[ℂ] (Fin 3 → ℂ) := (triangleFactorRotation i).symm.trans (triangleShearEquiv 1)
  ContinuousLinearEquiv.equivOfInverse (P.toContinuousLinearMap.restrictScalars ℝ)
    (P.symm.toContinuousLinearMap.restrictScalars ℝ) P.symm_apply_apply P.apply_symm_apply

private theorem markedBoundaryShear_apply (i : Fin 3) (v : V) :
    markedBoundaryShear i v = triangleShear 1 ((triangleFactorRotation i).symm v) := by
  change triangleShearEquiv 1 ((triangleFactorRotation i).symm v) = _
  rw [triangleShearEquiv_apply]

/-- The three boundary tangent coordinates at the normalized first mark. -/
def markedBoundaryReadout (i : Fin 3) : V →L[ℝ] TrineSplitPlane :=
  splitPlaneProjection.comp (markedBoundaryShear i).toContinuousLinearMap

private theorem markedBoundaryShear_mem (i : Fin 3) (v : V) :
    v ∈ (fderiv ℝ (triangleChartMoment i) (triangleDiscCoordinates i 1)).ker ↔
      markedBoundaryShear i v ∈ TrineSplitPlane := by
  rw [← Circle.coe_one, triangleChartTangent_boundary, mem_triangleTangentPlanesOf_iff,
    shearOf_apply, markedBoundaryShear_apply, Circle.coe_one]
  rfl

private theorem markedBoundaryDerivative_bijective (i : Fin 3) :
    Bijective ((fderiv ℝ (triangleChartMoment i) (triangleDiscCoordinates i 1)).prod
      (markedBoundaryReadout i)) := by
  let D := fderiv ℝ (triangleChartMoment i) (triangleDiscCoordinates i 1)
  let R := markedBoundaryReadout i
  let E := markedBoundaryShear i
  constructor
  · intro x y h
    change (D x, R x) = (D y, R y) at h
    have hd : D x = D y := congrArg Prod.fst h
    have hr : R x = R y := congrArg Prod.snd h
    have hD : D (x - y) = 0 := by rw [map_sub, hd, sub_self]
    have hR : R (x - y) = 0 := by rw [map_sub, hr, sub_self]
    have hE : E (x - y) ∈ TrineSplitPlane := (markedBoundaryShear_mem i _).1 hD
    have hval : (⟨E (x - y), hE⟩ : TrineSplitPlane) = 0 :=
      (splitPlaneProjection_subtype ⟨E (x - y), hE⟩).symm.trans hR
    exact sub_eq_zero.1 (E.injective ((congrArg Subtype.val hval).trans (map_zero E).symm))
  · rintro ⟨a, b⟩
    have hD : Surjective D := by
      simpa only [Circle.coe_one] using surjective_fderiv_triangleChartMoment_boundary i (1 : Circle)
    obtain ⟨v, hv⟩ := hD a
    let c := b - R v
    let w := E.symm c.val
    have hw : E w = c.val := E.apply_symm_apply _
    have hW : D w = 0 := (markedBoundaryShear_mem i w).2 (hw.symm ▸ c.property)
    have hR : R w = c := by
      change splitPlaneProjection (E w) = c
      rw [hw, splitPlaneProjection_subtype]
    refine ⟨v + w, Prod.ext ?_ ?_⟩
    · change D (v + w) = a
      rw [map_add, hv, hW, add_zero]
    · change R (v + w) = b
      rw [map_add, hR]
      exact add_sub_cancel _ _

/-- On a single neighbourhood of the physical first marked point, two
true Lagrangian boundary values with equal trace coordinates coincide. -/
theorem exists_markedBoundaryReadout_neighbourhood (i : Fin 3) :
    ∃ U : Set V, IsOpen U ∧ triangleDiscCoordinates i 1 ∈ U ∧
      ∀ x ∈ U, ∀ y ∈ U, triangleChartMoment i x = 0 → triangleChartMoment i y = 0 →
        markedBoundaryReadout i (x - triangleDiscCoordinates i 1) =
          markedBoundaryReadout i (y - triangleDiscCoordinates i 1) → x = y := by
  let a := triangleDiscCoordinates i 1
  let R := markedBoundaryReadout i
  let F : V → (ℂ × ℝ) × TrineSplitPlane := fun x ↦ (triangleChartMoment i x, R (x - a))
  let D := (fderiv ℝ (triangleChartMoment i) a).prod R
  have hbij : Bijective D := markedBoundaryDerivative_bijective i
  let L := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.2 hbij.1)
    (LinearMap.range_eq_top.2 hbij.2)
  have hM : ContDiff ℝ ∞ (triangleChartMoment i) := contDiff_triangleChartMoment i
  have hR : ContDiff ℝ ∞ (fun x ↦ R (x - a)) := R.contDiff.comp (contDiff_id.sub contDiff_const)
  have hC : ContDiffAt ℝ ∞ F a := (hM.prodMk hR).contDiffAt
  have hD : HasFDerivAt F L.toContinuousLinearMap a := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    have hs : HasFDerivAt (fun x : V ↦ x - a) (ContinuousLinearMap.id ℝ V) a :=
      (hasFDerivAt_id a).sub_const a
    have hR' : HasFDerivAt (fun x : V ↦ R (x - a)) R a := by
      have h := R.hasFDerivAt.comp a hs
      rw [ContinuousLinearMap.comp_id] at h
      exact h
    exact ((hM.differentiable (by simp) a).hasFDerivAt).prodMk hR'
  let e := hC.toOpenPartialHomeomorph F hD (by simp)
  refine ⟨e.source, e.open_source, hC.mem_toOpenPartialHomeomorph_source hD (by simp), ?_⟩
  intro x hx y hy hmx hmy hry
  exact e.injOn hx hy (Prod.ext (hmx.trans hmy.symm) hry)

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

/-- The first coordinate of the normalized weak equation is read from
the actual continuous trace at 1 in the affine target coordinates. -/
theorem normalizedTrineWeakEquation_first_readout (i : Fin 3)
    (e : OpenPartialHomeomorph (TrineWeakDomain hq i) (boundaryMapSet hq (triangleChartLagrangian i)))
    (he : e 0 = triangleBoundaryDisc hq i) (A : TrineWeakCorrection T) (hA : Continuous A)
    (u : T × TrineWeakDomain hq i) :
    (normalizedTrineWeakEquation hq i e A hA u).2.1 = markedBoundaryReadout i
      (representativeL hq (e u.2).val (circleInclusion 1) - triangleDiscCoordinates i 1) := by
  have hRead (w : DiscW1p V q) : (rawTrineReadout hq (triangleFactorRotation i) w).1 =
      markedBoundaryReadout i (representativeL hq w (circleInclusion 1)) := by
    change splitPlaneProjection (triangleShear (circleInclusion 1 : ℂ)
      ((triangleFactorRotation i).symm (representativeL hq w (circleInclusion 1)))) =
      splitPlaneProjection (markedBoundaryShear i (representativeL hq w (circleInclusion 1)))
    rw [markedBoundaryShear_apply]
    rfl
  change (rawTrineReadout hq (triangleFactorRotation i) ((e u.2).val - (e 0).val)).1 = _
  rw [hRead, he, map_sub]
  change markedBoundaryReadout i (representativeL hq (e u.2).val (circleInclusion 1) -
    representativeL hq (triangleDiscSobolev i) (circleInclusion 1)) = _
  rw [representativeL_triangleDiscSobolev]
  rfl

/-- The complementary-factor normal coordinate at the source centre. -/
def markedCentreContact (i : Fin 3) (v : V) : ℂ :=
  triangleShear 0 ((triangleFactorRotation i).symm v) 2

/-- The weak contact condition uses the literal centre evaluation. -/
theorem markedCentreContact_eq_zero_of_normalizedTrineWeakEquation (i : Fin 3)
    (e : OpenPartialHomeomorph (TrineWeakDomain hq i) (boundaryMapSet hq (triangleChartLagrangian i)))
    (he : e 0 = triangleBoundaryDisc hq i) (A : TrineWeakCorrection T) (hA : Continuous A)
    (u : T × TrineWeakDomain hq i)
    (h : (normalizedTrineWeakEquation hq i e A hA u).2.2 = 0) :
    markedCentreContact i (representativeL hq (e u.2).val ⟨0, by simp⟩) = 0 := by
  let z : closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
  let d := markedCentreContact i (representativeL hq ((e u.2).val - (e 0).val) z)
  change (-d.im, d.re) = 0 at h
  have hd : d = 0 := Complex.ext (congrArg Prod.snd h) (neg_eq_zero.1 (congrArg Prod.fst h))
  have hD : triangleDiscCoordinates i 0 = 0 := by simp [triangleDiscCoordinates]
  simpa only [d, he, map_sub, ContinuousMap.sub_apply, triangleBoundaryDisc,
    representativeL_triangleDiscSobolev, z, hD, sub_zero] using hd

end JainFirst.PaperFaithful.Pearl2
