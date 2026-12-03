module

public import JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoBoundaryReadout
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoBoundaryReadout
import all JainFirst.DiscSobolevBoundaryChart
import all JainFirst.DiscLinearizationTrine

/-!
# The literal first-mark readout is a local coordinate on the curved trine

Bundling the defining moment map with the actual boundary readout gives
an invertible derivative at the first mark. Restrict its inverse to the
true zero level, rather than identifying a tangent plane with the whole
curved brane.
-/

public noncomputable section

open Complex Function Metric Set TauCeti Topology
open scoped ContDiff Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 2300000

local notation "V" => TrineComplexCoordinates
local notation "R" => TrineSplitPlane
local notation "P" => (ℂ × ℝ) × TrineSplitPlane

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

/-- The actual smooth axial first boundary point in the rotated chart. -/
def roundTrineAffineFirstMark (i : Fin 3) : triangleChartLagrangian i :=
  ⟨triangleDiscCoordinates i 1, by
    change triangleChartMoment i (triangleDiscCoordinates i 1) = 0
    simpa only [Circle.coe_one] using triangleChartMoment_boundary i (1 : Circle)⟩

/-- Restricting the actual moment/readout coordinate gives a local
homeomorphism of the true curved affine trine to its real mark plane. -/
theorem exists_roundTrineAffineMarkCoordinates (i : Fin 3) :
    ∃ k : OpenPartialHomeomorph (triangleChartLagrangian i) R,
      roundTrineAffineFirstMark i ∈ k.source ∧ k (roundTrineAffineFirstMark i) = 0 ∧
      0 ∈ k.target ∧
      ∀ p ∈ k.source, k p = markedBoundaryReadout i (p.val - triangleDiscCoordinates i 1) := by
  let a := triangleDiscCoordinates i 1
  let T := triangleChartLagrangian i
  let B := markedBoundaryReadout i
  let F : V → P := fun p ↦ (triangleChartMoment i p, B (p - a))
  let D := (fderiv ℝ (triangleChartMoment i) a).prod B
  have hD : Bijective D := markedBoundaryDerivative_bijective i
  let L := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.2 hD.1)
    (LinearMap.range_eq_top.2 hD.2)
  have hc : ContDiff ℝ ∞ F :=
    (contDiff_triangleChartMoment i).prodMk (B.contDiff.comp (contDiff_id.sub contDiff_const))
  have hder : HasFDerivAt F L.toContinuousLinearMap a := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    have hsub : HasFDerivAt (fun p : V ↦ p - a) (ContinuousLinearMap.id ℝ V) a :=
      (hasFDerivAt_id a).sub_const a
    have hr := B.hasFDerivAt.comp a hsub
    rw [ContinuousLinearMap.comp_id] at hr
    exact (((contDiff_triangleChartMoment i).differentiable (by simp) a).hasFDerivAt).prodMk hr
  have hs : HasStrictFDerivAt F L.toContinuousLinearMap a :=
    hc.contDiffAt.hasStrictFDerivAt hder (by simp)
  let e := hs.toOpenPartialHomeomorph F
  have he : (e : V → P) = F := hs.toOpenPartialHomeomorph_coe
  have ha : a ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  let Q : Set P := {p | p.1 = 0}
  have hQ : ∀ p ∈ e.source, p ∈ T ↔ e p ∈ Q := by
    intro p _
    rw [he]
    rfl
  let q₀ : Q := ⟨0, rfl⟩
  let l := DiscSobolev.restrictBoundary e T Q (roundTrineAffineFirstMark i) q₀ hQ
  let H : Q ≃ₜ R :=
    { toFun := fun p ↦ p.val.2
      invFun := fun p ↦ ⟨(0, p), rfl⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext p.property.symm rfl)
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_snd.comp continuous_subtype_val
      continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _ }
  let k := l.trans H.toOpenPartialHomeomorph
  have hk : ∀ p ∈ k.source, k p = B (p.val - a) := by
    intro p hp
    have hl := DiscSobolev.restrictBoundary_apply e T Q (roundTrineAffineFirstMark i) q₀ hQ p hp.1
    rw [he] at hl
    exact congrArg (fun q : P ↦ q.2) hl
  have hks : roundTrineAffineFirstMark i ∈ k.source := ⟨ha, trivial⟩
  have hk₀ := hk _ hks
  change k (roundTrineAffineFirstMark i) = B (a - a) at hk₀
  rw [sub_self, map_zero] at hk₀
  exact ⟨k, hks, hk₀, hk₀ ▸ k.map_source hks, hk⟩

end JainFirst.PaperFaithful.Pearl2
