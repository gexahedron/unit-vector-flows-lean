module

public import JainFirst.Pairwise.TrineAmbientDescent
import Mathlib.Topology.Separation.Regular
public import JainFirst.Pairwise.TrineAmbientOtherCircle
import all JainFirst.Pairwise.TrineAmbientChart

/-! The actual compact sphere-valued clean circle, identified with the axis
of the explicit angular map. No local compact-set certificate is assumed. -/

@[expose] public noncomputable section

open Set TopologicalSpace TauCeti Filter Topology
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

set_option backward.isDefEq.respectTransparency false

local notation "IS" => 𝓘(ℝ, Space)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The actual ordered equatorial trine, with its circle-valued parameter. -/
def cleanCircleMap (u : Circle) : TrineProduct :=
  let h : SphereCylinder.Height := ⟨0,by norm_num⟩
  (SphereCylinder.point h u,
    (SphereCylinder.point h (u*Circle.exp (2*Real.pi/3)),
      SphereCylinder.point h (u*Circle.exp (-(2*Real.pi/3)))))

theorem continuous_cleanCircleMap : Continuous cleanCircleMap := by
  have hp : Continuous (fun z : SphereCylinder.Height × Circle ↦
      SphereCylinder.point z.1 z.2) :=
    continuous_subtype_val.comp SphereCylinder.continuous_pointNonpolar
  exact (hp.comp (continuous_const.prodMk continuous_id)).prodMk
    ((hp.comp (continuous_const.prodMk (continuous_id.mul continuous_const))).prodMk
      (hp.comp (continuous_const.prodMk (continuous_id.mul continuous_const))))

theorem cleanCircleMap_exp (q : ℝ) :
    cleanCircleMap (Circle.exp q)=ambientMap (axisPoint q) := by
  symm
  simp only [ambientMap,anglePoint_eq_point,firstAngle,secondAngle,thirdAngle,
    coordinates_axisPoint,cleanCircleMap,Circle.exp_add,sub_eq_add_neg]

/-- The native compact first clean circle. -/
def cleanCircle : Set TrineProduct := Set.range cleanCircleMap

theorem isCompact_cleanCircle : IsCompact cleanCircle :=
  isCompact_range continuous_cleanCircleMap

theorem cleanCircle_eq_axis_range : cleanCircle=Set.range (ambientMap ∘ axisPoint) := by
  ext y
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨q,rfl⟩ := Circle.exp_surjective u
    exact ⟨q,(cleanCircleMap_exp q).symm⟩
  · rintro ⟨q,rfl⟩
    exact ⟨Circle.exp q,cleanCircleMap_exp q⟩

theorem cleanCircle_subset_fullTarget : cleanCircle ⊆ fullTarget := by
  rw [cleanCircle_eq_axis_range]
  rintro y ⟨q,rfl⟩
  exact ⟨axisPoint q,rfl⟩

end JainFirst.Pairwise.TrineAmbient
