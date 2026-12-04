module

public import JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData
public import JainFirst.Native.StripAnalysis.ScalarStripOperator
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-! The exact principal endomorphism of the native plateau in the
unrotated product frame, with an arbitrary retained compact frame. -/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold
open JainFirst.Floer JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeCylindricalEdgeFirst

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (D : Type) [Fintype D]
local notation "Pair" => UnitSphere × UnitSphere
local notation "Rest" => D → UnitSphere
local notation "IP" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "IK" => (ModelWithCorners.prod IP (sphereProductModel D))
local notation "IE" => (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) IP) (sphereProductModel D))
local notation "Vₚ" => EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
local notation "Vᵣ" => D → EuclideanSpace ℝ (Fin 2)
local notation "Vₖ" => Vₚ × Vᵣ

/-- A compact center frame crossed with the unchanged planar coordinate,
in the native edge-first tangent order. -/
def nativeEndProductFrame (z : ℂ) (x : Pair × Rest)
    (e : Vₖ ≃L[ℝ] TangentSpace IK x) :
    (ℂ × Vₖ) ≃L[ℝ] TangentSpace IE ((z,x.1),x.2) :=
  ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr e).trans
    (ContinuousLinearEquiv.prodAssoc ℝ ℂ Vₚ Vᵣ).symm

/-- The concrete frame is the same frame obtained by differentiating
the physical regrouping equivalence, as used to read the trace planes. -/
theorem nativeEndProductFrame_eq_reassociate (z : ℂ) (x : Pair × Rest)
    (e : Vₖ ≃L[ℝ] TangentSpace IK x) :
    nativeEndProductFrame D z x e =
      ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr e).trans
        ((toCompactProduct D).mfderivToContinuousLinearEquiv (by simp) ((z,x.1),x.2)).symm := by
  ext1
  funext v
  let d := (toCompactProduct D).mfderivToContinuousLinearEquiv (by simp) ((z,x.1),x.2)
  apply d.injective
  change d (nativeEndProductFrame D z x e v) = d (d.symm (v.1, e v.2))
  rw [d.apply_symm_apply]
  have hd : d.toContinuousLinearMap = mfderiv IE (ModelWithCorners.prod 𝓘(ℝ, ℂ) IK)
      (toCompactProduct D) ((z,x.1),x.2) :=
    (toCompactProduct D).mfderivToContinuousLinearEquiv_coe (by simp)
  change d.toContinuousLinearMap (nativeEndProductFrame D z x e v) = _
  rw [hd, toCompactProduct_derivative]
  rfl

/-- The same frame can be read by differentiating the inverse
regrouping, which is the form used by the physical boundary traces. -/
theorem nativeEndProductFrame_eq_inverse_reassociate (z : ℂ) (x : Pair × Rest)
    (e : Vₖ ≃L[ℝ] TangentSpace IK x) :
    nativeEndProductFrame D z x e =
      ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr e).trans
        ((toCompactProduct D).symm.mfderivToContinuousLinearEquiv (by simp) (z,x)) := by
  rw [nativeEndProductFrame_eq_reassociate]
  ext1
  funext v
  let a := toCompactProduct D
  let p := ((z,x.1),x.2)
  let d := a.mfderivToContinuousLinearEquiv (by simp) p
  let d' := a.symm.mfderivToContinuousLinearEquiv (by simp) (z,x)
  apply d.injective
  change d (d.symm (v.1, e v.2)) = d (d' (v.1, e v.2))
  rw [d.apply_symm_apply]
  have hd := a.mfderivToContinuousLinearEquiv_coe (by simp) (x := p)
  have hd' := a.symm.mfderivToContinuousLinearEquiv_coe (by simp) (x := (z,x))
  change (v.1, e v.2) = d.toContinuousLinearMap (d'.toContinuousLinearMap (v.1, e v.2))
  rw [show d.toContinuousLinearMap = _ from hd, show d'.toContinuousLinearMap = _ from hd']
  have hp : a p = (z,x) := toCompactProduct_apply D p
  rw [← hp]
  exact (a.mfderiv_apply_mfderiv_symm_apply (by simp) p (v.1, e v.2)).symm

/-- The actual edge-first principal coefficient is the standard planar
complex structure and the original compact principal, not a rescaled
model or a different choice of end datum. -/
theorem nativeEndProductFrame_principal
    {J₀ : SmoothAlmostComplexStructure IK (Pair × Rest)}
    (h₀ : (compactForm D).Compatible J₀) (Q : Fin 3 → StripData (compactForm D))
    {c : ℝ} (hc : 0 < c) (k : Fin 3) (t : ℝ)
    {z : ℂ} (hz : z ∈ nativeCylindricalEndNeighborhood c k)
    (x : Pair × Rest) (e : Vₖ ≃L[ℝ] TangentSpace IK x)
    (v : ℂ × Vₖ) :
    (nativeEndProductFrame D z x e).symm
      ((data D h₀ Q c).complexStructure.tangentEndomorphism (t, ((z,x.1),x.2))
        (nativeEndProductFrame D z x e v)) =
      (scalarStripComplexStructure v.1,
        e.symm ((Q k).complexStructure.tangentEndomorphism (t,x) (e v.2))) := by
  apply (nativeEndProductFrame D z x e).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, data_at_end D h₀ Q hc k t hz]
  change ((Complex.I * v.1,
      ((Q k).complexStructure.tangentEndomorphism (t,x) (e v.2)).1),
      ((Q k).complexStructure.tangentEndomorphism (t,x) (e v.2)).2) =
    ((scalarStripComplexStructure v.1,
      (e (e.symm ((Q k).complexStructure.tangentEndomorphism (t,x) (e v.2)))).1),
      (e (e.symm ((Q k).complexStructure.tangentEndomorphism (t,x) (e v.2)))).2)
  rw [e.apply_symm_apply, show scalarStripComplexStructure v.1 = Complex.I * v.1 from
    AlmostComplexStructure.ofComplexModule_apply v.1]

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.nativeEndProductFrame_principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.nativeEndProductFrame_principal

/-- info: 'JainFirst.Pairwise.nativeEndProductFrame_eq_reassociate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.nativeEndProductFrame_eq_reassociate

/-- info: 'JainFirst.Pairwise.nativeEndProductFrame_eq_inverse_reassociate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.nativeEndProductFrame_eq_inverse_reassociate
