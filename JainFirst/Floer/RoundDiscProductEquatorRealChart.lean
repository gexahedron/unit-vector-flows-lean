module

public import JainFirst.Floer.RoundDiscProductEquatorCoordinates
import all JainFirst.Floer.RoundDiscProductEquatorCoordinates

/-! The restriction of the actual sphere coordinate to its real equator. -/

public noncomputable section

open Complex Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 85000

local notation "ψ(" a ")" => (PartialDiffeomorph.toOpenPartialHomeomorph (roundDiscEquatorCoordinate a))

private theorem ofReal_mem_roundDiscEquatorCoordinate_target (a : Circle) (t : ℝ) :
    (t : ℂ) ∈ ψ(a).target :=
  (roundDiscEquatorCoordinate_target a t).2 (add_I_ne_zero_of_im_nonneg (by simp))

/-- The literal round equator point with real centered Cayley coordinate `t`. -/
def roundDiscEquatorRealPoint (a : Circle) (t : ℝ) : roundDiscSphereEquator :=
  ⟨(roundDiscEquatorCoordinate a).symm (t : ℂ),
    (roundDiscEquatorCoordinate_symm_mem_iff a (add_I_ne_zero_of_im_nonneg (by simp))).2 (by simp)⟩

/-- The real inverse Cayley chart is open in the native equator topology.
It is the restriction of the same physical chart used to build the tube. -/
def roundDiscEquatorRealChart (a : Circle) : OpenPartialHomeomorph ℝ roundDiscSphereEquator where
  toFun := roundDiscEquatorRealPoint a
  invFun p := (ψ(a) p.val).re
  source := univ
  target := Subtype.val ⁻¹' ψ(a).source
  map_source' t _ := ψ(a).map_target (ofReal_mem_roundDiscEquatorCoordinate_target a t)
  map_target' _ _ := mem_univ _
  left_inv' t _ := by
    change (ψ(a) (ψ(a).symm (t : ℂ))).re = t
    rw [ψ(a).right_inv (ofReal_mem_roundDiscEquatorCoordinate_target a t), Complex.ofReal_re]
  right_inv' p hp := by
    have hs : p.val ∈ ψ(a).source := hp
    have ht : ψ(a) p.val ∈ (roundDiscEquatorCoordinate a).target := ψ(a).map_source hs
    have hw := (roundDiscEquatorCoordinate_target a (ψ(a) p.val)).1 ht
    have him : (ψ(a) p.val).im = 0 := by
      apply (roundDiscEquatorCoordinate_symm_mem_iff a hw).1
      change ψ(a).symm (ψ(a) p.val) ∈ roundDiscSphereEquator
      rw [ψ(a).left_inv hs]
      exact p.property
    have ha : (((ψ(a) p.val).re : ℝ) : ℂ) = ψ(a) p.val :=
      Complex.ext (by simp) (by exact him.symm)
    apply Subtype.ext
    change ψ(a).symm (((ψ(a) p.val).re : ℝ) : ℂ) = p.val
    rw [ha, ψ(a).left_inv hs]
  open_source := isOpen_univ
  open_target := ψ(a).open_source.preimage continuous_subtype_val
  continuousOn_toFun := by
    have h := (ψ(a).continuousOn_invFun.comp Complex.continuous_ofReal.continuousOn
      (fun t _ ↦ ofReal_mem_roundDiscEquatorCoordinate_target a t) :
        ContinuousOn (fun t : ℝ ↦ ψ(a).symm (t : ℂ)) univ)
    exact (Topology.IsInducing.subtypeVal.continuousOn_iff).2 h
  continuousOn_invFun := (Complex.continuous_re.comp_continuousOn
    (ψ(a).continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx ↦ hx)))

@[simp] theorem roundDiscEquatorRealChart_zero (a : Circle) :
    roundDiscEquatorRealChart a 0 = roundDiscSphereEquatorPoint a := by
  apply Subtype.ext
  change (roundDiscEquatorCoordinate a).symm ((0 : ℝ) : ℂ) = _
  rw [Complex.ofReal_zero, roundDiscEquatorCoordinate_symm_zero]

end JainFirst.NativeInterface.V2
