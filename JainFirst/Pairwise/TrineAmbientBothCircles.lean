module

public import JainFirst.Pairwise.TrineCleanCircle
public import JainFirst.Pairwise.TrineAmbientExtension
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic

/-! One global native compatible almost complex structure with the two
prescribed product normal forms near the two actual clean circles. -/

@[expose] public noncomputable section

open Set TopologicalSpace TauCeti Filter Topology Bundle
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

set_option backward.isDefEq.respectTransparency false

local notation "IS" => 𝓘(ℝ, Space)
local notation "E₃" => EuclideanSpace ℝ (Fin 2) ×
  (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The second actual compact clean circle, obtained by the native factor swap. -/
def otherCleanCircle : Set TrineProduct := swapLast '' cleanCircle

theorem isCompact_otherCleanCircle : IsCompact otherCleanCircle :=
  isCompact_cleanCircle.image swapLast.continuous

private theorem point_eq_imp_longitude_eq (h : SphereCylinder.Height) (u v : Circle)
    (huv : SphereCylinder.point h u=SphereCylinder.point h v) : u=v := by
  have hh : SphereCylinder.pointNonpolar h u=SphereCylinder.pointNonpolar h v :=
    Subtype.ext huv
  simpa only [SphereCylinder.longitude_pointNonpolar] using
    congrArg SphereCylinder.longitude hh

theorem cleanCircles_disjoint : Disjoint cleanCircle otherCleanCircle := by
  apply Set.disjoint_left.mpr
  rintro p ⟨u,hu⟩ ⟨y,⟨v,hv⟩,hp⟩
  subst y
  have he : cleanCircleMap u=swapLast (cleanCircleMap v) := hu.trans hp.symm
  have huv : u=v := point_eq_imp_longitude_eq _ _ _ (congrArg Prod.fst he)
  subst v
  have hphase : Circle.exp (2*Real.pi/3)=Circle.exp (-(2*Real.pi/3)) := by
    have hh := point_eq_imp_longitude_eq _ _ _ (congrArg (fun p : TrineProduct ↦ p.2.1) he)
    exact mul_left_cancel hh
  have hh := Circle.exp_injOn_Icc (a := -(2*Real.pi/3)) (b := 2*Real.pi/3)
    (by linarith [Real.pi_pos])
    (show 2*Real.pi/3 ∈ Icc (-(2*Real.pi/3)) (2*Real.pi/3) by
      constructor <;> linarith [Real.pi_pos])
    (show -(2*Real.pi/3) ∈ Icc (-(2*Real.pi/3)) (2*Real.pi/3) by
      constructor <;> linarith [Real.pi_pos]) hphase
  linarith [Real.pi_pos]

theorem swapLast_pullback_form :
    SmoothForm.mpullback swapLast swapLast.contMDiff trineProductForm=trineProductForm := by
  apply SmoothBundleForm.ext_eval₂
  intro p v w
  rw [SmoothForm.eval₂_mpullback]
  exact swapLast_area p v w

theorem swapLast_pullback_compatible (J : SmoothAlmostComplexStructure I₃ TrineProduct)
    (hJ : trineProductForm.Compatible J) :
    trineProductForm.Compatible (J.pullback swapLast) := by
  have hh := hJ.pullback swapLast
  rw [swapLast_pullback_form] at hh
  exact hh

private theorem contMDiff_structureField (J : SmoothAlmostComplexStructure I₃ TrineProduct) :
    ContMDiff I₃ ((I₃).prod 𝓘(ℝ,E₃ →L[ℝ] E₃)) ∞
      (fun y ↦ TotalSpace.mk' (E₃ →L[ℝ] E₃)
        (E := fun y : TrineProduct ↦ TangentSpace I₃ y →L[ℝ] TangentSpace I₃ y)
        y (LinearMap.toContinuousLinearMap (J.almostComplexStructureAt y).toLinearMap)) := by
  refine J.toEndomorphism.contMDiff.congr fun y ↦ ?_
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
  congr 1

/-- The actual two compact clean circles admit disjoint swapped tubes inside
any specified open neighbourhood of the first one. -/
theorem exists_disjoint_circle_tube (U : Opens TrineProduct) (hCU : cleanCircle ⊆ U) :
    ∃ V : Opens TrineProduct, cleanCircle ⊆ V ∧ closure (V : Set TrineProduct) ⊆ U ∧
      Disjoint (closure (V : Set TrineProduct)) (swapLast '' closure (V : Set TrineProduct)) := by
  obtain ⟨O,W,hO,hW,hCO,hCW,hOW⟩ := normal_separation
    isCompact_cleanCircle.isClosed isCompact_otherCleanCircle.isClosed cleanCircles_disjoint
  let B : Set TrineProduct := (U : Set TrineProduct) ∩ (O ∩ swapLast ⁻¹' W)
  have hB : IsOpen B := U.isOpen.inter (hO.inter (hW.preimage swapLast.continuous))
  have hCB : cleanCircle ⊆ B := by
    intro x hx
    exact ⟨hCU hx,hCO hx,hCW ⟨x,hx,rfl⟩⟩
  obtain ⟨V,hV,hCV,hVB⟩ := isCompact_cleanCircle.exists_isOpen_closure_subset
    (hB.mem_nhdsSet.mpr hCB)
  refine ⟨⟨V,hV⟩,hCV,fun x hx ↦ (hVB hx).1,?_⟩
  apply Set.disjoint_left.mpr
  rintro x hx ⟨y,hy,rfl⟩
  exact Set.disjoint_left.mp hOW (hVB hx).2.1 (hVB hy).2.2

/-- One constructed global compatible field agrees with the C+ model and
its factor-swapped C− model on disjoint actual neighbourhoods. -/
theorem exists_globalJ_near_both_cleanCircles :
    ∃ (V : Opens TrineProduct) (J : SmoothAlmostComplexStructure I₃ TrineProduct),
      cleanCircle ⊆ V ∧ closure (V : Set TrineProduct) ⊆ fullTarget ∧
      Disjoint (V : Set TrineProduct) (swapLast '' (V : Set TrineProduct)) ∧
      trineProductForm.Compatible J ∧
      (∀ (z : ambientDomain), ambientMap z ∈ V → ∀ (v : TangentSpace IS z),
        J (ambientMap z) (mfderiv IS I₃ ambientMap z v)=
          mfderiv IS I₃ ambientMap z (fullLinearJ v)) ∧
      (∀ (z : ambientDomain), ambientMap z ∈ V → ∀ (v : TangentSpace IS z),
        J (otherAmbientMap z) (mfderiv IS I₃ otherAmbientMap z v)=
          mfderiv IS I₃ otherAmbientMap z (fullLinearJ v)) := by
  obtain ⟨U,hCU,hUfull,hUdisj⟩ :=
    exists_disjoint_circle_tube fullTarget cleanCircle_subset_fullTarget
  obtain ⟨V,hVo,hCV,hVU⟩ := isCompact_cleanCircle.exists_isOpen_closure_subset
    (U.isOpen.mem_nhdsSet.mpr hCU)
  obtain ⟨Jpos,hJpos,hlocal⟩ := exists_globalJ_eq_on_closed isClosed_closure hUfull
  let Jneg := Jpos.pullback swapLast
  have hJneg : trineProductForm.Compatible Jneg := swapLast_pullback_compatible Jpos hJpos
  let W : Set TrineProduct := swapLast ⁻¹' (U : Set TrineProduct)
  let A : Set TrineProduct := swapLast ⁻¹' closure V
  have hWA : A ⊆ W := fun x hx ↦ hVU hx
  obtain ⟨J,hJ,hminus,hplus,_⟩ := hJpos.exists_compatible_eqOn
    (fun x ↦ Jneg.almostComplexStructureAt x)
    (fun x _ ↦ hJneg.compatibleAt x)
    (U.isOpen.preimage swapLast.continuous)
    (isClosed_closure.preimage swapLast.continuous) hWA
    (contMDiff_structureField Jneg).contMDiffOn
  have hVsub : V ⊆ U := subset_trans subset_closure hVU
  have hVfull : closure V ⊆ fullTarget := fun x hx ↦ hUfull (subset_closure (hVU hx))
  have hVp (x : TrineProduct) (hx : x ∈ V) : x ∉ W := by
    intro hWx
    exact Set.disjoint_left.mp hUdisj (subset_closure (hVsub hx))
      ⟨swapLast x,subset_closure hWx,swapLast_twice x⟩
  have hlocalPos (z : ambientDomain) (hz : ambientMap z ∈ U) (v : TangentSpace IS z) :
      Jpos (ambientMap z) (mfderiv IS I₃ ambientMap z v)=
        mfderiv IS I₃ ambientMap z (fullLinearJ v) := by
    have hh := hlocal (ambientMap z) (subset_closure hz) (mfderiv IS I₃ ambientMap z v)
    refine hh.trans ?_
    change fullTargetJ (fullCover z) (mfderiv IS I₃ ambientMap z v)=_
    rw [← fullCover_derivative,fullTargetJ_transport,fullCover_derivative]
  refine ⟨⟨V,hVo⟩,J,hCV,hVfull,?_,hJ,?_,?_⟩
  · apply hUdisj.mono (fun _ hx ↦ subset_closure (hVsub hx))
    exact Set.image_mono (fun _ hx ↦ subset_closure (hVsub hx))
  · intro z hz v
    have he := hplus (ambientMap z) (hVp _ hz)
    have hev := congrArg (fun K : AlmostComplexStructure (TangentSpace I₃ (ambientMap z)) ↦ K (mfderiv IS I₃ ambientMap z v)) he
    simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,ContinuousLinearMap.coe_coe] at hev
    exact hev.trans (hlocalPos z (hVsub hz) v)
  · intro z hz v
    have hx : otherAmbientMap z ∈ A := by
      change swapLast (swapLast (ambientMap z)) ∈ closure V
      exact subset_closure hz
    have he := hminus (otherAmbientMap z) hx
    have hev := congrArg (fun K : AlmostComplexStructure (TangentSpace I₃ (otherAmbientMap z)) ↦ K (mfderiv IS I₃ otherAmbientMap z v)) he
    simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,ContinuousLinearMap.coe_coe] at hev
    refine hev.trans ?_
    apply (swapLast.isInvertible_mfderiv (by simp)).injective
    rw [SmoothAlmostComplexStructure.mfderiv_pullback_apply]
    have hcomp (v : TangentSpace IS z) :
        mfderiv I₃ I₃ swapLast (otherAmbientMap z)
          (mfderiv IS I₃ otherAmbientMap z v)=mfderiv IS I₃ ambientMap z v := by
      rw [otherAmbientMap,mfderiv_comp_apply z
        (swapLast.mdifferentiable (by simp) _)
        (contMDiff_ambientMap.mdifferentiableAt (by simp)),
        swapLast_derivative,swapLast_derivative]
      exact Prod.ext rfl (Prod.ext rfl rfl)
    rw [hcomp,hcomp]
    exact hlocalPos z (hVsub hz) v

end JainFirst.Pairwise.TrineAmbient
