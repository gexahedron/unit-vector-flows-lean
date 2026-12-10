module

public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.PhysicalFamily
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.NativeFibreArea
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphGaugeDerivative
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback

import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff

/-!
# The original shear with a jointly smooth parameter clock

Every clock below is supplied explicitly by the retained translated tracks or
the original one-way tracks. The source point is fixed by the gauge. Its
vertical derivative preserves the native symplectic form, so the vertical
block stays tame for every parameter, before any compactness estimate.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationHomotopySmallEnergy

open Floer Floer.V4 _root_.JainFirst.Pairwise Pairwise.GraphTrace
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeRelativeContinuation
  ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  {F : Type} [Fintype F]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ia" => 𝓘(ℝ, ℝ)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "Rtwo" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (Rtwo × Rtwo)) × (F → Rtwo))
local notation "form" => (nativeLiftedCollarForm.prod (sphereProductForm F))

variable (κ : ℝ × R2 → ℝ) (hκ : ContDiff ℝ ∞ κ)

include hκ in
theorem parameterClock_smooth : ContMDiff ((Ia).prod Ib) Ia ∞ κ := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact hκ.contMDiff

include hκ in
theorem parameterFibreMap_smooth :
    ContMDiff ((Ia).prod Ig) I ∞
      (fun p : ℝ × (R2 × M) ↦ planarGaugeMotion W (κ (p.1, p.2.1)) p.2.2) :=
  (contMDiff_planarGaugeMotion W).comp
    (((parameterClock_smooth κ hκ).comp
      (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
        (contMDiff_snd.comp contMDiff_snd))

/-- The literal original fibre shear over the unchanged source point. -/
def parameterGauge (a : ℝ) : (R2 × M) ≃ₘ^∞⟮Ig, Ig⟯ (R2 × M) where
  toFun p := (p.1, planarGaugeMotion W (κ (a, p.1)) p.2)
  invFun p := (p.1, planarGaugeMotion W (-κ (a, p.1)) p.2)
  left_inv p := by
    apply Prod.ext
    · rfl
    · change planarGaugeMotion W (-κ (a, p.1))
        (planarGaugeMotion W (κ (a, p.1)) p.2) = p.2
      rw [planarGaugeMotion_add, neg_add_cancel, planarGaugeMotion_zero]
  right_inv p := by
    apply Prod.ext
    · rfl
    · change planarGaugeMotion W (κ (a, p.1))
        (planarGaugeMotion W (-κ (a, p.1)) p.2) = p.2
      rw [planarGaugeMotion_add, add_neg_cancel, planarGaugeMotion_zero]
  contMDiff_toFun := contMDiff_fst.prodMk
    ((parameterFibreMap_smooth W κ hκ).comp (contMDiff_const.prodMk contMDiff_id))
  contMDiff_invFun := contMDiff_fst.prodMk
    ((parameterFibreMap_smooth W (fun q ↦ -κ q) hκ.neg).comp
      (contMDiff_const.prodMk contMDiff_id))

theorem parameterGauge_jointSmooth :
    ContMDiff ((Ia).prod Ig) Ig ∞
      (fun p : ℝ × (R2 × M) ↦ parameterGauge W κ hκ p.1 p.2) :=
  (contMDiff_fst.comp contMDiff_snd).prodMk (parameterFibreMap_smooth W κ hκ)

theorem parameterGauge_inverse_jointSmooth :
    ContMDiff ((Ia).prod Ig) Ig ∞
      (fun p : ℝ × (R2 × M) ↦ (parameterGauge W κ hκ p.1).symm p.2) :=
  (contMDiff_fst.comp contMDiff_snd).prodMk
    (parameterFibreMap_smooth W (fun q ↦ -κ q) hκ.neg)

theorem parameterGauge_mfderiv_first (a : ℝ) (p : R2 × M)
    (v : TangentSpace Ig p) :
    (mfderiv Ig Ig (parameterGauge W κ hκ a) p v).1 = v.1 := by
  let G := parameterGauge (F := F) W κ hκ a
  have h := mfderiv_comp_apply p
    (mdifferentiableAt_fst : MDifferentiableAt Ig Ib Prod.fst (G p))
    (G.contMDiff.mdifferentiableAt (by simp)) v
  have he : Prod.fst ∘ G = (Prod.fst : R2 × M → R2) := rfl
  rw [he, mfderiv_fst, mfderiv_fst] at h
  exact h.symm

theorem parameterGauge_mfderiv_vertical (a : ℝ) (p : R2 × M)
    (v : TangentSpace I p.2) :
    mfderiv Ig Ig (parameterGauge W κ hκ a) p (0, v) =
      (0, mfderiv I I (planarGaugeMotion W (κ (a, p.1))) p.2 v) := by
  let G := parameterGauge (F := F) W κ hκ a
  let f : M → R2 × M := fun y ↦ (p.1, y)
  have hf : MDifferentiableAt I Ig f p.2 :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hf' : mfderiv I Ig f p.2 v = (0, v) := by
    change mfderiv I Ig (fun y : M ↦ (p.1, id y)) p.2 v = _
    rw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id,
      mfderiv_const, mfderiv_id]
    rfl
  have h := mfderiv_comp_apply p.2 (G.contMDiff.mdifferentiableAt (by simp)) hf v
  rw [hf'] at h
  have hm : MDifferentiableAt I I (planarGaugeMotion W (κ (a, p.1))) p.2 :=
    (planarGaugeDiffeomorph (D := F) W (κ (a, p.1))).contMDiff.mdifferentiableAt (by simp)
  have he : G ∘ f = fun y : M ↦ (p.1, planarGaugeMotion W (κ (a, p.1)) y) := rfl
  rw [he, mfderiv_prodMk mdifferentiableAt_const hm, mfderiv_const] at h
  exact h.symm

/-- Pull back the same physical graph structure by its actual clock. -/
def parameterGaugedStructure (hf : (form).IsNondegenerate)
    (D : SmoothFamily form) (a : ℝ) : SmoothAlmostComplexStructure Ig (R2 × M) :=
  SmoothAlmostComplexStructure.pullback (parameterGauge W κ hκ a)
    (continuationPhysicalGraphACS hf (D.data a))

theorem parameterGaugedStructure_jointSmooth (hf : (form).IsNondegenerate)
    (D : SmoothFamily form) :
    ContMDiff ((Ia).prod Ig) ((Ig).prod 𝓘(ℝ, (R2 × Fibre) →L[ℝ] (R2 × Fibre))) ∞
      (fun p : ℝ × (R2 × M) ↦ TotalSpace.mk' ((R2 × Fibre) →L[ℝ] (R2 × Fibre))
        (E := fun q : R2 × M ↦ TangentSpace Ig q →L[ℝ] TangentSpace Ig q) p.2
        ((parameterGaugedStructure W κ hκ hf D p.1).toEndomorphism p.2)) := by
  exact SmoothAlmostComplexStructure.contMDiff_pullback_family_of_contMDiff
    (IQ := Ia) («I» := Ig) (I' := Ig)
    (h := parameterGauge (F := F) W κ hκ)
    (J := fun a : ℝ ↦ continuationPhysicalGraphACS hf (D.data a))
    (parameterGauge_jointSmooth (F := F) W κ hκ)
    (parameterGauge_inverse_jointSmooth (F := F) W κ hκ)
    (physicalFamily_jointSmooth hf D)

/-- The source block is unchanged, with the original standard rotation. -/
theorem parameterGaugedStructure_horizontal (hf : (form).IsNondegenerate)
    (D : SmoothFamily form) (a : ℝ) (p : R2 × M) (v : TangentSpace Ig p) :
    (parameterGaugedStructure W κ hκ hf D a p v).1 = (-v.1.2, v.1.1) := by
  let G := parameterGauge (F := F) W κ hκ a
  let Jp := continuationPhysicalGraphACS hf (D.data a)
  let Jg := parameterGaugedStructure W κ hκ hf D a
  have h := SmoothAlmostComplexStructure.mfderiv_pullback_apply G Jp p v
  change mfderiv Ig Ig G p (Jg p v) = Jp (G p) (mfderiv Ig Ig G p v) at h
  have h₁ := congrArg Prod.fst h
  change (mfderiv Ig Ig G p (Jg p v)).1 =
    (Jp (G p) (mfderiv Ig Ig G p v)).1 at h₁
  have hJ (q : R2 × M) (b : R2) (w : TangentSpace I q.2) :
      (Jp q (b,w)).1 = (-b.2, b.1) := by
    change (physicalGraphEndomorphism ((AlmostComplexStructure.product ℝ).constSmooth)
      (D.data a).complexStructure _ q (b,w)).1 = _
    rw [physicalGraphEndomorphism_apply, AlmostComplexStructure.constSmooth_apply,
      AlmostComplexStructure.product_apply]
  have he (k : TangentSpace Ig (G p)) : (Jp (G p) k).1 = (-k.1.2,k.1.1) :=
    hJ (G p) k.1 k.2
  rw [parameterGauge_mfderiv_first, he, parameterGauge_mfderiv_first] at h₁
  exact h₁

/-- Positivity of the native vertical form is unchanged by the actual
spatial derivative of the shear, for every real parameter. -/
theorem parameterGaugedStructure_vertical_tame (hf : (form).IsNondegenerate)
    (D : SmoothFamily form) (a : ℝ) (p : R2 × M)
    (v : TangentSpace I p.2) (hv : v ≠ 0) :
    0 < (form).eval₂ p.2 v (parameterGaugedStructure W κ hκ hf D a p (0,v)).2 := by
  let G := parameterGauge (F := F) W κ hκ a
  let Jp := continuationPhysicalGraphACS hf (D.data a)
  let Jg := parameterGaugedStructure W κ hκ hf D a
  let r := κ (a, p.1)
  let L := mfderiv I I (planarGaugeMotion W r) p.2
  have h := SmoothAlmostComplexStructure.mfderiv_pullback_apply G Jp p (0,v)
  change mfderiv Ig Ig G p (Jg p (0,v)) = Jp (G p) (mfderiv Ig Ig G p (0,v)) at h
  have hh : (Jg p (0,v)).1 = 0 := by
    change (parameterGaugedStructure W κ hκ hf D a p (0,v)).1 = ((0,0) : R2)
    simpa using parameterGaugedStructure_horizontal W κ hκ hf D a p (0,v)
  have hJg : Jg p (0,v) = (0, (Jg p (0,v)).2) := Prod.ext hh rfl
  erw [hJg, parameterGauge_mfderiv_vertical, parameterGauge_mfderiv_vertical] at h
  have hp1 : (G p).2 = planarGaugeMotion W r p.2 := rfl
  have hV : L (Jg p (0,v)).2 = (D.data a).complexStructure.tangentEndomorphism (G p) (L v) := by
    have h' := congrArg Prod.snd h
    change _ = (physicalGraphEndomorphism ((AlmostComplexStructure.product ℝ).constSmooth)
      (D.data a).complexStructure _ (G p) (0, L v)).2 at h'
    erw [physicalGraphEndomorphism_apply] at h'
    have hz1 : (0 : R2).1 = 0 := rfl
    have hz2 : (0 : R2).2 = 0 := rfl
    simp only [AlmostComplexStructure.constSmooth_apply, AlmostComplexStructure.product_apply,
      hz1, hz2, neg_zero, zero_smul, add_zero] at h'
    erw [sub_zero] at h'
    exact h'
  have hL : Injective L := by
    let g := planarGaugeDiffeomorph (D := F) W r
    change Injective (mfderiv I I g p.2)
    rw [← g.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (g.mfderivToContinuousLinearEquiv (by simp) p.2).injective
  have hn : L v ≠ 0 := fun hz ↦ hv (hL (hz.trans (map_zero L).symm))
  have hp := (D.data a).tame (G p).1 (G p).2 (L v) hn
  change 0 < (form).eval₂ (G p).2 (L v)
    ((D.data a).complexStructure.tangentEndomorphism (G p) (L v)) at hp
  rw [← hV, hp1] at hp
  exact lt_of_lt_of_eq hp
    (planarGaugeMotion_preserves_native_form W r p.2 v (Jg p (0,v)).2)

/-- The literal original gauged graph family in the compact-family
interface; the imaginary auxiliary parameter is unused. -/
def gaugedGraphFamily (hf : (form).IsNondegenerate) (D : SmoothFamily form) :
    ContMDiffAlmostComplexStructureFamily Ig (R2 × M) Ib R2 ⊤ :=
  ContMDiffAlmostComplexStructureFamily.ofContMDiff
    (fun p ↦ (parameterGaugedStructure W κ hκ hf D p.1.1).toEndomorphism p.2)
    ((parameterGaugedStructure_jointSmooth W κ hκ hf D).comp
      ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    (by intro p v; exact (parameterGaugedStructure W κ hκ hf D p.1.1).apply_apply p.2 v)

theorem gaugedGraphFamily_apply (hf : (form).IsNondegenerate) (D : SmoothFamily form)
    (p : R2 × (R2 × M)) (v : TangentSpace Ig p.2) :
    (gaugedGraphFamily W κ hκ hf D).tangentEndomorphism p v =
      parameterGaugedStructure W κ hκ hf D p.1.1 p.2 v := by
  rw [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply]
  change ((gaugedGraphFamily W κ hκ hf D).toEndomorphism p) v = _
  rw [show (gaugedGraphFamily W κ hκ hf D).toEndomorphism p =
      (parameterGaugedStructure W κ hκ hf D p.1.1).toEndomorphism p.2 from
    ContMDiffAlmostComplexStructureFamily.ofContMDiff_toEndomorphism_apply _ _ _ p]
  rfl

end JainFirst.Unconditional.ContinuationHomotopySmallEnergy
