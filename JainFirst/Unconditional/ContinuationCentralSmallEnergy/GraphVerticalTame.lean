module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.NativeFibreArea
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphGaugeDerivative
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GaugedGraphEquation

/-! The actual straightened structure has standard horizontal block and an
everywhere tame vertical block for the unmodified physical cylindrical form. -/

@[expose] public noncomputable section

open Function Manifold TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {F : Type} [Fintype F]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "form" => (nativeLiftedCollarForm.prod (sphereProductForm F))


theorem gaugedGraphACS_horizontal (hf : SmoothTwoForm.IsNondegenerate form)
    (D : ContinuationData form) (p : R2 × M) (v : TangentSpace Ig p) :
    (continuationGaugedGraphACS W forward hf D p v).1 = (-v.1.2, v.1.1) := by
  let G := physicalGraphGauge (F := F) W forward
  let Jp := continuationPhysicalGraphACS hf D
  let Jg := continuationGaugedGraphACS W forward hf D
  have h := SmoothAlmostComplexStructure.mfderiv_pullback_apply G Jp p v
  change mfderiv Ig Ig G p (Jg p v) = Jp (G p) (mfderiv Ig Ig G p v) at h
  have h₁ := congrArg Prod.fst h
  change (mfderiv Ig Ig G p (Jg p v)).1 = (Jp (G p) (mfderiv Ig Ig G p v)).1 at h₁
  have hJ (q : R2 × M) (a : R2) (w : TangentSpace I q.2) :
      (Jp q (a,w)).1 = (-a.2, a.1) := by
    change (physicalGraphEndomorphism ((AlmostComplexStructure.product ℝ).constSmooth)
      D.complexStructure _ q (a,w)).1 = _
    rw [physicalGraphEndomorphism_apply, AlmostComplexStructure.constSmooth_apply,
      AlmostComplexStructure.product_apply]
  have he (k : TangentSpace Ig (G p)) : (Jp (G p) k).1 = (-k.1.2, k.1.1) :=
    hJ (G p) k.1 k.2
  rw [physicalGraphGauge_mfderiv_first, he, physicalGraphGauge_mfderiv_first] at h₁
  exact h₁

theorem gaugedGraphACS_vertical_tame (hf : SmoothTwoForm.IsNondegenerate form)
    (D : ContinuationData form) (p : R2 × M) (v : TangentSpace I p.2) (hv : v ≠ 0) :
    0 < (form).eval₂ p.2 v (continuationGaugedGraphACS W forward hf D p (0,v)).2 := by
  let G := physicalGraphGauge (F := F) W forward
  let Jp := continuationPhysicalGraphACS hf D
  let Jg := continuationGaugedGraphACS W forward hf D
  let r := originalClockExtended forward p.1
  let L := mfderiv I I (planarGaugeMotion W r) p.2
  have h := SmoothAlmostComplexStructure.mfderiv_pullback_apply G Jp p (0,v)
  change mfderiv Ig Ig G p (Jg p (0,v)) = Jp (G p) (mfderiv Ig Ig G p (0,v)) at h
  have hh : (Jg p (0,v)).1 = 0 := by
    change (continuationGaugedGraphACS W forward hf D p (0,v)).1 = ((0,0) : R2)
    simpa using gaugedGraphACS_horizontal W forward hf D p (0,v)
  have hJg : Jg p (0,v) = (0, (Jg p (0,v)).2) := Prod.ext hh rfl
  erw [hJg, physicalGraphGauge_mfderiv_vertical, physicalGraphGauge_mfderiv_vertical] at h
  have hp0 : (G p).1 = p.1 := physicalGraphGauge_first W forward p
  have hp1 : (G p).2 = planarGaugeMotion W r p.2 := rfl
  have hV : L (Jg p (0,v)).2 = D.complexStructure.tangentEndomorphism (G p) (L v) := by
    have := congrArg Prod.snd h
    change _ = (physicalGraphEndomorphism ((AlmostComplexStructure.product ℝ).constSmooth)
      D.complexStructure _ (G p) (0, L v)).2 at this
    erw [physicalGraphEndomorphism_apply] at this
    have hz1 : (0 : R2).1 = 0 := rfl
    have hz2 : (0 : R2).2 = 0 := rfl
    simp only [AlmostComplexStructure.constSmooth_apply,
      AlmostComplexStructure.product_apply, hz1, hz2, neg_zero, zero_smul, add_zero] at this
    erw [sub_zero] at this
    exact this
  have hL : Injective L := by
    let g := planarGaugeDiffeomorph (D := F) W r
    change Injective (mfderiv I I g p.2)
    rw [← g.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (g.mfderivToContinuousLinearEquiv (by simp) p.2).injective
  have hn : L v ≠ 0 := fun hz ↦ hv (hL (hz.trans (map_zero L).symm))
  have hp := D.tame (G p).1 (G p).2 (L v) hn
  change 0 < (form).eval₂ (G p).2 (L v) (D.complexStructure.tangentEndomorphism (G p) (L v)) at hp
  rw [← hV, hp1] at hp
  exact lt_of_lt_of_eq hp (planarGaugeMotion_preserves_native_form W r p.2 v (Jg p (0,v)).2)

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.gaugedGraphACS_vertical_tame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.gaugedGraphACS_vertical_tame
