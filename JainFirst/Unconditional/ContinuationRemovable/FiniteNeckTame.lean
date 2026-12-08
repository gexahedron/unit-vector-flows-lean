module

public import JainFirst.Unconditional.ContinuationRemovable.FiniteNeckGauge
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.NativeFibreArea
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.ConfinedPhysicalGraph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! Native symplectic taming for the exact finite-neck round-trip graph.
The two retained physical labels are not changed; only the full graph's
source-preserving coordinate gauge is used. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  NativeCylindricalSelectedComparison ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool) (T : ℝ)
  {F : Type} [Fintype F]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ,ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "Idom" => 𝓘(ℝ,R2)
local notation "Ig" => ModelWithCorners.prod Idom I
local notation "form" => (nativeLiftedCollarForm.prod (sphereProductForm F))

/-- The pullback includes precisely the original finite-neck Hamiltonian. -/
def finiteNeckGraphACS (hf : SmoothTwoForm.IsNondegenerate form) (D : ContinuationData form) :
    SmoothAlmostComplexStructure Ig (R2 × M) :=
  SmoothAlmostComplexStructure.pullback (finiteNeckGraphGauge W forward T)
    (continuationPhysicalGraphACS hf D)

theorem finiteNeckGraphGauge_mfderiv_first (p : R2 × M) (v : TangentSpace Ig p) :
    (mfderiv Ig Ig (finiteNeckGraphGauge W forward T) p v).1 = v.1 := by
  let G := finiteNeckGraphGauge (F := F) W forward T
  have h := mfderiv_comp_apply p
    (mdifferentiableAt_fst : MDifferentiableAt Ig Idom Prod.fst (G p))
    (G.contMDiff.mdifferentiableAt (by simp)) v
  have he : Prod.fst ∘ G = (Prod.fst : R2 × M → R2) := funext (finiteNeckGraphGauge_first W forward T)
  rw [he, mfderiv_fst, mfderiv_fst] at h
  exact h.symm

theorem finiteNeckGraphGauge_mfderiv_vertical (p : R2 × M) (v : TangentSpace I p.2) :
    mfderiv Ig Ig (finiteNeckGraphGauge W forward T) p (0, v) =
      (0, mfderiv I I (planarGaugeMotion W (finiteNeckClockExtended forward T p.1)) p.2 v) := by
  let G := finiteNeckGraphGauge (F := F) W forward T
  let κ : M → R2 × M := fun y ↦ (p.1, y)
  have hκ : MDifferentiableAt I Ig κ p.2 := mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hκ' : mfderiv I Ig κ p.2 v = (0, v) := by
    change mfderiv I Ig (fun y : M ↦ (p.1, id y)) p.2 v = _
    rw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id,
      mfderiv_const, mfderiv_id]
    rfl
  have h := mfderiv_comp_apply p.2 (G.contMDiff.mdifferentiableAt (by simp)) hκ v
  rw [hκ'] at h
  have hm : MDifferentiableAt I I (planarGaugeMotion W (finiteNeckClockExtended forward T p.1)) p.2 :=
    (planarGaugeDiffeomorph (D := F) W (finiteNeckClockExtended forward T p.1)).contMDiff.mdifferentiableAt
      (by simp)
  have he : G ∘ κ = fun y : M ↦ (p.1, planarGaugeMotion W (finiteNeckClockExtended forward T p.1) y) :=
    rfl
  rw [he, mfderiv_prodMk mdifferentiableAt_const hm, mfderiv_const] at h
  exact h.symm

theorem finiteNeckGraphACS_horizontal (hf : SmoothTwoForm.IsNondegenerate form)
    (D : ContinuationData form) (p : R2 × M) (v : TangentSpace Ig p) :
    (finiteNeckGraphACS W forward T hf D p v).1 = (-v.1.2, v.1.1) := by
  let G := finiteNeckGraphGauge (F := F) W forward T
  let Jp := continuationPhysicalGraphACS hf D
  let Jg := finiteNeckGraphACS W forward T hf D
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
  rw [finiteNeckGraphGauge_mfderiv_first, he, finiteNeckGraphGauge_mfderiv_first] at h₁
  exact h₁

theorem finiteNeckGraphACS_vertical_tame (hf : SmoothTwoForm.IsNondegenerate form)
    (D : ContinuationData form) (p : R2 × M) (v : TangentSpace I p.2) (hv : v ≠ 0) :
    0 < (form).eval₂ p.2 v (finiteNeckGraphACS W forward T hf D p (0,v)).2 := by
  let G := finiteNeckGraphGauge (F := F) W forward T
  let Jp := continuationPhysicalGraphACS hf D
  let Jg := finiteNeckGraphACS W forward T hf D
  let r := finiteNeckClockExtended forward T p.1
  let L := mfderiv I I (planarGaugeMotion W r) p.2
  have h := SmoothAlmostComplexStructure.mfderiv_pullback_apply G Jp p (0,v)
  change mfderiv Ig Ig G p (Jg p (0,v)) = Jp (G p) (mfderiv Ig Ig G p (0,v)) at h
  have hh : (Jg p (0,v)).1 = 0 := by
    change (finiteNeckGraphACS W forward T hf D p (0,v)).1 = ((0,0) : R2)
    simpa using finiteNeckGraphACS_horizontal W forward T hf D p (0,v)
  have hJg : Jg p (0,v) = (0, (Jg p (0,v)).2) := Prod.ext hh rfl
  erw [hJg, finiteNeckGraphGauge_mfderiv_vertical, finiteNeckGraphGauge_mfderiv_vertical] at h
  have hp0 : (G p).1 = p.1 := finiteNeckGraphGauge_first W forward T p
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

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.finiteNeckGraphGauge_mfderiv_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.finiteNeckGraphGauge_mfderiv_vertical

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.finiteNeckGraphACS_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.finiteNeckGraphACS_horizontal

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.finiteNeckGraphACS_vertical_tame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.finiteNeckGraphACS_vertical_tame
