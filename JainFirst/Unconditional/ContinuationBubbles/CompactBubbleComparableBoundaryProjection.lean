module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryGeometry
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryFixedDisc
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckResidualOpen
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-! Fixed-brane compact signed comparable data. At every step the target and side come from the selected original compact continuation member. -/

@[expose] public noncomputable section

open Bornology Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralEquationPassage ContinuationCentralSmallEnergy StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "IX" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod IR IX
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "aff" => StableExtraction.planeRescale

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- Once the selected comparable graph's actual horizontal coordinate
is constant, its tame product form area equals the native vertical
area, including on the full closed half-plane after filling. -/
theorem compact_comparable_boundary_project_native
    (D' : ContinuationData Ω) (U : Opens (R2 × X))
    (ω₀ : SmoothTwoForm IR R2) {p : R2}
    (w : ℂ → U) (hw : ContMDiffOn IC IG ∞ w HP)
    (hBase : ∀ z ∈ HP, ((w z : R2 × X)).1 = p)
    (hEq : ∀ z ∈ HP, mfderivWithin IC IG w HP z Complex.I =
      restrictGraphStructure (continuationPhysicalGraphACS (hΩ).isNondegenerate D') U
        (w z) (mfderivWithin IC IG w HP z (1 : ℂ))) :
    let Γ : ℂ → R2 × X := Subtype.val ∘ w
    let ωU : SmoothTwoForm IG U := SmoothForm.mpullback (Subtype.val : U → R2 × X)
      contMDiff_subtype_val (ω₀.prod Ω)
    ContMDiffOn IC IG ∞ Γ HP ∧
    (∀ z ∈ HP, mfderivWithin IC IG Γ HP z Complex.I =
      continuationPhysicalGraphACS (hΩ).isNondegenerate D'
        (Γ z) (mfderivWithin IC IG Γ HP z (1 : ℂ))) ∧
    EqOn (boundaryAreaDensity ωU w HP) (boundaryAreaDensity Ω (Prod.snd ∘ Γ) HP) HP := by
  let Γ : ℂ → R2 × X := Subtype.val ∘ w
  let J := continuationPhysicalGraphACS (hΩ).isNondegenerate D'
  let ωU : SmoothTwoForm IG U := SmoothForm.mpullback (Subtype.val : U → R2 × X)
    contMDiff_subtype_val (ω₀.prod Ω)
  have hΓ : ContMDiffOn IC IG ∞ Γ HP := contMDiff_subtype_val.comp_contMDiffOn hw
  have hDif := (uniqueDiffOn_setOfPred_le_im (0 : ℝ)).uniqueMDiffOn
  have hD (z : ℂ) (hz : z ∈ HP) (a : ℂ) :
      mfderivWithin IC IG Γ HP z a =
        Manifold.tangentSpaceOpenEquiv (I := IG) (w z) (mfderivWithin IC IG w HP z a) := by
    have h := DFunLike.congr_fun (mfderiv_comp_mfderivWithin z
      ((contMDiff_subtype_val (U := U) : ContMDiff IG IG ∞ (Subtype.val : U → R2 × X)).mdifferentiableAt (by simp))
      (hw.mdifferentiableOn (by simp) z hz) (hDif z hz)) a
    change mfderivWithin IC IG Γ HP z a = mfderiv IG IG (Subtype.val : U → R2 × X) (w z)
      (mfderivWithin IC IG w HP z a) at h
    rw [Manifold.mfderiv_subtype_val] at h
    exact h
  refine ⟨hΓ,?_,?_⟩
  · intro z hz
    rw [hD z hz Complex.I,hD z hz 1]
    have hh := hEq z hz
    let A := Manifold.tangentSpaceOpenEquiv (I := IG) (w z)
    have hJ : restrictGraphStructure J U (w z) (mfderivWithin IC IG w HP z (1 : ℂ)) =
        A.symm (J (w z : R2 × X) (A (mfderivWithin IC IG w HP z (1 : ℂ)))) := by
      rw [restrictGraphStructure,ContMDiffAlmostComplexStructure.toSmooth_apply,
        ContMDiffAlmostComplexStructure.restrictOpen_apply,SmoothAlmostComplexStructure.toContMDiff_apply]
    change A (mfderivWithin IC IG w HP z (Complex.I : ℂ)) =
      J (w z : R2 × X) (A (mfderivWithin IC IG w HP z (1 : ℂ)))
    rw [hh,hJ,ContinuousLinearEquiv.apply_symm_apply]
  · intro z hz
    let v := Prod.snd ∘ Γ
    have hv : ContMDiffOn IC IX ∞ v HP := contMDiff_snd.comp_contMDiffOn hΓ
    have hvₙ : MDifferentiableWithinAt IC IX v HP z := hv.mdifferentiableOn (by simp) z hz
    have hCe : EqOn Γ (fun t ↦ (p,v t)) HP := fun t ht ↦ Prod.ext (hBase t ht) rfl
    have hDer := mfderivWithin_congr_of_mem (I := IC) (I' := IG) hCe hz
    have hVertical (a : ℂ) : mfderivWithin IC IG Γ HP z a =
        (0,mfderivWithin IC IX v HP z a) := by
      erw [mfderivWithin_prodMk mdifferentiableWithinAt_const hvₙ (hDif z hz),
        mfderivWithin_const] at hDer
      exact DFunLike.congr_fun hDer a
    change boundaryAreaDensity ωU w HP z = boundaryAreaDensity Ω (Prod.snd ∘ Γ) HP z
    rw [boundaryAreaDensity,boundaryAreaDensity]
    change (SmoothForm.mpullback (Subtype.val : U → R2 × X) contMDiff_subtype_val
      (ω₀.prod Ω) : SmoothTwoForm IG U).eval₂ _ _ _ = _
    rw [SmoothForm.eval₂_mpullback,Manifold.mfderiv_subtype_val]
    change (ω₀.prod Ω).eval₂ (Γ z)
      ((Manifold.tangentSpaceOpenEquiv (I := IG) (w z)) (mfderivWithin IC IG w HP z (1 : ℂ)))
      ((Manifold.tangentSpaceOpenEquiv (I := IG) (w z)) (mfderivWithin IC IG w HP z Complex.I)) = _
    erw [← hD z hz 1,← hD z hz Complex.I,hVertical 1,hVertical Complex.I]
    rw [SmoothTwoForm.eval₂_prod]
    simp only [Manifold.tangentSpaceProdEquiv_apply,SmoothBundleForm.eval₂_zero_left,zero_add]
    rfl

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_comparable_boundary_project_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_comparable_boundary_project_native
