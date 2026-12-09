module
public import JainFirst.Unconditional.ContinuationActualIndex.ActualNativeCoefficientPairRate

/-! Read the potential in a literal frozen state by differentiating only
the original physical displacement slot, at the same analytic point. -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff

namespace JainFirst.Unconditional.ContinuationActualIndex

open JainFirst.Analysis JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E X A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

local notation "Point" => ℝ × ℝ
local notation "Jet" => X × (Point →L[ℝ] X)
local notation "B" => HilbertParameters × (Jet × E)

/-- Use the identical displacement derivative in a frozen operator
and in the native coefficient-pair tail estimate. -/
theorem nativeContinuationJetCoefficientPair_frozenDisplacementDerivative
    (q : X × E → A) (clock : X → Point)
    (hq : ContDiff ℝ ∞ q) (hCl : ContDiff ℝ ∞ clock)
    {U : Set A} (hU : IsOpen U)
    (J : Point × A → A →L[ℝ] A) (V : (HilbertParameters × Point) × A → A)
    (hJ : ContDiffOn ℝ ∞ J (univ ×ˢ U)) (hV : ContDiffOn ℝ ∞ V (univ ×ˢ U))
    (a : HilbertParameters) (β : Jet)
    (hβ : (β,(0 : E)) ∈ JainFirst.Pairwise.NativeSelectedContinuationSection.domain q U) :
    (nativeContinuationJetCoefficientPair q clock J V (a,β,(0 : E))).2 =
      fderiv ℝ (fun x : E ↦ zeroth q clock J V (a,β,x)) 0 := by
  let D : Set B := univ ×ˢ JainFirst.Pairwise.NativeSelectedContinuationSection.domain q U
  have hD : IsOpen D := isOpen_univ.prod (isOpen_domain q hq hU)
  have hp : (a,β,(0 : E)) ∈ D := ⟨mem_univ _,hβ⟩
  have hZ := (contDiffOn_coefficients q clock hq hCl hJ hV).2
  have hZd : DifferentiableAt ℝ (zeroth q clock J V) (a,β,(0 : E)) :=
    (hZ.differentiableOn (by simp) _ hp).differentiableAt (hD.mem_nhds hp)
  let L : E →L[ℝ] B := (ContinuousLinearMap.inr ℝ HilbertParameters (Jet × E)).comp
    (ContinuousLinearMap.inr ℝ Jet E)
  have hQ : HasFDerivAt (fun x : E ↦ (a, β, x)) L 0 :=
    (hasFDerivAt_prodMk_right a (β,(0 : E))).comp 0
      (hasFDerivAt_prodMk_right β (0 : E))
  let lift (x : E) : B := (a,β,x)
  let Z := zeroth q clock J V
  have hL : HasFDerivAt lift L (0 : E) := hQ
  have hDZ : HasFDerivAt Z (fderiv ℝ Z (a,β,(0 : E))) (lift 0) := hZd.hasFDerivAt
  have hF : HasFDerivAt (Z ∘ lift) ((fderiv ℝ Z (a,β,(0 : E))).comp L) (0 : E) :=
    HasFDerivAt.comp (f := lift) (g := Z) (g' := fderiv ℝ Z (a,β,(0 : E))) (0 : E) hDZ hL
  exact hF.fderiv.symm

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.nativeContinuationJetCoefficientPair_frozenDisplacementDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeContinuationJetCoefficientPair_frozenDisplacementDerivative

end JainFirst.Unconditional.ContinuationActualIndex
