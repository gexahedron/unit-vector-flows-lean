module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.Fredholm.Restriction
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-! Read the exact derivative, kernel and index in the endpoint predicate's
`fderiv` coordinates. No geometry is changed in this operator packaging. -/

public noncomputable section

open Function

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false

/-- The derivative clauses after replacing the specified derivative by its
literal `fderiv` at the origin. -/
theorem roundTorusMovingHemisphereDisc_endpointOperators {X Y E : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X → Y) (F : X →L[ℝ] Y) (S : Submodule ℝ X) (eval : S → E)
    (o₀ o₁ : X) (n : ℤ)
    (hf : HasFDerivAt f F 0) (heval : HasFDerivAt eval (fderiv ℝ eval 0) 0)
    (ho₀ : F o₀ = 0) (ho₁ : F o₁ = 0) (hF : F.IsFredholm) (hIdx : F.index = n + 2)
    (hSF : ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := S) (F := Y) (F.comp S.subtypeL))
    (hSIdx : ContinuousLinearMap.index (𝕜 := ℝ) (E := S) (F := Y) (F.comp S.subtypeL) = n)
    (hOnto : Surjective (F.comp S.subtypeL))
    (hTrace : ∀ a, ∃ x : S, (F.comp S.subtypeL) x = 0 ∧ fderiv ℝ eval 0 x = a) :
    let fixed := fderiv ℝ f 0
    let A := fixed.comp S.subtypeL
    let evaluation := fderiv ℝ eval 0
    HasFDerivAt f fixed 0 ∧ HasFDerivAt eval evaluation 0 ∧
      fixed o₀ = 0 ∧ fixed o₁ = 0 ∧ fixed.IsFredholm ∧ fixed.index = n + 2 ∧
      ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := S) (F := Y) A ∧
      ContinuousLinearMap.index (𝕜 := ℝ) (E := S) (F := Y) A = n ∧
      Surjective A ∧ ∀ a, ∃ x : S, A x = 0 ∧ evaluation x = a := by
  dsimp only
  rw [hf.fderiv]
  exact ⟨hf, heval, ho₀, ho₁, hF, hIdx, hSF, hSIdx, hOnto, hTrace⟩

end JainFirst.NativeInterface.V2
