module

public import JainFirst.Floer.V4.PairExistence.CompactChordFibreSplice
import all JainFirst.Floer.V4.PairExistence.SpatialChordSpliceCompatibility

/-! The central splice derivative uses exactly the blended alignment,
including at nonstationary first-jet features. -/

public noncomputable section

open Function Set

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

variable {X Y E : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Feature" => (X × Y × ℝ)

/-- The actual derivative at zero equals the matrix used to align both
component trace spaces. -/
theorem fiberDerivative_compactChordSplice_eq_jacobian
    (L : X × E → E) (R : Y × E → E) (eL eR : E ≃L[ℝ] E) {q : Feature}
    (hL : DifferentiableAt ℝ L (q.1,0)) (hR : DifferentiableAt ℝ R (q.2.1,0))
    (hAt : DifferentiableAt ℝ (compactChordSplice L R eL eR) (q,0))
    (h₀ : (fiberDerivative L (q.1,0)).IsInvertible)
    (h₁ : (fiberDerivative R (q.2.1,0)).IsInvertible) :
    fiberDerivative (compactChordSplice L R eL eR) (q,0) =
      compactChordSpliceJacobian L R eL eR q := by
  let J := compactChordSpliceJacobian L R eL eR q
  let A := fiberDerivative L (q.1,0)
  let B := fiberDerivative R (q.2.1,0)
  let f := A.inverse.comp J
  let g := B.inverse.comp J
  have hf : f 0 = 0 := map_zero f
  have hg : g 0 = 0 := map_zero g
  have hAL : A.comp f = J := ContinuousLinearMap.ext fun x ↦
    clm_apply_inverse_apply_of_isInvertible h₀ (J x)
  have hBR : B.comp g = J := ContinuousLinearMap.ext fun x ↦
    clm_apply_inverse_apply_of_isInvertible h₁ (J x)
  have hDL : HasFDerivAt (fun v : E ↦ L (q.1,v)) A (f 0) := by
    rw [hf]
    exact hasFDerivAt_fiberDerivative L hL
  have hDR : HasFDerivAt (fun v : E ↦ R (q.2.1,v)) B (g 0) := by
    rw [hg]
    exact hasFDerivAt_fiberDerivative R hR
  have hD := ((hDL.comp 0 f.hasFDerivAt).const_smul q.2.2).add
    ((hDR.comp 0 g.hasFDerivAt).const_smul (1-q.2.2))
  rw [hAL,hBR,← add_smul,show q.2.2+(1-q.2.2) = 1 by ring,one_smul] at hD
  have hRead : (fun x : E ↦ compactChordSplice L R eL eR (q,x)) =
      fun x ↦ q.2.2 • L (q.1,f x)+(1-q.2.2) • R (q.2.1,g x) := rfl
  have hE := hasFDerivAt_fiberDerivative (compactChordSplice L R eL eR) hAt
  rw [hRead] at hE
  exact hE.unique hD

/-- When both end charts are centred, their actual splice is centred
for each value of the blending parameter. -/
theorem compactChordSplice_zero_of_centred (L : X × E → E) (R : Y × E → E)
    (eL eR : E ≃L[ℝ] E) {q : Feature} (hL : L (q.1,0) = 0) (hR : R (q.2.1,0) = 0) :
    compactChordSplice L R eL eR (q,0) = 0 := by
  simp only [compactChordSplice,compactChordSpliceLeft,compactChordSpliceRight,
    map_zero,hL,hR,smul_zero,add_zero]

end JainFirst.Floer.V4
