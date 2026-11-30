module

public import JainFirst.NativeInterface.PolygonEuclideanJet
import all JainFirst.StripGluingWeak

/-! Reconstruct the original weighted slots from their physical weak jet. -/

public noncomputable section

namespace JainFirst.NativeInterface

open StripGluing.Sobolev

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {n : ℕ} {d : Domain n} {S : SobolevData}

/-- The two original cylindrical derivative directions, and the actual value,
are recovered from the physical Euclidean first jet with the original weight. -/
theorem weightedSlots_polygonEuclideanJetCoefficient (hS : S.Valid d)
    {w : ℂ} (hw : w ∈ d.surface) (q : V × V × V) :
    let j := polygonEuclideanJetCoefficient S w q
    S.weight w • (j.1, j.2 (S.first w), j.2 (S.second w)) = q := by
  have hInv := (S.sourceFrame_isInvertible hS hw).inverse_apply_self
  have h₁ : (S.sourceFrame w).inverse (S.first w) = (1, 0) := by
    rw [← hInv (1, 0)]
    simp
  have h₂ : (S.sourceFrame w).inverse (S.second w) = (0, 1) := by
    rw [← hInv (0, 1)]
    simp
  have hb : S.weight w ≠ 0 := (hS.2.2.2.2.2 w hw).1.ne'
  simp only [polygonEuclideanJetCoefficient_apply, Prod.smul_fst, Prod.smul_snd, smul_apply,
    ContinuousLinearMap.comp_apply, h₁, h₂, jetDerivativeL_apply,
    one_smul, zero_smul, add_zero, zero_add]
  change S.weight w • ((S.weight w)⁻¹ • q) = q
  rw [smul_smul, mul_inv_cancel₀ hb, one_smul]

end JainFirst.NativeInterface
