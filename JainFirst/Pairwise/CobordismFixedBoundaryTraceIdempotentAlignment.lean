module

public import JainFirst.Pairwise.CobordismFixedBoundaryTraceIdempotentDecay
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Real end alignment from exact trace idempotents

No choice of orthogonal or complex frame is needed to straighten the
real trace plane on an end. The same-fibre two-idempotent intertwiner
is close to the identity with the original first-jet rate and carries
the entire exact native trace range onto the true limiting range.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Endo" => (V →L[ℝ] V)
local notation "𝟙" => ContinuousLinearMap.id ℝ V

/-- The same real-fibre intertwiner between two genuine idempotent
ranges, with its exactly known defect from the identity. -/
def cobordismFixedBoundary_traceAlignment (P Q : Endo) : Endo :=
  𝟙 + (((2 : ℝ) • Q) - 𝟙).comp (P - Q)

/-- The two-projector relation is pointwise exact in the native original
fibre; it is not merely an agreement of ranks. -/
theorem cobordismFixedBoundary_traceAlignment_intertwines
    (P Q : Endo) (hP : ∀ v, P (P v) = P v) (hQ : ∀ v, Q (Q v) = Q v) (v : V) :
    cobordismFixedBoundary_traceAlignment P Q (P v) = Q (cobordismFixedBoundary_traceAlignment P Q v) := by
  simp only [cobordismFixedBoundary_traceAlignment, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, sub_apply, map_add, map_sub, hP, hQ, two_smul]
  abel

/-- At every point covered by the near-identity estimate the two exact
idempotent ranges are carried onto one another by the actual inverse. -/
theorem cobordismFixedBoundary_traceAlignment_mapsRanges
    (P Q : Endo) (hP : ∀ v, P (P v) = P v) (hQ : ∀ v, Q (Q v) = Q v)
    (hInv : (cobordismFixedBoundary_traceAlignment P Q).IsInvertible) :
    MapsTo (cobordismFixedBoundary_traceAlignment P Q) P.range Q.range ∧
      MapsTo (cobordismFixedBoundary_traceAlignment P Q).inverse Q.range P.range := by
  let A := cobordismFixedBoundary_traceAlignment P Q
  have hI (v : V) : A (P v) = Q (A v) := cobordismFixedBoundary_traceAlignment_intertwines P Q hP hQ v
  constructor
  · rintro _ ⟨v, rfl⟩
    exact ⟨A v, (hI v).symm⟩
  · rintro _ ⟨v, rfl⟩
    have hFix : P (A.inverse (Q v)) = A.inverse (Q v) := by
      apply hInv.injective
      rw [hI, hInv.self_apply_inverse, hQ]
    exact ⟨A.inverse (Q v), hFix⟩

/-- Both the real alignment defect and its actual first derivative retain
an exact quantitative projector estimate in the original operator norm. -/
theorem cobordismFixedBoundary_traceAlignment_jetBound
    (P : ℝ → Endo) (Q : Endo) (hP : ContDiff ℝ 1 P) (s : ℝ) :
    ‖cobordismFixedBoundary_traceAlignment (P s) Q - 𝟙‖ +
      ‖deriv (fun x ↦ cobordismFixedBoundary_traceAlignment (P x) Q) s‖ ≤
      ‖((2 : ℝ) • Q) - 𝟙‖ * (‖P s - Q‖ + ‖deriv P s‖) := by
  let A := ((2 : ℝ) • Q) - 𝟙
  let e : Endo →L[ℝ] Endo := ContinuousLinearMap.compL ℝ V V V A
  have he (v : Endo) : e v = A.comp v := rfl
  have hD (v : ℝ) : cobordismFixedBoundary_traceAlignment (P v) Q = 𝟙 + e (P v - Q) := rfl
  have hEq : (fun x ↦ cobordismFixedBoundary_traceAlignment (P x) Q) =
      (fun x ↦ 𝟙 + e (P x - Q)) := funext hD
  have h := (e.hasFDerivAt.comp_hasDerivAt s ((hP.differentiable one_ne_zero s).hasDerivAt.sub_const Q)).const_add 𝟙
  have hDeri : deriv (fun x ↦ cobordismFixedBoundary_traceAlignment (P x) Q) s = A.comp (deriv P s) := by
    rw [hEq]
    simpa only [Function.comp_def, he] using h.deriv
  rw [hD s, hDeri, add_sub_cancel_left, he, mul_add]
  exact add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)

variable [CompleteSpace V]

/-- Smallness of the measured real alignment defect gives a genuine inverse
with no additional assumption on range angles. -/
theorem cobordismFixedBoundary_traceAlignment_invertible
    (P Q : Endo) (h : ‖((2 : ℝ) • Q) - 𝟙‖ * ‖P - Q‖ < 1) :
    (cobordismFixedBoundary_traceAlignment P Q).IsInvertible := by
  have hn : ‖cobordismFixedBoundary_traceAlignment P Q - 𝟙‖ < 1 := by
    rw [cobordismFixedBoundary_traceAlignment, add_sub_cancel_left]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt h
  apply ContinuousLinearMap.isInvertible_of_mul_norm_sub_lt (L := 𝟙) (C := 1)
    (fun x ↦ ⟨x, rfl⟩) (fun x ↦ by simp)
  simpa only [one_mul] using hn

end JainFirst.Pairwise
