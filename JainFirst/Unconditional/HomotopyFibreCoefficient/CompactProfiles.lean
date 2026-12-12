module

public import JainFirst.Unconditional.HomotopyFibreCoefficient.CompactBlend
import Mathlib.Tactic.Linarith

/-!
# Bounded representatives of the selected compact equations

The forward and reverse continuation data retain their fixed parameters.
Only the relative perturbation has the exponentially decaying factor.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.HomotopyFibreCoefficient

open JainFirst.Pairwise JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.NativeInterface.V2 JainFirst.Unconditional.ContinuationData
  NativeRelativeContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => ℝ × ℝ
local notation "Λ" => HilbertParameters

variable {Edge : Type} [Fintype Edge]
  {A B : StripData (sphereProductForm (Dart Edge))}
  (Qf : CompactContinuationFamily (E := Edge) A B)
  (Qr : CompactContinuationFamily (E := Edge) B A)
  (bf br : HilbertParameters)

variable {T s S z σ : ℝ}

/-- The representative agrees in both translated windows and the
untranslated switch. It also covers the entire short-neck contraction. -/
theorem Represents.compact_base (h : Represents T s S z)
    (hσ : σ ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    AgreesAt ((selectedCompactRoundTrip Qf Qr bf br).data (T+σ))
      ((selectedCompactRoundTrip Qf Qr bf br).data (S+σ)) (s,t) (z,t) := by
  have hn := h.2.1.shift (d := σ) ⟨by linarith [hσ.1],by linarith [hσ.2]⟩
  have hs : SameProfile s z := by
    simpa only [add_zero] using h.2.2.1.shift (d := 0) ⟨by norm_num,by norm_num⟩
  have hp := h.2.2.2.1.shift (d := σ) ⟨by linarith [hσ.1],by linarith [hσ.2]⟩
  have hm := h.2.2.2.2.shift (d := -σ) ⟨by linarith [hσ.2],by linarith [hσ.1]⟩
  unfold selectedCompactRoundTrip compactRoundTrip
  refine SameProfile.blend _ _ _ _ hn ?_ ?_
  · refine (SmoothFamily.constant_agrees _ _ _).trans (AgreesAt.trans ?_
      (SmoothFamily.constant_agrees _ _ _).symm)
    exact ⟨fun _ ↦ rfl,fun x ↦ (ofStripData_structure A (s,t) x).trans
      (ofStripData_structure A (z,t) x).symm⟩
  unfold compactSplice
  refine SameProfile.blend _ _ _ _ hs ?_ ?_
  · refine (SmoothFamily.translated_agrees _ _ _ _).trans (AgreesAt.trans ?_
      (SmoothFamily.translated_agrees _ _ _ _).symm)
    have h' : SameProfile (s + 1 * (T+σ)) (z + 1 * (S+σ)) := by
      rwa [one_mul,one_mul,← add_assoc,← add_assoc]
    exact h'.member Qf.family bf t
  · refine (SmoothFamily.translated_agrees _ _ _ _).trans (AgreesAt.trans ?_
      (SmoothFamily.translated_agrees _ _ _ _).symm)
    have h' : SameProfile (s + -1 * (T+σ)) (z + -1 * (S+σ)) := by
      rw [show s + -1 * (T+σ) = s-T + -σ by linarith,
        show z + -1 * (S+σ) = z-S + -σ by linarith]
      exact hm
    exact h'.member Qr.family br t

/-- Equality of the actual relative Hamiltonians as functions on the
target, and of the full complex structures. -/
theorem Represents.compact_data (h : Represents T s S z)
    (hσ : σ ∈ Icc (-1 : ℝ) 1) (c : HilbertParameters) (t : ℝ) :
    AgreesAt (selectedCompactRelativeData Qf Qr bf br (T+σ) c)
      (selectedCompactRelativeData Qf Qr bf br (S+σ) (Real.exp (S-T) • c)) (s,t) (z,t) := by
  have hb := h.compact_base Qf Qr bf br hσ t
  have hs : SameProfile s z := by
    simpa only [add_zero] using h.2.2.1.shift (d := 0) ⟨by norm_num,by norm_num⟩
  refine ⟨?_,hb.2⟩
  intro x
  rw [selectedCompactRelativeData,selectedCompactRelativeData,relativeData_hamiltonian,
    relativeData_hamiltonian,hb.1 x,h.scale hσ,Qf.family.perturbation_smul,
    hs.direction Qf.family c t x,mul_assoc]

end JainFirst.Unconditional.HomotopyFibreCoefficient
