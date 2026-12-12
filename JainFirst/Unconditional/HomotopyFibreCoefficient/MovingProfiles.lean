module

public import JainFirst.Unconditional.HomotopyFibreCoefficient.Profiles
public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelative
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReadout
import Mathlib.Tactic.Linarith

/-!
# The original translated Hamiltonians and boundary shear

Apply the bounded representative to all translated transition arguments,
including the original reference clock. The rescaled parameter appears
only in this local identity.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.HomotopyFibreCoefficient

open JainFirst.Floer JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Λ" => HilbertParameters

variable {T s S z d σ : ℝ}

theorem Represents.plus (h : Represents T s S z) (hd : d ∈ Icc (-1 : ℝ) 1)
    (hσ : σ ∈ Icc (-1 : ℝ) 1) : SameProfile (s+d+(T+σ)) (z+d+(S+σ)) := by
  rw [show s+d+(T+σ) = s+T+(d+σ) by linarith,show z+d+(S+σ) = z+S+(d+σ) by linarith]
  exact h.2.2.2.1.shift ⟨by linarith [hd.1,hσ.1],by linarith [hd.2,hσ.2]⟩

theorem Represents.minus (h : Represents T s S z) (hd : d ∈ Icc (-1 : ℝ) 1)
    (hσ : σ ∈ Icc (-1 : ℝ) 1) : SameProfile (s+d-(T+σ)) (z+d-(S+σ)) := by
  rw [show s+d-(T+σ) = s-T+(d-σ) by linarith,show z+d-(S+σ) = z-S+(d-σ) by linarith]
  exact h.2.2.2.2.shift ⟨by linarith [hd.1,hσ.2],by linarith [hd.2,hσ.1]⟩

theorem Represents.moving_clock (h : Represents T s S z) (hd : d ∈ Icc (-1 : ℝ) 1)
    (hσ : σ ∈ Icc (-1 : ℝ) 1) (f : Bool) (t : ℝ) :
    relativeFiniteClock f T (T+σ,(s+d,t)) = relativeFiniteClock f S (S+σ,(z+d,t)) := by
  have ha := (h.plus hd hσ).transition
  have hb := (h.minus hd hσ).transition
  have hc := (h.plus hd (σ := 0) ⟨by norm_num,by norm_num⟩).transition
  have he := (h.minus hd (σ := 0) ⟨by norm_num,by norm_num⟩).transition
  simp only [add_zero] at hc he
  simp only [relativeFiniteClock, compactClock_stripParameter, clock_apply, ha,hb,hc,he]

theorem Represents.shifted_parameter (h : Represents T s S z) (hσ : σ ∈ Icc (-1 : ℝ) 1)
    (b c : HilbertParameters) :
    shiftedParameter b (T+σ) c = shiftedParameter b (S+σ) (Real.exp (S-T) • c) := by
  rw [shiftedParameter,shiftedParameter,h.scale hσ,mul_smul]

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {O K : Set M}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : HilbertParameters)

theorem SameProfile.perturbation {a b : ℝ} (h : SameProfile a b)
    (c : HilbertParameters) (t : ℝ) (x : M) :
    Kplus.perturbation c ((a,t),x) = Kplus.perturbation c ((b,t),x) := by
  rcases h with h | h | h
  · rw [h]
  · rw [perturbation_zero_negative Kplus c h.1,perturbation_zero_negative Kplus c h.2]
  · rw [perturbation_zero_positive Kplus c h.1,perturbation_zero_positive Kplus c h.2]

theorem Represents.moving_hamiltonian (h : Represents T s S z)
    (hd : d ∈ Icc (-1 : ℝ) 1) (hσ : σ ∈ Icc (-1 : ℝ) 1)
    (c : HilbertParameters × HilbertParameters) (t : ℝ) (x : M) :
    (translatedData Kplus Kminus bplus bminus (T+σ) c).hamiltonian ((s+d,t),x) =
      (translatedData Kplus Kminus bplus bminus (S+σ)
        (Real.exp (S-T) • c)).hamiltonian ((z+d,t),x) := by
  have hg : gate (T+σ) = gate (S+σ) :=
    (h.2.1.shift (d := σ) ⟨by linarith [hσ.1],by linarith [hσ.2]⟩).transition
  simp only [translatedData,data_hamiltonian,Prod.smul_fst,Prod.smul_snd,
    h.shifted_parameter hσ,hg,(h.plus hd hσ).perturbation Kplus,
    (h.minus hd hσ).perturbation Kminus]

end JainFirst.Unconditional.HomotopyFibreCoefficient
