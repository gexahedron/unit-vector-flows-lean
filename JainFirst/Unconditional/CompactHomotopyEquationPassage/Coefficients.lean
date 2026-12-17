module

public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Gradient

/-!
# Exact readings of coefficient limits

On every compact source region the varying coefficients eventually agree
with one smooth family, up to a convergent translation. This is a local
identity, including the Hamiltonian as a function on the entire target.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage

open ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationChordEnds ContinuationHomotopySmallEnergy Pairwise.NativeRelativeContinuation
  ContinuationCentralEquationPassage Floer StripCompactness ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)

/-- Actual coefficients in the source coordinates translated by b. -/
def translated (D : ContinuationData form) (b : ℝ) : ContinuationData form :=
  (sourceShiftSmoothFamily (SmoothFamily.constant D) b).data 0

theorem shifted_agrees (F : SmoothFamily form) (b a : ℝ) (z : R2) :
    AgreesAt ((sourceShiftSmoothFamily F b).data a) (F.data a) z (z+(b,0)) := by
  rw [show z+(b,0) = (z.1+b,z.2) by ext <;> simp]
  exact sourceShiftSmoothFamily_agrees F b a z

theorem translated_agrees (D : ContinuationData form) (b : ℝ) (z : R2) :
    AgreesAt (translated D b) D z (z+(b,0)) :=
  (shifted_agrees (SmoothFamily.constant D) b 0 z).trans (SmoothFamily.constant_agrees D 0 _)

theorem translated_zero (D : ContinuationData form) : translated D 0 = D := by
  apply data_eq_of_agreesAt
  intro z
  simpa only [Prod.mk_zero_zero,add_zero] using translated_agrees D 0 z

/-- An exact smooth parameter reading on expanding compact sets with
a specified limiting equation. -/
def CoefficientLimit (D : ℕ → ContinuationData form) (s : ℕ → ℝ)
    (D' : ContinuationData form) : Prop :=
  ∃ (F : SmoothFamily form) (a b : ℕ → ℝ) (α β : ℝ),
    Tendsto a atTop (𝓝 α) ∧ Tendsto b atTop (𝓝 β) ∧
    (∀ A : Set R2, IsCompact A → ∀ᶠ n in atTop, ∀ z ∈ A,
      AgreesAt (D n) (F.data (a n)) (z+(s n,0)) (z+(b n,0))) ∧
    ∀ z : R2, AgreesAt D' (F.data α) z (z+(β,0))

theorem CoefficientLimit.subseq {D : ℕ → ContinuationData form} {s : ℕ → ℝ}
    {D' : ContinuationData form} (h : CoefficientLimit D s D')
    {σ : ℕ → ℕ} (hσ : StrictMono σ) : CoefficientLimit (D ∘ σ) (s ∘ σ) D' := by
  obtain ⟨F,a,b,α,β,ha,hb,hF,h'⟩ := h
  exact ⟨F,a ∘ σ,b ∘ σ,α,β,ha.comp hσ.tendsto_atTop,hb.comp hσ.tendsto_atTop,
    fun A hA ↦ hσ.tendsto_atTop.eventually (hF A hA),h'⟩

theorem coefficient_limit_constant {D : ℕ → ContinuationData form} {s b : ℕ → ℝ}
    (D' : ContinuationData form) {β : ℝ} (hb : Tendsto b atTop (𝓝 β))
    (h : ∀ A : Set R2, IsCompact A → ∀ᶠ n in atTop, ∀ z ∈ A,
      AgreesAt (D n) D' (z+(s n,0)) (z+(b n,0))) :
    CoefficientLimit D s (translated D' β) := by
  refine ⟨SmoothFamily.constant D',fun _ ↦ 0,b,0,β,tendsto_const_nhds,hb,?_,
    shifted_agrees _ _ _⟩
  intro A hA
  filter_upwards [h A hA] with n hn z hz
  exact (hn z hz).trans (SmoothFamily.constant_agrees D' 0 _).symm

end JainFirst.Unconditional.CompactHomotopyEquationPassage
