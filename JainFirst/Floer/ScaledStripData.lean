module

public import JainFirst.Pairwise.ScalarHalfChartConvergence

/-! Scaling an arbitrary smooth strip Hamiltonian while retaining its actual
time-dependent compatible structure. Scalar convergence supplies both native
boundary chart-convergence conditions. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped Manifold ContDiff OnePoint

namespace JainFirst.Floer

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {form : SmoothTwoForm I M}

namespace StripData

/-- Multiply only the Hamiltonian. The compatible structure keeps its full
time dependence and is independent of the scalar. -/
def scaleHamiltonian (D : StripData form) (ε : ℝ) : StripData form where
  hamiltonian := ⟨fun p ↦ ε * D.hamiltonian p,
    contMDiff_const.mul D.hamiltonian.contMDiff⟩
  complexStructure := D.complexStructure
  tame := D.tame
  invariant := D.invariant

@[simp] theorem scaleHamiltonian_hamiltonian (D : StripData form) (ε t : ℝ) (x : M) :
    (D.scaleHamiltonian ε).hamiltonian (t, x) = ε * D.hamiltonian (t, x) := rfl

@[simp] theorem scaleHamiltonian_structure (D : StripData form) (ε : ℝ) :
    (D.scaleHamiltonian ε).complexStructure = D.complexStructure := rfl

/-- At scale zero the entire Hamiltonian, including all real times, vanishes. -/
@[simp] theorem scaleHamiltonian_zero_hamiltonian (D : StripData form) (t : ℝ) (x : M) :
    (D.scaleHamiltonian 0).hamiltonian (t, x) = 0 := by
  simp only [scaleHamiltonian_hamiltonian, zero_mul]

/-- The native Hamiltonian field scales with the same scalar. -/
theorem scaleHamiltonian_vectorField (D : StripData form) (ε t : ℝ) (x : M) :
    form.hamiltonianVectorField (fun y ↦ (D.scaleHamiltonian ε).hamiltonian (t, y)) x =
      ε • form.hamiltonianVectorField (fun y ↦ D.hamiltonian (t, y)) x := by
  change form.hamiltonianVectorField (ε • fun y ↦ D.hamiltonian (t, y)) x = _
  rw [SmoothTwoForm.hamiltonianVectorField_const_smul]

/-- Freezing the native time family has exactly its original tangent action. -/
theorem freezeSmooth_endomorphism (D : StripData form) (t : ℝ) (x : M) :
    (D.complexStructure.freezeSmooth t).toEndomorphism x =
      D.complexStructure.tangentEndomorphism (t, x) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
  exact D.complexStructure.freeze_apply t x v

/-- Tameness of each frozen structure is already part of the native datum. -/
theorem freezeSmooth_tames (D : StripData form) (t : ℝ) :
    form.Tames (D.complexStructure.freezeSmooth t) := by
  apply SmoothTwoForm.tames_iff.mpr
  intro x v hv
  change 0 < form.eval₂ x v ((D.complexStructure.freezeSmooth t).toEndomorphism x v)
  rw [freezeSmooth_endomorphism]
  exact D.tame t x v hv

open JainFirst.Unconditional.Extraction.SmallEnergy

/-- Both boundary readings keep the same time-dependent structure at every
Hamiltonian scale. -/
theorem scaleHamiltonian_lowerJ (D : StripData form) (ε : OnePoint ℕ → ℝ) :
    stripLowerJ (fun p ↦ D.scaleHamiltonian (ε p)) =
      fun _ ↦ stripLowerJ (fun _ ↦ D) ∞ := by
  funext p
  rw [stripLowerJ_eq, stripLowerJ_eq]
  rfl

theorem scaleHamiltonian_upperJ (D : StripData form) (ε : OnePoint ℕ → ℝ) :
    stripUpperJ (fun p ↦ D.scaleHamiltonian (ε p)) =
      fun _ ↦ stripUpperJ (fun _ ↦ D) ∞ := by
  funext p
  rw [stripUpperJ_eq, stripUpperJ_eq]
  rfl

theorem scaleHamiltonian_lowerKt (D : StripData form) (ε : OnePoint ℕ → ℝ) :
    stripLowerKt (fun p ↦ D.scaleHamiltonian (ε p)) =
      fun p ↦ ε p • stripLowerKt (fun _ ↦ D) ∞ := rfl

/-- The upper half-turn contributes its original minus sign, which commutes
with the Hamiltonian scaling. -/
theorem scaleHamiltonian_upperKt (D : StripData form) (ε : OnePoint ℕ → ℝ) :
    stripUpperKt (fun p ↦ D.scaleHamiltonian (ε p)) =
      fun p ↦ ε p • stripUpperKt (fun _ ↦ D) ∞ := by
  funext p z x
  change -1 * (ε p * D.hamiltonian ((stripTop + (-1 : ℝ) • z).2, x)) =
    ε p * (-1 * D.hamiltonian ((stripTop + (-1 : ℝ) • z).2, x))
  ring

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- No extra chart-convergence witness is needed for a fixed native datum
whose Hamiltonian is scaled by a convergent real sequence. -/
theorem scaleHamiltonian_lower_chartConverge (D : StripData form)
    (hω : form.IsNondegenerate) {ε : OnePoint ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ ↦ ε n) atTop (𝓝 (ε ∞)))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    HalfChartDataConvergeWithin form
      (stripLowerJ (fun p ↦ D.scaleHamiltonian (ε p))) stripZero
      (stripLowerKt (fun p ↦ D.scaleHamiltonian (ε p))) U := by
  rw [scaleHamiltonian_lowerJ, scaleHamiltonian_lowerKt]
  have h := halfChartDataConvergeWithin_scalar hε hU
    (contDiffOn_stripLowerJ (fun _ ↦ D) ∞)
    (contDiffOn_stripZero hω ∞)
    (contDiffOn_stripLowerKt hω (fun _ ↦ D) ∞)
  have hz : (fun p ↦ ε p • (stripZero ∞ : ℝ × ℝ → M → ℝ)) = stripZero := by
    funext p z x
    exact mul_zero _
  rw [hz] at h
  exact h

theorem scaleHamiltonian_upper_chartConverge (D : StripData form)
    (hω : form.IsNondegenerate) {ε : OnePoint ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ ↦ ε n) atTop (𝓝 (ε ∞)))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    HalfChartDataConvergeWithin form
      (stripUpperJ (fun p ↦ D.scaleHamiltonian (ε p))) stripZero
      (stripUpperKt (fun p ↦ D.scaleHamiltonian (ε p))) U := by
  rw [scaleHamiltonian_upperJ, scaleHamiltonian_upperKt]
  have h := halfChartDataConvergeWithin_scalar hε hU
    (contDiffOn_stripUpperJ (fun _ ↦ D) ∞)
    (contDiffOn_stripZero hω ∞)
    (contDiffOn_stripUpperKt hω (fun _ ↦ D) ∞)
  have hz : (fun p ↦ ε p • (stripZero ∞ : ℝ × ℝ → M → ℝ)) = stripZero := by
    funext p z x
    exact mul_zero _
  rw [hz] at h
  exact h

end StripData
end JainFirst.Floer
