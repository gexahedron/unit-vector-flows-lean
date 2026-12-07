module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryOriginalPhaseTest
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseSlicedAlgebra
public import JainFirst.StripGluingNewton
import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Quantitative inversion and Newton correction on the original
two-test zero-phase slice. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Module Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 PhaseObservations
open JainFirst.Native.StripAnalysis JainFirst.StripGluing
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 100000

local notation "Point" => (ℝ × ℝ)
local instance phaseSliceNewtonFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Phase
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
local notation "Dom" => (StripW1p δ planes 4)
local notation "Target" => (StripLp (E := E) 4)

/-- Two original compact interior tests on the literal glued source.
Rescaling cancels the long-neck amplitude of the original weight. The
trace field is not projected, and both arguments read the physical
displacement in its actual original aligned frame. -/
@[expose] def cylindricalPhysicalPhase
    (L R : InteriorPhaseTest E) (hδ : 0 ≤ δ) (ℓ : ℝ)
    (eL eR : E ≃L[ℝ] E) : Dom →L[ℝ] Point :=
  (Real.exp (δ*|ℓ|) • L.sourceFunctional hδ ℓ eL).prod
    (Real.exp (δ*|ℓ|) • R.sourceFunctional hδ (-ℓ) eR)

/-- A uniform norm bound for the actual phase product at every neck and
on every retained original trace field. -/
theorem exists_uniform_cylindricalPhysicalPhase_bound
    (L R : InteriorPhaseTest E) (hδ : 0 ≤ δ) (eL eR : E ≃L[ℝ] E) :
    ∃ C > (0 : ℝ), ∀ ℓ (planes : Bool → ℝ → Submodule ℝ E),
      ‖cylindricalPhysicalPhase (planes := planes) L R hδ ℓ eL eR‖ ≤ C := by
  obtain ⟨A,hA,hL⟩ := L.exists_uniform_neckScaled_source_bound δ hδ eL
  obtain ⟨B,hB,hR⟩ := R.exists_uniform_neckScaled_source_bound δ hδ eR
  refine ⟨max A B,hA.trans_le (le_max_left _ _),fun ℓ planes ↦ ?_⟩
  rw [cylindricalPhysicalPhase,ContinuousLinearMap.opNorm_prod]
  exact max_le_max (hL ℓ planes) (by simpa only [abs_neg] using hR (-ℓ) planes)

/-- Apply the generic quantitative phase inverse to the same actual
weighted cylindrical source. The cutting fields and no-extra-kernel
bound are hypotheses of this final finite-dimensional assembly, not
asserted merely from the existence of two independent tests. -/
theorem exists_cylindricalPhysicalPhase_rightInverse
    (L R : InteriorPhaseTest E) (hδ : 0 ≤ δ) (ℓ : ℝ) (eL eR : E ≃L[ℝ] E)
    (D : Dom →L[ℝ] Target) (Q : Target →L[ℝ] Dom) (U : Point →L[ℝ] Dom)
    (hQ : D.comp Q = ContinuousLinearMap.id ℝ Target)
    (hFinite : FiniteDimensional ℝ D.ker) (hDim : Module.finrank ℝ D.ker ≤ 2)
    (hSmall : let Λ := cylindricalPhysicalPhase (planes := planes) L R hδ ℓ eL eR
      ‖Λ.comp U - ContinuousLinearMap.id ℝ Point‖ + ‖Λ‖ * (‖Q‖ * ‖D.comp U‖) ≤ 1/2) :
    let Λ := cylindricalPhysicalPhase (planes := planes) L R hδ ℓ eL eR
    ∃ Sq : Target →L[ℝ] Dom, D.comp Sq = ContinuousLinearMap.id ℝ Target ∧
      Sq.range = Λ.ker ∧ InjOn D (Λ.ker : Set Dom) ∧ (D.prod Λ).IsInvertible ∧
      Module.finrank ℝ D.ker = 2 ∧
      ‖Sq‖ ≤ (1+(2*(‖U‖+‖Q‖*‖D.comp U‖))*‖Λ‖)*‖Q‖ :=
  exists_quantitative_physicalSliceInverse D Q _ U hQ hFinite hDim hSmall

/-- Newton solves the actual original section on the physical zero-phase
subspace. Uniqueness is now in the physical slice, not merely an unnamed
right-inverse range. It still does not imply the reverse gluing collar. -/
theorem exists_cylindrical_zero_on_physicalSlice [CompleteSpace E]
    (L R : InteriorPhaseTest E) (hδ : 0 ≤ δ) (ℓ : ℝ) (eL eR : E ≃L[ℝ] E)
    (f : Dom → Target) (D : Dom →L[ℝ] Target) (Sq : Target →L[ℝ] Dom)
    (hSq : D.comp Sq = ContinuousLinearMap.id ℝ Target)
    (hSlice : Sq.range = (cylindricalPhysicalPhase (planes := planes) L R hδ ℓ eL eR).ker)
    {r C M : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C) (hM : 0 ≤ M) (hNorm : ‖Sq‖ ≤ M)
    (hQ : ∀ x ∈ closedBall (0 : Dom) r, ∀ y ∈ closedBall (0 : Dom) r,
      ‖remainder f D x-remainder f D y‖ ≤ C*(‖x‖+‖y‖)*‖x-y‖)
    (hSmall : 4*M*C*r ≤ 1) (hDefect : M*‖f 0‖ ≤ r/2) :
    let Λ := cylindricalPhysicalPhase (planes := planes) L R hδ ℓ eL eR
    ∃ x ∈ closedBall (0 : Dom) r, Λ x = 0 ∧ f x = 0 ∧ ‖x‖ ≤ 2*M*‖f 0‖ ∧
      (∀ y ∈ closedBall (0 : Dom) r, Λ y = 0 → f y = 0 → y = x) ∧
      Tendsto (fun n : ℕ ↦ (picardMap f D Sq)^[n] 0) atTop (𝓝 x) := by
  let : CompleteSpace Dom := Submodule.topologicalClosure.completeSpace _
  obtain ⟨x,hx,hxSlice,hxZero,hxNorm,hUniq,hLimit⟩ := exists_unique_zero_in_slice f D Sq
    hM hC hr hSq hNorm hQ hSmall hDefect
  rw [hSlice] at hxSlice hUniq
  exact ⟨x,hx,hxSlice,hxZero,hxNorm,fun y hy hySlice ↦ hUniq y hy hySlice,hLimit⟩

/-- The actual two phases and patched translation columns yield one
uniform right-inverse bound on the physical zero-phase complement for
all sufficiently long necks. The same choice of exact centre derivative
occurs in both the right inverse and the kernel-cut bound. -/
theorem exists_eventually_cylindricalPhysicalSliceInverse
    (P : ℝ → Bool → ℝ → Submodule ℝ E)
    (L R : InteriorPhaseTest E) (hδ : 0 ≤ δ) (eL eR : E ≃L[ℝ] E)
    (D : ∀ ℓ : ℝ, StripW1p δ (P ℓ) 4 →L[ℝ] Target)
    (B V : ℝ) (hB : 0 < B) (hV : 0 ≤ V)
    (hApprox : ∀ ε > (0 : ℝ), ∀ᶠ ℓ in atTop,
      let W := StripW1p δ (P ℓ) 4
      let Λ := cylindricalPhysicalPhase (planes := P ℓ) L R hδ ℓ eL eR
      ∃ (Q : Target →L[ℝ] W) (U : Point →L[ℝ] W),
        (D ℓ).comp Q = ContinuousLinearMap.id ℝ Target ∧ ‖Q‖ ≤ B ∧ ‖U‖ ≤ V ∧
        FiniteDimensional ℝ (D ℓ).ker ∧ Module.finrank ℝ (D ℓ).ker ≤ 2 ∧
        ‖Λ.comp U - ContinuousLinearMap.id ℝ Point‖ ≤ ε ∧ ‖(D ℓ).comp U‖ ≤ ε) :
    ∃ B' > (0 : ℝ), ∀ᶠ ℓ in atTop,
      let W := StripW1p δ (P ℓ) 4
      let Λ := cylindricalPhysicalPhase (planes := P ℓ) L R hδ ℓ eL eR
      ∃ Q : Target →L[ℝ] W, (D ℓ).comp Q = ContinuousLinearMap.id ℝ Target ∧
        Q.range = Λ.ker ∧ InjOn (D ℓ) (Λ.ker : Set W) ∧ ((D ℓ).prod Λ).IsInvertible ∧
        Module.finrank ℝ (D ℓ).ker = 2 ∧ ‖Q‖ ≤ B' := by
  obtain ⟨A,hA,hAB⟩ := exists_uniform_cylindricalPhysicalPhase_bound L R hδ eL eR
  let ε := 1/(2*(1+A*B))
  let B' := (1+2*(V+B*ε)*A)*B
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hB' : 0 < B' := by dsimp [B']; positivity
  refine ⟨B',hB',?_⟩
  filter_upwards [hApprox ε hε] with ℓ hℓ
  let Λ := cylindricalPhysicalPhase (planes := P ℓ) L R hδ ℓ eL eR
  obtain ⟨Q,U,hQ,hQn,hUn,hFinite,hDim,hPhase,hResidual⟩ := hℓ
  have hLn : ‖Λ‖ ≤ A := hAB ℓ (P ℓ)
  have hSmall : ‖Λ.comp U - ContinuousLinearMap.id ℝ Point‖ + ‖Λ‖*(‖Q‖*‖(D ℓ).comp U‖) ≤ 1/2 := by
    calc
      _ ≤ ε + A*(B*ε) :=
        add_le_add hPhase (mul_le_mul hLn (mul_le_mul hQn hResidual (norm_nonneg _) hB.le)
          (mul_nonneg (norm_nonneg Q) (norm_nonneg ((D ℓ).comp U))) hA.le)
      _ = 1/2 := by
        dsimp only [ε]
        have hDen : 1 + A*B ≠ 0 := (by positivity : 0 < 1 + A*B).ne'
        field_simp [hDen]
  obtain ⟨Sq,hSq,hRange,hInjective,hInv,hDim',hNorm⟩ :=
    exists_cylindricalPhysicalPhase_rightInverse L R hδ ℓ eL eR (D ℓ) Q U hQ hFinite hDim hSmall
  refine ⟨Sq,hSq,hRange,hInjective,hInv,hDim',hNorm.trans ?_⟩
  have hDU : ‖Q‖*‖(D ℓ).comp U‖ ≤ B*ε :=
    mul_le_mul hQn hResidual (norm_nonneg ((D ℓ).comp U)) hB.le
  have hNU : (1+2*(‖U‖+‖Q‖*‖(D ℓ).comp U‖)*‖Λ‖) ≤ (1+2*(V+B*ε)*A) :=
    add_le_add_right (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hUn hDU) (by norm_num))
      hLn (norm_nonneg Λ) (mul_nonneg (by norm_num) (add_nonneg hV (mul_nonneg hB.le hε.le)))) 1
  have hUpper : 0 ≤ 1+2*(V+B*ε)*A := by positivity
  exact mul_le_mul hNU hQn (norm_nonneg Q) hUpper

end Phase

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_uniform_cylindricalPhysicalPhase_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_uniform_cylindricalPhysicalPhase_bound

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindricalPhysicalPhase_rightInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindricalPhysicalPhase_rightInverse

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindrical_zero_on_physicalSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindrical_zero_on_physicalSlice

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_eventually_cylindricalPhysicalSliceInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_eventually_cylindricalPhysicalSliceInverse
