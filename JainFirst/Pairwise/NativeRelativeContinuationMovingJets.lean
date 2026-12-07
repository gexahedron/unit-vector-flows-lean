module

public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelative
public import JainFirst.Pairwise.NativeRelativeContinuationJets
import Mathlib.Tactic.Linarith

/-!
# Smooth broken faces of the actual translated relative homotopy

Both independently supplied selected members are the limits on their own
translated windows. Every local Hamiltonian derivative converges uniformly
on compact coordinate sets. Local neighbourhood equality is established
before derivatives are taken, using the exact native error formula.
The relative parameter is fixed; no selected member is changed at the face.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)
local notation "Λ" => HilbertParameters

variable {E H M X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {form : SmoothTwoForm I M} {A : StripData form} {O K : Set M}

omit [NormedSpace ℝ X] in
/-- A common neck puts a compact local readout strictly inside the source
slab, with room for a neighbourhood at each point. -/
private theorem translated_source_germs
    (φ : X → R2 × M) {C : Set X} (hC : IsCompact C)
    (hφ : ∀ w ∈ C, ContinuousAt φ w) :
    ∀ᶠ T : ℝ in atTop, 1 ≤ T ∧ ∀ w ∈ C,
      ∀ᶠ v in 𝓝 w, (φ v).1.1 ∈ Icc (1 - T) T := by
  have hc : ContinuousOn (fun w ↦ (φ w).1.1) C :=
    fun w hw ↦ ((hφ w hw).fst.fst).continuousWithinAt
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hc
  filter_upwards [eventually_ge_atTop (max 1 (B + 2))] with T hT
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hTB : B + 2 ≤ T := (le_max_right _ _).trans hT
  refine ⟨hT1, fun w hw ↦ ?_⟩
  have hb : |(φ w).1.1| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB w hw
  have hl := (abs_le.mp hb).1
  have hr := (abs_le.mp hb).2
  have hm : (φ w).1.1 ∈ Ioo (1 - T) T := ⟨by linarith, by linarith⟩
  exact (((hφ w hw).fst.fst).eventually (isOpen_Ioo.mem_nhds hm)).mono
    (fun _ hv ↦ ⟨hv.1.le, hv.2.le⟩)

variable
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : Λ)

/-- The actual left broken face is the original selected member in every
local C^n seminorm on each compact coordinate set. -/
theorem translatedData_left_uniform_jets
    (c : Λ × Λ) (φ : X → R2 × M) {C : Set X} (hC : IsCompact C)
    (hφ : ∀ w ∈ C, ContMDiffAt 𝓘(ℝ, X) ((S).prod I) ∞ φ w) (n : ℕ) :
    ∀ ε > (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∀ w ∈ C,
      ‖iteratedFDeriv ℝ n
        (fun v ↦ (translatedData Kplus Kminus bplus bminus T c).hamiltonian
            (((φ v).1.1 - T, (φ v).1.2), (φ v).2) -
          (Kplus.data bplus).hamiltonian (φ v)) w‖ < ε := by
  intro ε hε
  let F : ℝ → ContinuationData form := fun _ ↦ Kplus.data bplus
  have hsmall := relativeData_uniform_iteratedFDeriv_difference Kplus
    F c.1 φ hC hφ n ε hε
  have hgerms := translated_source_germs φ hC (fun w hw ↦ (hφ w hw).continuousAt)
  filter_upwards [hsmall, hgerms] with T hsmallT hgermsT
  intro w hw
  have heq :
      (fun v ↦ (translatedData Kplus Kminus bplus bminus T c).hamiltonian
          (((φ v).1.1 - T, (φ v).1.2), (φ v).2) -
        (Kplus.data bplus).hamiltonian (φ v))
        =ᶠ[𝓝 w]
      (fun v ↦ (relativeData Kplus F T c.1).hamiltonian (φ v) -
        (F T).hamiltonian (φ v)) := by
    filter_upwards [hgermsT.2 w hw] with v hv
    have hr : (φ v).1.1 ≤ 2 * T := by
      linarith [hgermsT.1, hv.2]
    rw [translatedData_left_error Kplus Kminus bplus bminus c
      hgermsT.1 hr (φ v).1.2 (φ v).2]
    have h := relativeData_hamiltonian Kplus F T c.1 (φ v).1 (φ v).2
    rw [h]
    ring
  rw [(heq.iteratedFDeriv ℝ n).eq_of_nhds]
  exact hsmallT w hw

/-- The actual right broken face is the original selected member in every
local C^n seminorm on each compact coordinate set. -/
theorem translatedData_right_uniform_jets
    (c : Λ × Λ) (φ : X → R2 × M) {C : Set X} (hC : IsCompact C)
    (hφ : ∀ w ∈ C, ContMDiffAt 𝓘(ℝ, X) ((S).prod I) ∞ φ w) (n : ℕ) :
    ∀ ε > (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∀ w ∈ C,
      ‖iteratedFDeriv ℝ n
        (fun v ↦ (translatedData Kplus Kminus bplus bminus T c).hamiltonian
            (((φ v).1.1 + T, (φ v).1.2), (φ v).2) -
          (Kminus.data bminus).hamiltonian (φ v)) w‖ < ε := by
  intro ε hε
  let F : ℝ → ContinuationData form := fun _ ↦ Kminus.data bminus
  have hsmall := relativeData_uniform_iteratedFDeriv_difference Kminus
    F c.2 φ hC hφ n ε hε
  have hgerms := translated_source_germs φ hC (fun w hw ↦ (hφ w hw).continuousAt)
  filter_upwards [hsmall, hgerms] with T hsmallT hgermsT
  intro w hw
  have heq :
      (fun v ↦ (translatedData Kplus Kminus bplus bminus T c).hamiltonian
          (((φ v).1.1 + T, (φ v).1.2), (φ v).2) -
        (Kminus.data bminus).hamiltonian (φ v))
        =ᶠ[𝓝 w]
      (fun v ↦ (relativeData Kminus F T c.2).hamiltonian (φ v) -
        (F T).hamiltonian (φ v)) := by
    filter_upwards [hgermsT.2 w hw] with v hv
    have hr : 1 ≤ (φ v).1.1 + 2 * T := by
      linarith [hgermsT.1, hv.1]
    rw [translatedData_right_error Kplus Kminus bplus bminus c
      hgermsT.1 hr (φ v).1.2 (φ v).2]
    have h := relativeData_hamiltonian Kminus F T c.2 (φ v).1 (φ v).2
    rw [h]
    ring
  rw [(heq.iteratedFDeriv ℝ n).eq_of_nhds]
  exact hsmallT w hw

end JainFirst.Pairwise.NativeRelativeContinuationMoving
