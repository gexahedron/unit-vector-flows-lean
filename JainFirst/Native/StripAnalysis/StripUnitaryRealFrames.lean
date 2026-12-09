module

public import JainFirst.Native.StripAnalysis.StripEuclideanProductCoordinates
public import JainFirst.Native.StripAnalysis.StripBoundaryFrameCompactification
public import JainFirst.Native.StripAnalysis.StripUnitaryBoundaryPairing

/-! The unitary boundary matrices give literal real frames that extend to the unchanged chord planes. -/

public noncomputable section

open Complex Filter Function Matrix Matrix.UnitaryGroup Set TauCeti WithLp
open scoped ContDiff Matrix.Norms.Elementwise Topology

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

local notation "H" n:max => (EuclideanSpace ℂ (Fin n))
local notation "Vec" n:max => ((Fin n → ℂ))
local notation "R" n:max => ((Fin n → ℝ))
local notation "Mat" n:max => (Matrix (Fin n) (Fin n) ℂ)
local notation "U" n:max => (Matrix.unitaryGroup (Fin n) ℂ)
local notation "tail" d:max => ((ite (d = true) (atTop : Filter ℝ) atBot))

/-- Read the real columns as an actual continuous linear frame in the Euclidean model. -/
@[expose] def stripMatrixRealFrame {n : ℕ} (M : Mat n) : R n →L[ℝ] H n :=
  (stripEuclideanProductEquiv n).symm.toContinuousLinearMap ∘L stripMatrixOperator M ∘L
    (ContinuousLinearMap.piMap fun _ : Fin n ↦ Complex.ofRealCLM)

theorem stripMatrixRealFrame_apply {n : ℕ} (M : Mat n) (v : R n) :
    stripMatrixRealFrame M v = toLp 2 (M *ᵥ fun i ↦ (v i : ℂ)) := by
  change (stripEuclideanProductEquiv n).symm (stripMatrixOperator M (fun i ↦ (v i : ℂ))) = _
  rw [stripMatrixOperator_apply]
  rfl

/-- Reading a coordinate vector gives the actual corresponding Euclidean column. -/
theorem stripMatrixRealFrame_single {n : ℕ} (M : U n) (i : Fin n) :
    stripMatrixRealFrame (M : Mat n) (Pi.single i 1) = stripUnitaryBoundaryColumn M i := by
  rw [stripMatrixRealFrame_apply, stripUnitaryBoundaryColumn]
  have h : (fun j ↦ (((Pi.single i 1 : R n) j : ℝ) : ℂ)) = Pi.single i (1 : ℂ) := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  rw [h]
  exact congrArg (toLp 2) (Matrix.mulVec_single_one (M : Mat n) i)

theorem stripMatrixRealFrame_range {n : ℕ} (M : Mat n) :
    (stripMatrixRealFrame M).range = M.realImage := by
  ext v
  rw [Matrix.mem_realImage_iff_exists_mulVec]
  exact exists_congr (fun x ↦ by change stripMatrixRealFrame M x = v ↔ _; rw [stripMatrixRealFrame_apply])

theorem stripMatrixRealFrame_injective {n : ℕ} (M : U n) :
    Injective (stripMatrixRealFrame (M : Mat n)) := by
  obtain ⟨A, hA⟩ := stripMatrixOperator_isInvertible (M : Mat n) (UnitaryGroup.det_isUnit M).ne_zero
  unfold stripMatrixRealFrame
  rw [← hA]
  exact (stripEuclideanProductEquiv n).symm.injective.comp (A.injective.comp
    (Function.Injective.piMap fun _ : Fin n ↦ Complex.ofReal_injective))

theorem contDiff_stripMatrixRealFrame {n : ℕ} {M : ℝ → Mat n} (hM : ContDiff ℝ ∞ M) :
    ContDiff ℝ ∞ (fun s ↦ stripMatrixRealFrame (M s)) :=
  contDiff_const.clm_comp ((stripMatrixOperator.contDiff.comp hM).clm_comp contDiff_const)

/-- A unitary frame of the frozen plane pulls back to one continuous actual moving
boundary frame, with the very same columns on each limiting chord. -/
theorem exists_compactified_stripUnitaryRealFrame_of_gauge {n : ℕ}
    (P : ℝ → Submodule ℝ (H n)) (Q : Bool → Submodule ℝ (H n))
    (A : ℝ → H n →L[ℝ] H n) (hA : ContDiff ℝ ∞ A) (hAi : ∀ s, (A s).IsInvertible)
    (hAt : ∀ d, Tendsto A (tail d) (𝓝 1))
    (U₁ : ℝ → U n) (hU : ContDiff ℝ ∞ (fun s ↦ (U₁ s : Mat n)))
    (hUQ : ∀ s, (U₁ s : Mat n).realImage = (P s).map (A s).toLinearMap)
    (W : Bool → U n) (hW : ∀ d, (W d : Mat n).realImage = Q d)
    (hTail : ∀ d, ∀ᶠ s in tail d, U₁ s = W d) :
    ∃ C : C(Floer.ChordInterval, R n →L[ℝ] H n),
      (∀ t, Injective (C t)) ∧ (∀ s, (C (Floer.stripParameter s)).range = P s) ∧
      C Floer.chordStart = stripMatrixRealFrame (W false : Mat n) ∧
      C Floer.chordFinish = stripMatrixRealFrame (W true : Mat n) := by
  let B := fun s ↦ stripMatrixRealFrame (U₁ s : Mat n)
  let E := fun d ↦ stripMatrixRealFrame (W d : Mat n)
  have hB (d : Bool) : Tendsto B (tail d) (𝓝 (E d)) :=
    tendsto_const_nhds.congr' ((hTail d).mono fun s hs ↦ by simp only [B, E, hs])
  obtain ⟨C, hCi, hCr, hL, hR, _, _⟩ := exists_compactified_stripBoundaryFrame_of_gauge
    P Q A hA hAi hAt B (contDiff_stripMatrixRealFrame hU).continuous
    (fun s ↦ stripMatrixRealFrame_injective (U₁ s))
    (fun s ↦ (stripMatrixRealFrame_range _).trans (hUQ s)) E
    (fun d ↦ stripMatrixRealFrame_injective (W d))
    (fun d ↦ (stripMatrixRealFrame_range _).trans (hW d)) hB
  exact ⟨C, hCi, hCr, hL, hR⟩

end JainFirst.Native.StripAnalysis


