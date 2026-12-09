module

public import JainFirst.NativeInterface.V2.Analysis
public import JainFirst.PolygonFredholmExcision

/-! Index contribution of the actual finite marked-point directions. -/

public noncomputable section

open Module TauCeti
open scoped BigOperators

namespace JainFirst.NativeInterface.V2

variable {W F : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Restricting an actual full derivative to its map variables leaves exactly the
`n-2` marked-point directions in the index difference. -/
theorem polygonIndexRealization_of_fixed_fredholm {n : ℕ} (hn : 2 ≤ n)
    (A : W × (Fin (n - 2) → ℝ) →L[ℝ] F)
    (hFixed : (A.comp (ContinuousLinearMap.inl ℝ W (Fin (n - 2) → ℝ))).IsFredholm) :
    PolygonIndexRealization hn (A.comp (ContinuousLinearMap.inl ℝ W (Fin (n - 2) → ℝ))) A A.index := by
  let fixed := A.comp (ContinuousLinearMap.inl ℝ W (Fin (n - 2) → ℝ))
  let marked := A.comp (ContinuousLinearMap.inr ℝ W (Fin (n - 2) → ℝ))
  have hSplit : fixed.coprod marked = A := by
    apply ContinuousLinearMap.ext
    rintro ⟨v, t⟩
    change A (v, 0) + A (0, t) = A (v, t)
    rw [← map_add]
    simp
  obtain ⟨hFull, hIndex⟩ := PolygonFredholm.fredholm_index_with_parameters fixed marked hFixed
  rw [hSplit, Module.finrank_fin_fun] at hIndex
  rw [hSplit] at hFull
  refine ⟨hFixed, hFull, hIndex.trans ?_, rfl⟩
  rw [Nat.cast_sub hn]
  ring

/-- The native full polygon parity is equivalent to the fixed-domain parity.
The arity correction comes from the retained conformal variables. -/
theorem polygonIndex_mod_two_iff_fixed {n : ℕ} (hn : 2 ≤ n)
    (A : W × (Fin (n - 2) → ℝ) →L[ℝ] F)
    (hFixed : (A.comp (ContinuousLinearMap.inl ℝ W (Fin (n - 2) → ℝ))).IsFredholm)
    (input : Fin n → ZMod 2) (output : ZMod 2) :
    (A.index : ZMod 2) = (∑ i, input i) - output + n ↔
      ((A.comp (ContinuousLinearMap.inl ℝ W (Fin (n - 2) → ℝ))).index : ZMod 2) =
        (∑ i, input i) - output := by
  rw [(polygonIndexRealization_of_fixed_fredholm hn A hFixed).2.2.1]
  push_cast
  have hTwo : (2 : ZMod 2) = 0 := by decide
  rw [hTwo, sub_zero, add_left_inj]

end JainFirst.NativeInterface.V2

