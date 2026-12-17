module

public import JainFirst.Native.StripAnalysis.StripMatrixGaugeIndex
public import JainFirst.Native.StripAnalysis.StripDiagonalAngleGauge
public import JainFirst.Native.StripAnalysis.StripBoundaryPairSign
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes

/-!
# Actual strip index for a smooth unitary boundary curve with diagonal ends

The lower edge is a fixed real plane. The upper curve can mix all complex
coordinates in the interior. A compactly supported matrix gauge takes the
actual completed operator to the finite scalar diagonal problem.
-/

public noncomputable section

open Complex Function Matrix Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Elementwise

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

local notation "Vec" n => (Fin n → ℂ)
local notation "Mat" n => Matrix (Fin n) (Fin n) ℂ
local notation "U" n => Matrix.unitaryGroup (Fin n) ℂ
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The genuine real plane in the finite complex product. -/
abbrev stripRealProduct (n : ℕ) : Submodule ℝ (Vec n) :=
  Submodule.pi univ (fun _ ↦ scalarStripRealLine)

/-- The fixed lower product plane and the actual moving upper matrix image. -/
def stripMatrixUpperPlanes {n : ℕ} (A : ℝ → Mat n) (b : Bool) (s : ℝ) :
    Submodule ℝ (Vec n) :=
  if b then (stripRealProduct n).map (stripMatrixOperator (A s)).toLinearMap else stripRealProduct n

private theorem stripRealProduct_map_diagonalAngle {n : ℕ} (q : Fin n → ℝ →ᵇ ℝ) (s : ℝ) :
    (stripRealProduct n).map (stripMatrixOperator
      (diagonal fun i ↦ scalarStripAngleVector (q i s))).toLinearMap =
      scalarStripDiagonalPlanes q true s := by
  classical
  have hTop (v : Vec n) : v ∈ scalarStripDiagonalPlanes q true s ↔
      ∀ i, v i ∈ Submodule.span ℝ {scalarStripAngleVector (q i s)} := by
    simp only [stripPiPlanes, Submodule.mem_pi, mem_univ, scalarStripAngledPlanes_true, true_implies]
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    apply (hTop _).mpr
    intro i
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_pi.mp hw i (mem_univ i))
    change ((stripMatrixOperator (diagonal fun j ↦ scalarStripAngleVector (q j s))) w) i ∈ _
    rw [stripMatrixOperator_apply, Matrix.mulVec_diagonal]
    exact Submodule.mem_span_singleton.mpr ⟨a, by simp [← ha, Complex.real_smul, mul_comm]⟩
  · intro h
    choose a ha using fun i ↦ Submodule.mem_span_singleton.mp ((hTop v).mp h i)
    let w : Vec n := fun i ↦ (a i : ℂ)
    refine ⟨w, Submodule.mem_pi.mpr fun i _ ↦ mem_scalarStripRealLine.mpr (Complex.ofReal_im _), ?_⟩
    change stripMatrixOperator (diagonal fun i ↦ scalarStripAngleVector (q i s)) w = v
    rw [stripMatrixOperator_apply]
    funext i
    rw [Matrix.mulVec_diagonal]
    exact (by simpa only [w, Complex.real_smul, mul_comm] using ha i)

private theorem scalarStripGap_add_fullTurns {δ θ : ℝ} (h : ∀ k : ℤ, δ < |scalarStripModeRate k + θ|)
    (m k : ℤ) : δ < |scalarStripModeRate k + (θ + m * (2 * Real.pi))| := by
  convert h (k + 2 * m) using 2
  unfold scalarStripModeRate
  push_cast
  ring

/-- On the literal growing weighted product completion, a mixed upper unitary curve
has the diagonal-model index. The original end angles suffice for its parity. -/
theorem fredholm_index_stripMatrixUpperPlanes_of_weight_gap
    {n : ℕ} (A : ℝ → U (n + 1)) (hA : ContDiff ℝ ∞ (fun s ↦ (A s : Mat (n + 1))))
    (l r : Fin (n + 1) → ℝ) {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ)
    (hL : ∀ s ≤ -R, A s = unitaryTorusHom _ (fun i ↦ Circle.exp (-l i)))
    (hU : ∀ s ≥ R, A s = unitaryTorusHom _ (fun i ↦ Circle.exp (-r i)))
    (hLeftGap : ∀ (i : Fin (n + 1)) (k : ℤ), δ < |scalarStripModeRate k + l i|)
    (hRightGap : ∀ (i : Fin (n + 1)) (k : ℤ), δ < |scalarStripModeRate k + r i|) :
    let D := stripConstantPrincipal scalarStripDiagonalPrincipal δ (stripMatrixUpperPlanes fun s ↦ (A s : Mat (n + 1))) 4
    D.IsFredholm ∧ (∃ m k : Fin (n + 1) → ℤ,
      D.index = ∑ i, (⌊-(l i + m i * (2 * Real.pi)) / Real.pi⌋ -
        ⌊-(r i + k i * (2 * Real.pi)) / Real.pi⌋)) ∧
      (Even D.index ↔ 0 < (∏ i, Real.sin (l i)) * (∏ i, Real.sin (r i))) := by
  classical
  obtain ⟨a, q, m, k, ha, hInv, hq, hEdge, hEnd, hLeft, hRight⟩ :=
    exists_smooth_stripGauge_diagonalAngles A hA l r hR hL hU
  let l' (i : Fin (n + 1)) := l i + m i * (2 * Real.pi)
  let r' (i : Fin (n + 1)) := r i + k i * (2 * Real.pi)
  let P := stripMatrixUpperPlanes fun s ↦ (A s : Mat (n + 1))
  let Q := scalarStripDiagonalPlanes q
  have hMaps (b : Bool) (s : ℝ) :
      (P b s).map (stripMatrixOperator (a (s, if b then 1 else 0))).toLinearMap = Q b s := by
    cases b
    · change (stripRealProduct (n + 1)).map (stripMatrixOperator (a (s, 0))).toLinearMap =
        stripRealProduct (n + 1)
      rw [(hEdge s).1, stripMatrixOperator_one]
      exact Submodule.map_id _
    · change ((stripRealProduct (n + 1)).map (stripMatrixOperator (A s)).toLinearMap).map
        (stripMatrixOperator (a (s, 1))).toLinearMap = Q true s
      rw [← Submodule.map_comp, ← ContinuousLinearMap.toLinearMap_comp, ← stripMatrixOperator_mul,
        (hEdge s).2]
      exact stripRealProduct_map_diagonalAngle q s
  obtain ⟨hFred, hI, hParity⟩ := fredholm_index_scalarStripDiagonal_of_weight_gap
    q hq l' r' hR.le hδ (fun i s hs ↦ hLeft s hs i) (fun i s hs ↦ hRight s hs i)
    (fun i j ↦ scalarStripGap_add_fullTurns (hLeftGap i) (m i) j)
    (fun i j ↦ scalarStripGap_add_fullTurns (hRightGap i) (k i) j)
  obtain ⟨hD, hIndex⟩ := (fredholm_index_stripConstantPrincipal_of_plateau_matrixGauge P Q δ hδ
    a ha hInv hEnd hMaps).2 hFred
  refine ⟨hD, ⟨m, k, hIndex.trans hI⟩, ?_⟩
  rw [hIndex, hParity]
  simp only [l', r', Real.sin_add_int_mul_two_pi]

end JainFirst.Native.StripAnalysis

