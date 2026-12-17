module

public import JainFirst.Pairwise.TrineSpatialPrescribedEndFactors
public import JainFirst.Pairwise.TrineSpatialCappedPhase
import all JainFirst.Pairwise.TrineSpatialCappedPhase
import all JainFirst.Native.StripAnalysis.StripUnitaryPairNormalization
import all JainFirst.Native.StripAnalysis.StripDeterminantPhaseIndex
import all JainFirst.Native.StripAnalysis.StripRelativeFrameMaslov

/-!
# The full strip integer with prescribed endpoint angles

The endpoint angles in this construction are fixed in advance. Orientation
changes in the actual endpoint frames produce integral half-turns. Shifting
the real phase by the left half-turn sum gives a cap using the prescribed
angles, and the loop degree absorbs the exact modal-count correction.
-/

public noncomputable section

open Complex Function Matrix Matrix.UnitaryGroup Set TauCeti
open scoped BigOperators ContDiff ENNReal Matrix.Norms.Elementwise unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Native.StripAnalysis Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "U₃" => Matrix.unitaryGroup (Fin 3) ℂ
local notation "O₃" => Matrix.unitaryGroup (Fin 3) ℝ
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "MatR" => Matrix (Fin 3) (Fin 3) ℝ
local instance trineCoherentPhaseFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The exact endpoint and determinant data with a prescribed angle
family. The phase is normalized to those angles, while the actual real
frame orientations are retained by the coordinate half-turns. -/
def TrineCoherentBoundaryPhaseIndexRealization
    (A : Bool → ℝ → U₃) (W : Bool → Bool → U₃)
    (q : Bool → Fin 3 → ℝ) (r : ℝ) (index : ℤ) : Prop :=
  ∃ (L K : Bool → O₃) (m : Bool → Fin 3 → ℤ) (θ : ℝ → ℝ)
    (n : ℤ) (Γ : Path (1 : Circle) 1),
    (∀ d, (L d : MatR).det = 1) ∧
    (∀ d, (K d : MatR).det = 1) ∧
    (∀ d, (W false d)⁻¹ * W true d = stripOrthogonalComplexification (L d) *
      unitaryTorusHom _ (fun i ↦ Circle.exp (-(q d i + Real.pi * (m d i : ℝ)))) *
        stripOrthogonalComplexification (K d)) ∧
    ContDiff ℝ ∞ θ ∧
    (∀ s, Circle.exp (-2 * θ s) = detCircle ((A false s)⁻¹ * A true s) ^ 2) ∧
    (∀ s ≤ -r, θ s = ∑ i, q false i) ∧
    (∀ s ≥ r, θ s = (∑ i, q true i) + (n : ℝ) * Real.pi) ∧
    (∀ t, Γ t =
      Circle.exp (-2 * trineBoundaryEndpointPhase q r (stripFrameTime r t)) *
        detCircle (A false (stripFrameTime r t)) ^ 2 *
          (detCircle (A true (stripFrameTime r t)) ^ 2)⁻¹) ∧
    Circle.degree Γ = n ∧
    index = (∑ i, (⌊-q false i / Real.pi⌋ - ⌊-q true i / Real.pi⌋)) + Circle.degree Γ

/-- The analytic full index uses the prescribed endpoint angles after
absorbing the actual coordinate half-turns into the determinant degree.
No index-degree equality or normalized phase is assumed. -/
theorem trineCoherentBoundaryPhaseIndexRealization_of_halfTurns
    (A : Bool → ℝ → U₃)
    (hA : ∀ b, ContDiff ℝ ∞ (fun s ↦ (A b s : Mat)))
    (W : Bool → Bool → U₃) (q : Bool → Fin 3 → ℝ)
    (L K : Bool → O₃) (m : Bool → Fin 3 → ℤ)
    (hL : ∀ d, (L d : MatR).det = 1) (hK : ∀ d, (K d : MatR).det = 1)
    (hFactor : ∀ d, (W false d)⁻¹ * W true d = stripOrthogonalComplexification (L d) *
      unitaryTorusHom _ (fun i ↦ Circle.exp (-(q d i + Real.pi * (m d i : ℝ)))) *
        stripOrthogonalComplexification (K d))
    {R ε δ : ℝ} (hδ : 0 ≤ δ) (hδε : δ < ε)
    (hTail : ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → A b s = W b d)
    (hInv : ∀ (d : Bool) (η : ℝ), |η| < ε →
      (stripUnitaryPairOperator (fun b _ ↦ W b d) η).IsInvertible)
    (hFred : (stripUnitaryPairOperator A δ).IsFredholm) :
    TrineCoherentBoundaryPhaseIndexRealization A W q (max R 1)
      (stripUnitaryPairOperator A δ).index := by
  let q' (d : Bool) (i : Fin 3) := q d i + Real.pi * (m d i : ℝ)
  obtain ⟨N, hN, hNTail, _, hIndexN, hDet, hGap⟩ :=
    exists_stripUnitaryPair_diagonal_normalization A hA W L K q' hL hK hFactor
      hδ hTail hFred
  let r := max R 1
  have hr : 0 < r := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_right R 1)
  obtain ⟨θ, k, hθ, hPhase, hLeft, hRight⟩ :=
    exists_normalized_stripDeterminantPhase N hN (q' false) (q' true) r
      (hNTail false) (hNTail true)
  obtain ⟨_, hIndex⟩ := fredholm_index_stripMatrixUpperPlanes_of_determinant_phase
    N hN (q' false) (q' true) hr hδ (hNTail false) (hNTail true)
      (hGap ε hδε hInv false) (hGap ε hδε hInv true) θ hθ hPhase k hLeft hRight
  have hSquared (s : ℝ) :
      Circle.exp (-2 * θ s) = detCircle ((A false s)⁻¹ * A true s) ^ 2 := by
    calc
      Circle.exp (-2 * θ s) = Circle.exp (-θ s) ^ 2 := by
        rw [pow_two, ← Circle.exp_add]
        congr 1
        ring
      _ = detCircle (N s) ^ 2 := by rw [hPhase]
      _ = _ := hDet s
  let n : ℤ := 2 * k + (∑ i, m true i) - ∑ i, m false i
  let θ₀ (s : ℝ) := θ s - Real.pi * ((∑ i, m false i : ℤ) : ℝ)
  have hθ₀ : ContDiff ℝ ∞ θ₀ := hθ.sub contDiff_const
  have hSquared₀ (s : ℝ) :
      Circle.exp (-2 * θ₀ s) = detCircle ((A false s)⁻¹ * A true s) ^ 2 := by
    rw [show -2 * θ₀ s = -2 * θ s + ((∑ i, m false i : ℤ) : ℝ) * (2 * Real.pi) by
      dsimp only [θ₀]
      ring, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    exact hSquared s
  have hLeft₀ (s : ℝ) (hs : s ≤ -r) : θ₀ s = ∑ i, q false i := by
    dsimp only [θ₀]
    rw [hLeft s hs]
    simp only [q', Finset.sum_add_distrib, ← Finset.mul_sum, Int.cast_sum]
    ring
  have hRight₀ (s : ℝ) (hs : r ≤ s) :
      θ₀ s = (∑ i, q true i) + (n : ℝ) * Real.pi := by
    dsimp only [θ₀]
    rw [hRight s hs]
    simp only [q', n, Finset.sum_add_distrib, ← Finset.mul_sum]
    push_cast
    ring
  let ψ (s : ℝ) := 2 * (θ₀ s - trineBoundaryEndpointPhase q r s)
  have hψ : Continuous ψ :=
    continuous_const.mul (hθ₀.continuous.sub (contDiff_trineBoundaryEndpointPhase q r).continuous)
  have hψL : ψ (-r) = 0 := by
    rw [show ψ (-r) = 2 * (θ₀ (-r) - trineBoundaryEndpointPhase q r (-r)) from rfl,
      hLeft₀ (-r) le_rfl, trineBoundaryEndpointPhase_left q hr le_rfl, sub_self, mul_zero]
  have hψR : ψ r = (n : ℝ) * (2 * Real.pi) := by
    rw [show ψ r = 2 * (θ₀ r - trineBoundaryEndpointPhase q r r) from rfl,
      hRight₀ r le_rfl, trineBoundaryEndpointPhase_right q hr le_rfl]
    ring
  let Γ : Path (1 : Circle) 1 :=
    { toFun := fun t ↦ Circle.exp (ψ (stripFrameTime r t))
      continuous_toFun := Circle.exp.continuous.comp (hψ.comp (continuous_stripFrameTime r))
      source' := by rw [stripFrameTime_zero, hψL, Circle.exp_zero]
      target' := by rw [stripFrameTime_one, hψR, Circle.exp_int_mul_two_pi] }
  have hDegree : Circle.degree Γ = n := by
    apply Circle.degree_eq_of_sub_eq Γ
      (θ := fun t ↦ ψ (stripFrameTime r t)) (hψ.comp (continuous_stripFrameTime r))
    · intro t
      rfl
    · rw [stripFrameTime_one, stripFrameTime_zero, hψR, hψL, sub_zero]
  refine ⟨L, K, m, θ₀, n, Γ, hL, hK, hFactor, hθ₀, hSquared₀,
    hLeft₀, hRight₀, ?_, hDegree, ?_⟩
  · intro t
    let s := stripFrameTime r t
    change Circle.exp (ψ s) = _
    have hInverse : Circle.exp (2 * θ₀ s) =
        (detCircle ((A false s)⁻¹ * A true s) ^ 2)⁻¹ := by
      rw [← hSquared₀, ← Circle.exp_neg]
      congr 1
      ring
    rw [show ψ s = 2 * θ₀ s + (-2 * trineBoundaryEndpointPhase q r s) by
      dsimp only [ψ]
      ring, Circle.exp_add, hInverse]
    simp only [map_mul, map_inv, mul_pow, inv_pow, _root_.mul_inv_rev, inv_inv]
    simp only [s, r, mul_comm, mul_assoc]
  · rw [hDegree]
    have hActual := hIndexN.symm.trans hIndex
    change (stripUnitaryPairOperator A δ).index =
      (∑ i, (⌊-(q false i + Real.pi * (m false i : ℝ)) / Real.pi⌋ -
        ⌊-(q true i + Real.pi * (m true i : ℝ)) / Real.pi⌋)) + 2 * k at hActual
    rw [trineSpatial_modalCount_halfTurns] at hActual
    calc
      (stripUnitaryPairOperator A δ).index =
          ((∑ i, (⌊-q false i / Real.pi⌋ - ⌊-q true i / Real.pi⌋)) -
            (∑ i, m false i) + ∑ i, m true i) + 2 * k := hActual
      _ = _ := by dsimp only [n]; ring

/-- Fixed reference frames and angles suffice for every actual pair of
boundary frames spanning the same endpoint planes. The prescribed angles
remain unchanged in the full index formula and the physical capped loop. -/
theorem trineCoherentBoundaryPhaseIndexRealization_of_prescribedEnds
    (A : Bool → ℝ → U₃)
    (hA : ∀ b, ContDiff ℝ ∞ (fun s ↦ (A b s : Mat)))
    (W Z : Bool → Bool → U₃) (L K : Bool → O₃) (q : Bool → Fin 3 → ℝ)
    (hPlanes : ∀ b d, (Z b d : Mat).realImage = (W b d : Mat).realImage)
    (hFactor : ∀ d, (Z false d)⁻¹ * Z true d = stripOrthogonalComplexification (L d) *
      unitaryTorusHom _ (fun i ↦ Circle.exp (-q d i)) * stripOrthogonalComplexification (K d))
    {R ε δ : ℝ} (hδ : 0 ≤ δ) (hδε : δ < ε)
    (hTail : ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → A b s = W b d)
    (hInv : ∀ (d : Bool) (η : ℝ), |η| < ε →
      (stripUnitaryPairOperator (fun b _ ↦ W b d) η).IsInvertible)
    (hFred : (stripUnitaryPairOperator A δ).IsFredholm) :
    TrineCoherentBoundaryPhaseIndexRealization A W q (max R 1)
      (stripUnitaryPairOperator A δ).index := by
  classical
  choose L' K' m hL' hK' hFactor' using fun d ↦
    exists_trineSpatial_prescribedEnd_factors (Z false d) (Z true d) (W false d) (W true d)
      (hPlanes false d) (hPlanes true d) (L d) (K d) (q d) (hFactor d)
  exact trineCoherentBoundaryPhaseIndexRealization_of_halfTurns A hA W q L' K' m
    hL' hK' hFactor' hδ hδε hTail hInv hFred

end JainFirst.Pairwise.TrineAmbient
