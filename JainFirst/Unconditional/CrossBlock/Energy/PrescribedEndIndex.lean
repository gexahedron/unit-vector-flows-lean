module

public import JainFirst.Pairwise.TrineSpatialCappedPhaseClass
public import JainFirst.Native.StripAnalysis.StripUnitaryPairNormalization
public import JainFirst.Native.StripAnalysis.StripDeterminantPhaseIndex
public import JainFirst.Native.StripAnalysis.StripRelativeSquaredDeterminant
public import JainFirst.Native.StripAnalysis.StripRelativeUnitaryPairIndex
public import JainFirst.Native.StripAnalysis.StripCommonPlaneEndFactor
public import JainFirst.Native.StripAnalysis.StripOrientedUnitaryEnd
public import JainFirst.Native.StripAnalysis.StripEuclideanUniformGaugeFrameIndex
public import JainFirst.Native.StripAnalysis.StripUnfrozenBoundaryFrames
public import JainFirst.Native.StripAnalysis.StripCanonicalRelativeIndex
public import JainFirst.Native.StripAnalysis.StripPlateauCompactification
public import JainFirst.Native.StripAnalysis.StripEuclideanMovingBoundaryFrameIndex
public import Mathlib.Algebra.Order.Floor.Ring
import all JainFirst.Native.StripAnalysis.StripCommonPlaneEndFactor
import all JainFirst.Native.StripAnalysis.StripOrientedUnitaryEnd
import all JainFirst.Native.StripAnalysis.StripUnitaryPairNormalization
import all JainFirst.Native.StripAnalysis.StripDeterminantPhaseIndex
import all JainFirst.Native.StripAnalysis.StripRelativeFrameMaslov

/-!
# The full index of a Euclidean end model with prescribed endpoint angles

Dimension-`n + 1` form of the trine coherent capped-phase argument
(`trineCoherentBoundaryPhaseIndexRealization_of_prescribedEnds`,
`TrineSpatialHeightModelReadout.fredholm_coherentBoundaryAngle`). It uses only the generic strip analysis:
the freezing gauge `exists_stripEuclidean_movingBoundary_frame_index_with_uniformGauge`, the diagonal
normalization `exists_stripUnitaryPair_diagonal_normalization`, the determinant-phase index
`fredholm_index_stripMatrixUpperPlanes_of_determinant_phase`, and the unfreezing
`exists_unfrozen_stripBoundaryFrames`.

For an actual Euclidean end model and prescribed unitary end frames `Z` with fixed angles `q`, the index
is the endpoint modal count plus the angle change of the squared determinants of the actual unfrozen
compactified boundary frames, corrected by the prescribed angles. No index identity is assumed.
-/

@[expose] public noncomputable section

open Complex Filter Function Matrix Matrix.UnitaryGroup Set TauCeti
open scoped BigOperators ContDiff ENNReal Matrix.Norms.Elementwise unitInterval

namespace JainFirst.Unconditional.CrossBlock

open JainFirst.Floer JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block
open JainFirst.Pairwise.TrineThomChain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "O" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "MatR" n:max => Matrix (Fin n) (Fin n) ℝ
local notation "edge" b:max => (if b then (1 : I) else 0)
local instance prescribedEndIndexFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

/-! ### Prescribed end factors -/

/-- Changing the frames of fixed ordered endpoint planes preserves a prescribed angle family modulo
coordinate half-turns (dimension `n + 1` form of `exists_trineSpatial_prescribedEnd_factors`). -/
theorem exists_prescribedEnd_factors {n : ℕ}
    (Z₀ Z₁ W₀ W₁ : U (n + 1))
    (hLower : (Z₀ : Mat (n + 1)).realImage = (W₀ : Mat (n + 1)).realImage)
    (hUpper : (Z₁ : Mat (n + 1)).realImage = (W₁ : Mat (n + 1)).realImage)
    (L K : O (n + 1)) (q : Fin (n + 1) → ℝ)
    (hFactor : Z₀⁻¹ * Z₁ = stripOrthogonalComplexification L *
      unitaryTorusHom _ (fun i ↦ Circle.exp (-q i)) * stripOrthogonalComplexification K) :
    ∃ (L' K' : O (n + 1)) (m : Fin (n + 1) → ℤ),
      (L' : MatR (n + 1)).det = 1 ∧ (K' : MatR (n + 1)).det = 1 ∧
      W₀⁻¹ * W₁ = stripOrthogonalComplexification L' *
        unitaryTorusHom _ (fun i ↦ Circle.exp (-(q i + Real.pi * (m i : ℝ)))) *
          stripOrthogonalComplexification K' := by
  obtain ⟨C₀, hC₀⟩ := exists_stripOrthogonal_frameComparison Z₀ W₀ hLower
  obtain ⟨C₁, hC₁⟩ := exists_stripOrthogonal_frameComparison Z₁ W₁ hUpper
  let L₀ := C₀⁻¹ * L
  let K₀ := K * C₁
  obtain ⟨S, d, hS, hd, hLS, _⟩ := exists_stripOrthogonal_det_correction L₀
  obtain ⟨T, f, hT, hf, _, hTK⟩ := exists_stripOrthogonal_det_correction K₀
  obtain ⟨a, hSa, ha⟩ := stripOrthogonal_diagonalUnit n S d hS hd
  obtain ⟨b, hTb, hb⟩ := stripOrthogonal_diagonalUnit n T f hT hf
  have hab (i : Fin (n + 1)) : (a i * b i) * (a i * b i) = 1 := by
    rw [mul_mul_mul_comm, ha i, hb i, one_mul]
  choose m hm using fun i : Fin (n + 1) ↦ circle_eq_exp_neg_int_pi (a i * b i) (hab i)
  let D := unitaryTorusHom (Fin (n + 1)) (fun i ↦ Circle.exp (-q i))
  let D' := unitaryTorusHom (Fin (n + 1))
    (fun i ↦ Circle.exp (-(q i + Real.pi * (m i : ℝ))))
  have hD' : stripOrthogonalComplexification S * D * stripOrthogonalComplexification T = D' := by
    rw [hSa, hTb, ← map_mul, ← map_mul]
    apply congrArg (unitaryTorusHom (Fin (n + 1)))
    funext i
    change a i * Circle.exp (-q i) * b i = Circle.exp (-(q i + Real.pi * (m i : ℝ)))
    rw [neg_add, Circle.exp_add, hm i]
    ac_rfl
  have hSS : stripOrthogonalComplexification S * stripOrthogonalComplexification S = 1 := by
    rw [hSa, ← map_mul, ← map_one (unitaryTorusHom (Fin (n + 1)))]
    exact congrArg (unitaryTorusHom (Fin (n + 1))) (funext ha)
  have hTT : stripOrthogonalComplexification T * stripOrthogonalComplexification T = 1 := by
    rw [hTb, ← map_mul, ← map_one (unitaryTorusHom (Fin (n + 1)))]
    exact congrArg (unitaryTorusHom (Fin (n + 1))) (funext hb)
  have hOriginal : W₀⁻¹ * W₁ =
      stripOrthogonalComplexification L₀ * D * stripOrthogonalComplexification K₀ := by
    rw [hC₀, hC₁, _root_.mul_inv_rev]
    simp only [L₀, K₀, map_mul, map_inv, mul_assoc]
    rw [← mul_assoc Z₀⁻¹ Z₁, hFactor]
    simp only [D, mul_assoc]
  refine ⟨L₀ * S, T * K₀, m, hLS, hTK, ?_⟩
  change W₀⁻¹ * W₁ = stripOrthogonalComplexification (L₀ * S) * D' *
    stripOrthogonalComplexification (T * K₀)
  rw [hOriginal, ← hD']
  simp only [map_mul, mul_assoc]
  rw [← mul_assoc (stripOrthogonalComplexification S) (stripOrthogonalComplexification S),
    hSS, one_mul, ← mul_assoc (stripOrthogonalComplexification T) (stripOrthogonalComplexification T),
    hTT, one_mul]

/-- The scalar modal count records the exact integer half-turn change. -/
theorem prescribedEnd_floor_halfTurn (q : ℝ) (m : ℤ) :
    ⌊-(q + Real.pi * (m : ℝ)) / Real.pi⌋ = ⌊-q / Real.pi⌋ - m := by
  rw [show -(q + Real.pi * (m : ℝ)) / Real.pi = -q / Real.pi - (m : ℝ) by
    field_simp [Real.pi_ne_zero]
    ring, Int.floor_sub_intCast]

/-- Coordinate half-turns change the full endpoint modal difference by the difference of the two integer
sums. -/
theorem prescribedEnd_modalCount_halfTurns {k : ℕ}
    (q : Bool → Fin k → ℝ) (m : Bool → Fin k → ℤ) :
    (∑ i, (⌊-(q false i + Real.pi * (m false i : ℝ)) / Real.pi⌋ -
      ⌊-(q true i + Real.pi * (m true i : ℝ)) / Real.pi⌋)) =
    (∑ i, (⌊-q false i / Real.pi⌋ - ⌊-q true i / Real.pi⌋)) -
      (∑ i, m false i) + ∑ i, m true i := by
  simp_rw [prescribedEnd_floor_halfTurn]
  simp only [Finset.sum_sub_distrib]
  ring

/-! ### The capped determinant phase with prescribed endpoint angles -/

/-- The prescribed real interpolation between the total endpoint angles. -/
def prescribedEndpointPhase {k : ℕ} (q : Bool → Fin k → ℝ) (r s : ℝ) : ℝ :=
  (∑ i, q true i) + TauCeti.Floer.pregluingCutoff (s / r) *
    ((∑ i, q false i) - ∑ i, q true i)

theorem contDiff_prescribedEndpointPhase {k : ℕ} (q : Bool → Fin k → ℝ) (r : ℝ) :
    ContDiff ℝ ∞ (prescribedEndpointPhase q r) :=
  contDiff_const.add
    ((TauCeti.Floer.contDiff_pregluingCutoff.comp (contDiff_id.div_const r)).mul contDiff_const)

theorem prescribedEndpointPhase_left {k : ℕ} (q : Bool → Fin k → ℝ) {r : ℝ}
    (hr : 0 < r) {s : ℝ} (hs : s ≤ -r) :
    prescribedEndpointPhase q r s = ∑ i, q false i := by
  have h := TauCeti.Floer.pregluingCutoff_of_le_neg_one
    ((div_le_iff₀ hr).2 (by simpa using hs))
  simp only [prescribedEndpointPhase, h, one_mul]
  ring

theorem prescribedEndpointPhase_right {k : ℕ} (q : Bool → Fin k → ℝ) {r : ℝ}
    (hr : 0 < r) {s : ℝ} (hs : r ≤ s) :
    prescribedEndpointPhase q r s = ∑ i, q true i := by
  have h := TauCeti.Floer.pregluingCutoff_of_one_le ((one_le_div hr).2 hs)
  simp only [prescribedEndpointPhase, h, zero_mul, add_zero]

/-- The exact endpoint and determinant data with a prescribed angle family (dimension `n + 1` form of
`TrineCoherentBoundaryPhaseIndexRealization`). -/
def PrescribedPhaseIndexRealization {n : ℕ}
    (A : Bool → ℝ → U (n + 1)) (W : Bool → Bool → U (n + 1))
    (q : Bool → Fin (n + 1) → ℝ) (r : ℝ) (index : ℤ) : Prop :=
  ∃ (L K : Bool → O (n + 1)) (m : Bool → Fin (n + 1) → ℤ) (θ : ℝ → ℝ)
    (k : ℤ) (Γ : Path (1 : Circle) 1),
    (∀ d, (L d : MatR (n + 1)).det = 1) ∧
    (∀ d, (K d : MatR (n + 1)).det = 1) ∧
    (∀ d, (W false d)⁻¹ * W true d = stripOrthogonalComplexification (L d) *
      unitaryTorusHom _ (fun i ↦ Circle.exp (-(q d i + Real.pi * (m d i : ℝ)))) *
        stripOrthogonalComplexification (K d)) ∧
    ContDiff ℝ ∞ θ ∧
    (∀ s, Circle.exp (-2 * θ s) = detCircle ((A false s)⁻¹ * A true s) ^ 2) ∧
    (∀ s ≤ -r, θ s = ∑ i, q false i) ∧
    (∀ s ≥ r, θ s = (∑ i, q true i) + (k : ℝ) * Real.pi) ∧
    (∀ t, Γ t =
      Circle.exp (-2 * prescribedEndpointPhase q r (stripFrameTime r t)) *
        detCircle (A false (stripFrameTime r t)) ^ 2 *
          (detCircle (A true (stripFrameTime r t)) ^ 2)⁻¹) ∧
    Circle.degree Γ = k ∧
    index = (∑ i, (⌊-q false i / Real.pi⌋ - ⌊-q true i / Real.pi⌋)) + Circle.degree Γ

/-- The analytic full index uses the prescribed endpoint angles after absorbing the actual coordinate
half-turns into the determinant degree. No index-degree equality or normalized phase is assumed. -/
theorem prescribedPhaseIndexRealization_of_halfTurns {n : ℕ}
    (A : Bool → ℝ → U (n + 1))
    (hA : ∀ b, ContDiff ℝ ∞ (fun s ↦ (A b s : Mat (n + 1))))
    (W : Bool → Bool → U (n + 1)) (q : Bool → Fin (n + 1) → ℝ)
    (L K : Bool → O (n + 1)) (m : Bool → Fin (n + 1) → ℤ)
    (hL : ∀ d, (L d : MatR (n + 1)).det = 1) (hK : ∀ d, (K d : MatR (n + 1)).det = 1)
    (hFactor : ∀ d, (W false d)⁻¹ * W true d = stripOrthogonalComplexification (L d) *
      unitaryTorusHom _ (fun i ↦ Circle.exp (-(q d i + Real.pi * (m d i : ℝ)))) *
        stripOrthogonalComplexification (K d))
    {R ε δ : ℝ} (hδ : 0 ≤ δ) (hδε : δ < ε)
    (hTail : ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → A b s = W b d)
    (hInv : ∀ (d : Bool) (η : ℝ), |η| < ε →
      (stripUnitaryPairOperator (fun b _ ↦ W b d) η).IsInvertible)
    (hFred : (stripUnitaryPairOperator A δ).IsFredholm) :
    PrescribedPhaseIndexRealization A W q (max R 1) (stripUnitaryPairOperator A δ).index := by
  let q' (d : Bool) (i : Fin (n + 1)) := q d i + Real.pi * (m d i : ℝ)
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
  let k' : ℤ := 2 * k + (∑ i, m true i) - ∑ i, m false i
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
      θ₀ s = (∑ i, q true i) + (k' : ℝ) * Real.pi := by
    dsimp only [θ₀]
    rw [hRight s hs]
    simp only [q', k', Finset.sum_add_distrib, ← Finset.mul_sum]
    push_cast
    ring
  let ψ (s : ℝ) := 2 * (θ₀ s - prescribedEndpointPhase q r s)
  have hψ : Continuous ψ :=
    continuous_const.mul (hθ₀.continuous.sub (contDiff_prescribedEndpointPhase q r).continuous)
  have hψL : ψ (-r) = 0 := by
    rw [show ψ (-r) = 2 * (θ₀ (-r) - prescribedEndpointPhase q r (-r)) from rfl,
      hLeft₀ (-r) le_rfl, prescribedEndpointPhase_left q hr le_rfl, sub_self, mul_zero]
  have hψR : ψ r = (k' : ℝ) * (2 * Real.pi) := by
    rw [show ψ r = 2 * (θ₀ r - prescribedEndpointPhase q r r) from rfl,
      hRight₀ r le_rfl, prescribedEndpointPhase_right q hr le_rfl]
    ring
  let Γ : Path (1 : Circle) 1 :=
    { toFun := fun t ↦ Circle.exp (ψ (stripFrameTime r t))
      continuous_toFun := Circle.exp.continuous.comp (hψ.comp (continuous_stripFrameTime r))
      source' := by rw [stripFrameTime_zero, hψL, Circle.exp_zero]
      target' := by rw [stripFrameTime_one, hψR, Circle.exp_int_mul_two_pi] }
  have hDegree : Circle.degree Γ = k' := by
    apply Circle.degree_eq_of_sub_eq Γ
      (θ := fun t ↦ ψ (stripFrameTime r t)) (hψ.comp (continuous_stripFrameTime r))
    · intro t
      rfl
    · rw [stripFrameTime_one, stripFrameTime_zero, hψR, hψL, sub_zero]
  refine ⟨L, K, m, θ₀, k', Γ, hL, hK, hFactor, hθ₀, hSquared₀,
    hLeft₀, hRight₀, ?_, hDegree, ?_⟩
  · intro t
    let s := stripFrameTime r t
    change Circle.exp (ψ s) = _
    have hInverse : Circle.exp (2 * θ₀ s) =
        (detCircle ((A false s)⁻¹ * A true s) ^ 2)⁻¹ := by
      rw [← hSquared₀, ← Circle.exp_neg]
      congr 1
      ring
    rw [show ψ s = 2 * θ₀ s + (-2 * prescribedEndpointPhase q r s) by
      dsimp only [ψ]
      ring, Circle.exp_add, hInverse]
    simp only [map_mul, map_inv, mul_pow, inv_pow, _root_.mul_inv_rev, inv_inv]
    simp only [s, r, mul_comm, mul_assoc]
  · rw [hDegree]
    have hActual := hIndexN.symm.trans hIndex
    change (stripUnitaryPairOperator A δ).index =
      (∑ i, (⌊-(q false i + Real.pi * (m false i : ℝ)) / Real.pi⌋ -
        ⌊-(q true i + Real.pi * (m true i : ℝ)) / Real.pi⌋)) + 2 * k at hActual
    rw [prescribedEnd_modalCount_halfTurns] at hActual
    calc
      (stripUnitaryPairOperator A δ).index =
          ((∑ i, (⌊-q false i / Real.pi⌋ - ⌊-q true i / Real.pi⌋)) -
            (∑ i, m false i) + ∑ i, m true i) + 2 * k := hActual
      _ = _ := by dsimp only [k']; ring

/-- Fixed reference frames and angles suffice for every actual pair of boundary frames spanning the same
endpoint planes. -/
theorem prescribedPhaseIndexRealization_of_prescribedEnds {n : ℕ}
    (A : Bool → ℝ → U (n + 1))
    (hA : ∀ b, ContDiff ℝ ∞ (fun s ↦ (A b s : Mat (n + 1))))
    (W Z : Bool → Bool → U (n + 1)) (L K : Bool → O (n + 1)) (q : Bool → Fin (n + 1) → ℝ)
    (hPlanes : ∀ b d, (Z b d : Mat (n + 1)).realImage = (W b d : Mat (n + 1)).realImage)
    (hFactor : ∀ d, (Z false d)⁻¹ * Z true d = stripOrthogonalComplexification (L d) *
      unitaryTorusHom _ (fun i ↦ Circle.exp (-q d i)) * stripOrthogonalComplexification (K d))
    {R ε δ : ℝ} (hδ : 0 ≤ δ) (hδε : δ < ε)
    (hTail : ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → A b s = W b d)
    (hInv : ∀ (d : Bool) (η : ℝ), |η| < ε →
      (stripUnitaryPairOperator (fun b _ ↦ W b d) η).IsInvertible)
    (hFred : (stripUnitaryPairOperator A δ).IsFredholm) :
    PrescribedPhaseIndexRealization A W q (max R 1) (stripUnitaryPairOperator A δ).index := by
  classical
  choose L' K' m hL' hK' hFactor' using fun d ↦
    exists_prescribedEnd_factors (Z false d) (Z true d) (W false d) (W true d)
      (hPlanes false d) (hPlanes true d) (L d) (K d) (q d) (hFactor d)
  exact prescribedPhaseIndexRealization_of_halfTurns A hA W q L' K' m
    hL' hK' hFactor' hδ hδε hTail hInv hFred

/-! ### Compactified boundary angle -/

/-- The literal squared-determinant path of one compactified complex boundary frame. -/
def complexBoundaryPhasePath {m : ℕ} (F : I → H m ≃L[ℂ] H m)
    (hF : Continuous fun t ↦ (F t : H m →L[ℂ] H m)) :
    Path (complexFrameSquaredPhase (F 0)) (complexFrameSquaredPhase (F 1)) :=
  ⟨⟨fun t ↦ complexFrameSquaredPhase (F t), hF.normalizedDet.pow 2⟩, rfl, rfl⟩

/-- The lower-minus-upper angle change of the squared determinants of compactified complex frames. -/
def complexBoundaryAngle {m : ℕ} (F : Bool → I → H m ≃L[ℂ] H m)
    (hF : ∀ b, Continuous fun t ↦ (F b t : H m →L[ℂ] H m)) : ℝ :=
  Circle.angleChange (complexBoundaryPhasePath (F false) (hF false)) -
    Circle.angleChange (complexBoundaryPhasePath (F true) (hF true))

/-- The same angle, read as the difference of the two swept circle-path angles. -/
theorem complexBoundaryAngle_eq_circlePathAngle {m : ℕ} (F : Bool → I → H m ≃L[ℂ] H m)
    (hF : ∀ b, Continuous fun t ↦ (F b t : H m →L[ℂ] H m)) :
    complexBoundaryAngle F hF =
      circlePathAngle ⟨fun t ↦ complexFrameSquaredPhase (F false t), (hF false).normalizedDet.pow 2⟩ -
        circlePathAngle ⟨fun t ↦ complexFrameSquaredPhase (F true t), (hF true).normalizedDet.pow 2⟩ :=
  rfl

/-- A change of complex frame extending over the whole square and equal to the identity on both complete
chord faces contributes zero net boundary angle. -/
theorem complexBoundaryAngle_eq_of_square {m : ℕ}
    (E F : Bool → I → H m ≃L[ℂ] H m) (G : I × I → H m ≃L[ℂ] H m)
    (hE : ∀ b, Continuous fun t ↦ (E b t : H m →L[ℂ] H m))
    (hF : ∀ b, Continuous fun t ↦ (F b t : H m →L[ℂ] H m))
    (hG : Continuous fun q ↦ (G q : H m →L[ℂ] H m))
    (hGL : ∀ t, G (0, t) = ContinuousLinearEquiv.refl ℂ (H m))
    (hGR : ∀ t, G (1, t) = ContinuousLinearEquiv.refl ℂ (H m))
    (hComp : ∀ b t, F b t = (E b t).trans (G (t, edge b))) :
    complexBoundaryAngle F hF = complexBoundaryAngle E hE := by
  let g (b : Bool) (t : I) := G (t, edge b)
  have hg (b : Bool) : Continuous fun t ↦ (g b t : H m →L[ℂ] H m) :=
    hG.comp (continuous_id.prodMk continuous_const)
  have hGauge :
      Circle.angleChange (complexBoundaryPhasePath (g false) (hg false)) =
        Circle.angleChange (complexBoundaryPhasePath (g true) (hg true)) := by
    apply Circle.angleChange_eq_of_homotopy
      (complexBoundaryPhasePath (g false) (hg false))
      (complexBoundaryPhasePath (g true) (hg true))
      ⟨fun z ↦ complexFrameSquaredPhase (G (z.2, z.1)),
        (hG.comp continuous_swap).normalizedDet.pow 2⟩
      (fun _ ↦ rfl) (fun _ ↦ rfl)
    intro τ
    change complexFrameSquaredPhase (G (1, τ)) / complexFrameSquaredPhase (G (0, τ)) =
      complexFrameSquaredPhase (G (1, 0)) / complexFrameSquaredPhase (G (0, 0))
    rw [hGR, hGL, hGR, hGL]
  have hChange (b : Bool) :
      Circle.angleChange (complexBoundaryPhasePath (F b) (hF b)) =
        Circle.angleChange (complexBoundaryPhasePath (E b) (hE b)) +
          Circle.angleChange (complexBoundaryPhasePath (g b) (hg b)) := by
    rw [← Circle.angleChange_mul]
    apply Circle.angleChange_congr
    intro t
    change complexFrameSquaredPhase (F b t) =
      complexFrameSquaredPhase (E b t) * complexFrameSquaredPhase (G (t, edge b))
    rw [hComp, complexFrameSquaredPhase_trans]
  simp only [complexBoundaryAngle, hChange, hGauge]
  ring

/-- Compactifying the actual plateau frames turns the prescribed capped integer into the exact
boundary-angle formula. -/
theorem PrescribedPhaseIndexRealization.compact_boundaryAngle {n : ℕ}
    {A : Bool → ℝ → U (n + 1)} {W : Bool → Bool → U (n + 1)}
    {q : Bool → Fin (n + 1) → ℝ} {r : ℝ} {index : ℤ}
    (h : PrescribedPhaseIndexRealization A W q r index)
    (B : Bool → C(I, U (n + 1)))
    (hBs : ∀ b s, B b (stripParameter s) = A b s)
    (hBL : ∀ b, B b 0 = W b false) (hBR : ∀ b, B b 1 = W b true)
    (hTail : ∀ b (d : Bool) s, (if d then r ≤ s else s ≤ -r) → A b s = W b d) :
    (index : ℝ) * (2 * Real.pi) =
      ((∑ i, (⌊-q false i / Real.pi⌋ - ⌊-q true i / Real.pi⌋) : ℤ) : ℝ) * (2 * Real.pi) +
        complexBoundaryAngle (fun b t ↦ stripUnitaryComplexFrame (B b t))
          (fun b ↦ UnitaryGroup.continuous_toLinearIsometryEquiv.comp (B b).continuous) -
        2 * (∑ i, q true i) + 2 * ∑ i, q false i := by
  obtain ⟨_, _, _, θ, k, Γ, _, _, _, hθ, hSquared, hLeft, hRight, _, hDegree, hIndex⟩ := h
  obtain ⟨Θ, hΘs, hΘL, hΘR⟩ := exists_stripPlateauCompactification θ hθ.continuous
    (∑ i, q false i) ((∑ i, q true i) + (k : ℝ) * Real.pi) r hLeft hRight
  change Θ (0 : I) = ∑ i, q false i at hΘL
  change Θ (1 : I) = (∑ i, q true i) + (k : ℝ) * Real.pi at hΘR
  let F (b : Bool) (t : I) := stripUnitaryComplexFrame (B b t)
  have hF (b : Bool) : Continuous fun t ↦ (F b t : H (n + 1) →L[ℂ] H (n + 1)) :=
    UnitaryGroup.continuous_toLinearIsometryEquiv.comp (B b).continuous
  let β := (complexBoundaryPhasePath (F false) (hF false)).mul
    (complexBoundaryPhasePath (F true) (hF true)).inv
  have hRatio (s : ℝ) :
      Circle.exp (2 * θ s) = detCircle (A false s) ^ 2 * (detCircle (A true s) ^ 2)⁻¹ := by
    have hInverse : Circle.exp (2 * θ s) =
        (detCircle ((A false s)⁻¹ * A true s) ^ 2)⁻¹ := by
      rw [← hSquared, ← Circle.exp_neg]
      congr 1
      ring
    rw [hInverse]
    simp only [map_mul, map_inv, mul_pow, inv_pow, _root_.mul_inv_rev, inv_inv]
    exact mul_comm _ _
  have hLift : ∀ t, Circle.exp (2 * Θ t) = β t := by
    apply chordInterval_forall_of_ends_and_stripParameter (fun t ↦ Circle.exp (2 * Θ t) = β t)
    · change Circle.exp (2 * Θ 0) = complexFrameSquaredPhase (F false 0) *
        (complexFrameSquaredPhase (F true 0))⁻¹
      simp only [hΘL, F, complexFrameSquaredPhase_stripUnitary, hBL]
      have h := hRatio (-r)
      rw [hLeft (-r) le_rfl, hTail false false (-r) le_rfl,
        hTail true false (-r) le_rfl] at h
      exact h
    · change Circle.exp (2 * Θ 1) = complexFrameSquaredPhase (F false 1) *
        (complexFrameSquaredPhase (F true 1))⁻¹
      simp only [hΘR, F, complexFrameSquaredPhase_stripUnitary, hBR]
      have h := hRatio r
      rw [hRight r le_rfl, hTail false true r le_rfl,
        hTail true true r le_rfl] at h
      exact h
    · intro s
      change Circle.exp (2 * Θ (stripParameter s)) =
        complexFrameSquaredPhase (F false (stripParameter s)) *
          (complexFrameSquaredPhase (F true (stripParameter s)))⁻¹
      simp only [hΘs, F, complexFrameSquaredPhase_stripUnitary, hBs]
      exact hRatio s
  have hAngle := Circle.angleChange_eq_sub β
    (continuous_const.mul Θ.continuous) hLift
  rw [Circle.angleChange_mul, Circle.angleChange_inv] at hAngle
  simp only [Pi.mul_apply] at hAngle
  rw [hΘR, hΘL] at hAngle
  rw [hDegree] at hIndex
  change (index : ℝ) * (2 * Real.pi) =
    ((∑ i, (⌊-q false i / Real.pi⌋ - ⌊-q true i / Real.pi⌋) : ℤ) : ℝ) * (2 * Real.pi) +
      complexBoundaryAngle F hF - 2 * (∑ i, q true i) + 2 * ∑ i, q false i
  rw [hIndex]
  push_cast
  change complexBoundaryAngle F hF =
    2 * ((∑ i, q true i) + (k : ℝ) * Real.pi) - 2 * ∑ i, q false i at hAngle
  linarith

/-! ### The Euclidean end model -/

/-- **Absolute index of an actual Euclidean end model with prescribed endpoint angles.** The compactified
boundary frames are constructed from the actual moving planes; the prescribed end frames `Z` only fix the
angles `q`. Dimension-`n + 1` form of `TrineSpatialHeightModelReadout.fredholm_coherentBoundaryAngle`. -/
theorem StripEuclideanEndModel.exists_prescribedBoundaryAngle {n : ℕ}
    {Ω : SymplecticForm (H (n + 1))} (hΩ : ∀ x y, (inner ℂ x y).im = Ω x y)
    (hCompat : Ω.Compatible (AlmostComplexStructure.ofComplexModule (H (n + 1))))
    {δ : ℝ} {P : Bool → ℝ → Submodule ℝ (H (n + 1))} {Q : Bool → Bool → Submodule ℝ (H (n + 1))}
    (M : StripEuclideanEndModel Ω δ P Q)
    (hQLag : ∀ d b, Ω.IsLagrangian (Q d b))
    {κ : ℝ} (hδ : 0 ≤ δ) (hδκ : δ < κ)
    (hInv : ∀ (d : Bool) (η : ℝ), |η| < κ →
      (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) η (fun b _ ↦ Q d b) 4).IsInvertible)
    (Z : Bool → Bool → U (n + 1)) (L K : Bool → O (n + 1)) (q : Bool → Fin (n + 1) → ℝ)
    (hZ : ∀ b d, (Z b d : Mat (n + 1)).realImage = Q d b)
    (hFactor : ∀ d, (Z false d)⁻¹ * Z true d = stripOrthogonalComplexification (L d) *
      unitaryTorusHom _ (fun i ↦ Circle.exp (-q d i)) * stripOrthogonalComplexification (K d)) :
    ∃ (E : Bool → I → H (n + 1) ≃L[ℂ] H (n + 1))
      (hE : ∀ b, Continuous fun t ↦ (E b t : H (n + 1) →L[ℂ] H (n + 1))),
      (∀ b s, (realSubspace (Fin (n + 1))).map
        ((E b (stripParameter s)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P b s) ∧
      ((stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P 4).index : ℝ) * (2 * Real.pi) =
        ((∑ i, (⌊-q false i / Real.pi⌋ - ⌊-q true i / Real.pi⌋) : ℤ) : ℝ) * (2 * Real.pi) +
          complexBoundaryAngle E hE - 2 * (∑ i, q true i) + 2 * ∑ i, q false i := by
  obtain ⟨A, V, W, r, N, hr, _, hA, hAi, hAJ, hNear, hV, hVP, hW, hPlateau, hFV, hIV⟩ :=
    exists_stripEuclidean_movingBoundary_frame_index_with_uniformGauge Ω hΩ hCompat P Q
      M.lagrangian hQLag M.smoothProjection M.rate_pos M.decay hδ M.fredholm
  have hPlanes (b d : Bool) :
      (Z b d : Mat (n + 1)).realImage = (W b d : Mat (n + 1)).realImage :=
    (hZ b d).trans (hW b d).symm
  have hInvW (d : Bool) (η : ℝ) (hη : |η| < κ) :
      (stripUnitaryPairOperator (fun b _ ↦ W b d) η).IsInvertible :=
    (stripUnitaryPairOperator_properties_of_boundaryFrames (fun b _ ↦ Q d b)
      (fun b _ ↦ W b d) (fun b _ ↦ hW b d) η).2.2.mp (hInv d η hη)
  have hPhase := prescribedPhaseIndexRealization_of_prescribedEnds
    V hV W Z L K q hPlanes hFactor hδ hδκ hPlateau hInvW hFV
  rw [hIV] at hPhase
  obtain ⟨G, B, F, hG, _, hGL, hGR, hBs, hBL, hBR, hF, hFc, hFP, _, _⟩ :=
    exists_unfrozen_stripBoundaryFrames P A hA.continuous hAi hAJ M.rate_pos hNear
      V (fun b ↦ continuous_induced_rng.2 (hV b).continuous) hVP W r hPlateau
  have hTail' (b d : Bool) (s : ℝ)
      (hs : if d then max r 1 ≤ s else s ≤ -(max r 1)) : V b s = W b d := by
    apply hPlateau b d s
    cases d
    · exact hs.trans (neg_le_neg (le_max_left r 1))
    · exact (le_max_left r 1).trans hs
  have hAngle := hPhase.compact_boundaryAngle B hBs hBL hBR hTail'
  let Bc (b : Bool) (t : I) := stripUnitaryComplexFrame (B b t)
  have hBc (b : Bool) : Continuous fun t ↦ (Bc b t : H (n + 1) →L[ℂ] H (n + 1)) :=
    UnitaryGroup.continuous_toLinearIsometryEquiv.comp (B b).continuous
  have hComp (b : Bool) (t : I) : Bc b t = (F b t).trans (G (t, edge b)) := by
    rw [hF]
    symm
    apply ContinuousLinearEquiv.ext
    funext x
    exact (G (t, edge b)).apply_symm_apply _
  have hUnfreeze := complexBoundaryAngle_eq_of_square F Bc G hFc hBc hG hGL hGR hComp
  change complexBoundaryAngle (fun b t ↦ stripUnitaryComplexFrame (B b t)) _ =
    complexBoundaryAngle F hFc at hUnfreeze
  rw [hUnfreeze] at hAngle
  exact ⟨F, hFc, hFP, hAngle⟩

end JainFirst.Unconditional.CrossBlock
