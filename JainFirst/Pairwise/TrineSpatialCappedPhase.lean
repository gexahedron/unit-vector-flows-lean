module

public import JainFirst.Native.StripAnalysis.StripUnitaryPairNormalization
public import JainFirst.Native.StripAnalysis.StripDeterminantPhaseIndex
public import JainFirst.Native.StripAnalysis.StripRelativeSquaredDeterminant
public import JainFirst.Native.StripAnalysis.StripRelativeUnitaryPairIndex
import all JainFirst.Native.StripAnalysis.StripUnitaryPairNormalization
import all JainFirst.Native.StripAnalysis.StripDeterminantPhaseIndex
import all JainFirst.Native.StripAnalysis.StripRelativeFrameMaslov

/-!
# The full integer from the actual trine boundary determinant

Diagonal normalization retains the squared determinant of the actual two
boundary frames. A normalized lift of that determinant gives a based circle
loop after subtracting the specified interpolation of its two endpoint
phases. The degree of this loop is the full integer correction to the
endpoint modal count. No Fredholm index or determinant degree comparison is
assumed in the construction.

The endpoint interpolation is retained explicitly. Identifying this loop
with the signed geometric strip class and fixed chord prism terms is a
separate step.
-/

public noncomputable section

open Complex Function Matrix Matrix.UnitaryGroup Set TauCeti
open scoped ContDiff ENNReal Matrix.Norms.Elementwise unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Native.StripAnalysis Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "U₃" => Matrix.unitaryGroup (Fin 3) ℂ
local notation "O₃" => Matrix.unitaryGroup (Fin 3) ℝ
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "MatR" => Matrix (Fin 3) (Fin 3) ℝ
local instance trineCappedPhaseFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The prescribed real interpolation between the total endpoint angles. -/
def trineBoundaryEndpointPhase (q : Bool → Fin 3 → ℝ) (r s : ℝ) : ℝ :=
  (∑ i, q true i) + TauCeti.Floer.pregluingCutoff (s / r) *
    ((∑ i, q false i) - ∑ i, q true i)

theorem contDiff_trineBoundaryEndpointPhase (q : Bool → Fin 3 → ℝ) (r : ℝ) :
    ContDiff ℝ ∞ (trineBoundaryEndpointPhase q r) :=
  contDiff_const.add
    ((TauCeti.Floer.contDiff_pregluingCutoff.comp (contDiff_id.div_const r)).mul contDiff_const)

theorem trineBoundaryEndpointPhase_left (q : Bool → Fin 3 → ℝ) {r : ℝ}
    (hr : 0 < r) {s : ℝ} (hs : s ≤ -r) :
    trineBoundaryEndpointPhase q r s = ∑ i, q false i := by
  have h := TauCeti.Floer.pregluingCutoff_of_le_neg_one
    ((div_le_iff₀ hr).2 (by simpa using hs))
  simp only [trineBoundaryEndpointPhase, h, one_mul]
  ring

theorem trineBoundaryEndpointPhase_right (q : Bool → Fin 3 → ℝ) {r : ℝ}
    (hr : 0 < r) {s : ℝ} (hs : r ≤ s) :
    trineBoundaryEndpointPhase q r s = ∑ i, q true i := by
  have h := TauCeti.Floer.pregluingCutoff_of_one_le ((one_le_div hr).2 hs)
  simp only [trineBoundaryEndpointPhase, h, zero_mul, add_zero]

/-- Exact determinant data of a pair of boundary frames. The end factors
diagonalize the actual relative endpoint frames, and the loop is read
pointwise from the actual squared boundary determinant. -/
def TrineBoundaryPhaseIndexRealization (A : Bool → ℝ → U₃)
    (W : Bool → Bool → U₃) (r : ℝ) (index : ℤ) : Prop :=
  ∃ (L K : Bool → O₃) (q : Bool → Fin 3 → ℝ) (θ : ℝ → ℝ)
    (k : ℤ) (Γ : Path (1 : Circle) 1),
    (∀ d, (L d : MatR).det = 1) ∧
    (∀ d, (K d : MatR).det = 1) ∧
    (∀ d, (W false d)⁻¹ * W true d = stripOrthogonalComplexification (L d) *
      unitaryTorusHom _ (fun i ↦ Circle.exp (-q d i)) * stripOrthogonalComplexification (K d)) ∧
    ContDiff ℝ ∞ θ ∧
    (∀ s, Circle.exp (-2 * θ s) = detCircle ((A false s)⁻¹ * A true s) ^ 2) ∧
    (∀ s ≤ -r, θ s = ∑ i, q false i) ∧
    (∀ s ≥ r, θ s = (∑ i, q true i) + k * (2 * Real.pi)) ∧
    (∀ t, Γ t =
      Circle.exp (-2 * trineBoundaryEndpointPhase q r (stripFrameTime r t)) *
        detCircle (A false (stripFrameTime r t)) ^ 2 *
          (detCircle (A true (stripFrameTime r t)) ^ 2)⁻¹) ∧
    Circle.degree Γ = 2 * k ∧
    index = (∑ i, (⌊-q false i / Real.pi⌋ - ⌊-q true i / Real.pi⌋)) + Circle.degree Γ

/-- The full integer of a completed trine boundary-frame operator is the
degree of its explicitly capped determinant phase plus the endpoint modal
count. The actual phase lift and end diagonalizations are constructed. -/
theorem trineBoundaryPhaseIndexRealization_of_plateau
    (A : Bool → ℝ → U₃)
    (hA : ∀ b, ContDiff ℝ ∞ (fun s ↦ (A b s : Mat)))
    (W : Bool → Bool → U₃) {R ε δ : ℝ} (hδ : 0 ≤ δ) (hδε : δ < ε)
    (hTail : ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → A b s = W b d)
    (hTrans : ∀ d, Disjoint (realSubspace (Fin 3))
      (((W false d)⁻¹ * W true d : U₃) : Mat).realImage)
    (hInv : ∀ (d : Bool) (η : ℝ), |η| < ε →
      (stripUnitaryPairOperator (fun b _ ↦ W b d) η).IsInvertible)
    (hFred : (stripUnitaryPairOperator A δ).IsFredholm) :
    TrineBoundaryPhaseIndexRealization A W (max R 1) (stripUnitaryPairOperator A δ).index := by
  classical
  choose L K q hL hK hFactor using fun d ↦
    exists_stripUnitaryEnd_oriented_factor ((W false d)⁻¹ * W true d) (hTrans d)
  obtain ⟨N, hN, hNTail, _, hIndexN, hDet, hGap⟩ :=
    exists_stripUnitaryPair_diagonal_normalization A hA W L K q hL hK hFactor
      hδ hTail hFred
  let r := max R 1
  have hr : 0 < r := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_right R 1)
  obtain ⟨θ, k, hθ, hPhase, hLeft, hRight⟩ :=
    exists_normalized_stripDeterminantPhase N hN (q false) (q true) r
      (hNTail false) (hNTail true)
  obtain ⟨_, hIndex⟩ := fredholm_index_stripMatrixUpperPlanes_of_determinant_phase
    N hN (q false) (q true) hr hδ (hNTail false) (hNTail true)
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
  let ψ (s : ℝ) := 2 * (θ s - trineBoundaryEndpointPhase q r s)
  have hψ : Continuous ψ :=
    continuous_const.mul (hθ.continuous.sub (contDiff_trineBoundaryEndpointPhase q r).continuous)
  have hψL : ψ (-r) = 0 := by
    rw [show ψ (-r) = 2 * (θ (-r) - trineBoundaryEndpointPhase q r (-r)) from rfl,
      hLeft (-r) le_rfl, trineBoundaryEndpointPhase_left q hr le_rfl, sub_self, mul_zero]
  have hψR : ψ r = ((2 * k : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [show ψ r = 2 * (θ r - trineBoundaryEndpointPhase q r r) from rfl,
      hRight r le_rfl, trineBoundaryEndpointPhase_right q hr le_rfl]
    push_cast
    ring
  let Γ : Path (1 : Circle) 1 :=
    { toFun := fun t ↦ Circle.exp (ψ (stripFrameTime r t))
      continuous_toFun := Circle.exp.continuous.comp (hψ.comp (continuous_stripFrameTime r))
      source' := by rw [stripFrameTime_zero, hψL, Circle.exp_zero]
      target' := by rw [stripFrameTime_one, hψR, Circle.exp_int_mul_two_pi] }
  have hDegree : Circle.degree Γ = 2 * k := by
    apply Circle.degree_eq_of_sub_eq Γ
      (θ := fun t ↦ ψ (stripFrameTime r t)) (hψ.comp (continuous_stripFrameTime r))
    · intro t
      rfl
    · rw [stripFrameTime_one, stripFrameTime_zero, hψR, hψL, sub_zero]
  refine ⟨L, K, q, θ, k, Γ, hL, hK, hFactor, hθ, hSquared, hLeft, hRight, ?_,
    hDegree, ?_⟩
  · intro t
    let s := stripFrameTime r t
    change Circle.exp (ψ s) = _
    have hInverse : Circle.exp (2 * θ s) = (detCircle ((A false s)⁻¹ * A true s) ^ 2)⁻¹ := by
      rw [← hSquared, ← Circle.exp_neg]
      congr 1
      ring
    rw [show ψ s = 2 * θ s + (-2 * trineBoundaryEndpointPhase q r s) by dsimp only [ψ]; ring,
      Circle.exp_add, hInverse]
    simp only [map_mul, map_inv, mul_pow, inv_pow, _root_.mul_inv_rev, inv_inv]
    simp only [s, r, mul_comm, mul_assoc]
  · rw [hDegree]
    exact hIndexN.symm.trans hIndex

end JainFirst.Pairwise.TrineAmbient
