module

public import JainFirst.Native.StripAnalysis.StripUnitaryBoundaryIndex
import all JainFirst.Native.StripAnalysis.StripUnitaryBoundaryIndex
import all JainFirst.Native.StripAnalysis.StripDiagonalMatrixGauge

/-! The integer index with a phase lift of the actual upper-frame determinant. -/

public noncomputable section

open Complex Function Matrix Matrix.UnitaryGroup Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Elementwise

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

local notation "Mat" n:max => (Matrix (Fin n) (Fin n) ℂ)
local notation "U" n:max => (Matrix.unitaryGroup (Fin n) ℂ)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem circle_exp_finset_sum {ι : Type*} (q : ι → ℝ) (s : Finset ι) :
    Circle.exp (∑ i ∈ s, q i) = ∏ i ∈ s, Circle.exp (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, Circle.exp_add, ih]

private theorem detCircle_torus_phase {n : ℕ} (q : Fin n → ℝ) :
    detCircle (unitaryTorusHom (Fin n) (fun i ↦ Circle.exp (-q i))) =
      Circle.exp (-(∑ i, q i)) := by
  apply Circle.ext
  rw [coe_detCircle, coe_unitaryTorusHom, Matrix.det_diagonal]
  have h := circle_exp_finset_sum (fun i ↦ -q i) Finset.univ
  rw [Finset.sum_neg_distrib] at h
  exact (map_prod Circle.coeHom _ _).symm.trans (congrArg (fun u : Circle ↦ (u : ℂ)) h.symm)

private theorem exists_bcf_of_plateau {f : ℝ → ℝ} (hf : Continuous f) {R l r : ℝ}
    (hL : ∀ s ≤ -R, f s = l) (hR : ∀ s ≥ R, f s = r) :
    ∃ g : ℝ →ᵇ ℝ, (g : ℝ → ℝ) = f := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -R) (b := R)).image hf).isBounded.exists_norm_le
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup f hf (max C (max ‖l‖ ‖r‖)) ?_, rfl⟩
  intro s
  by_cases hl : s ≤ -R
  · rw [hL s hl]
    exact (le_max_left _ _).trans (le_max_right _ _)
  by_cases hr : R ≤ s
  · rw [hR s hr]
    exact (le_max_right _ _).trans (le_max_right _ _)
  exact (hC (f s) ⟨s, ⟨le_of_not_ge hl, le_of_not_ge hr⟩, rfl⟩).trans (le_max_left _ _)

private theorem circle_exp_neg_add_turn (q : ℝ) (m : ℤ) :
    Circle.exp (-(q + (m : ℝ) * (2 * Real.pi))) = Circle.exp (-q) := by
  rw [neg_add, Circle.exp_add, Circle.exp_neg ((m : ℝ) * (2 * Real.pi)),
    Circle.exp_int_mul_two_pi, inv_one, mul_one]

/-- In the literal weighted completion with real lower trace and mixed unitary upper
trace, a normalized lift of the actual upper determinant fixes the integer correction
to the endpoint-mode count. -/
theorem fredholm_index_stripMatrixUpperPlanes_of_determinant_phase
    {n : ℕ} (A : ℝ → U (n + 1)) (hA : ContDiff ℝ ∞ (fun s ↦ (A s : Mat (n + 1))))
    (l r : Fin (n + 1) → ℝ) {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ)
    (hL : ∀ s ≤ -R, A s = unitaryTorusHom _ (fun i ↦ Circle.exp (-l i)))
    (hU : ∀ s ≥ R, A s = unitaryTorusHom _ (fun i ↦ Circle.exp (-r i)))
    (hLeftGap : ∀ (i : Fin (n + 1)) (k : ℤ), δ < |scalarStripModeRate k + l i|)
    (hRightGap : ∀ (i : Fin (n + 1)) (k : ℤ), δ < |scalarStripModeRate k + r i|)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hPhase : ∀ s, Circle.exp (-θ s) = detCircle (A s))
    (k : ℤ) (hThetaL : ∀ s ≤ -R, θ s = ∑ i, l i)
    (hThetaR : ∀ s ≥ R, θ s = (∑ i, r i) + k * (2 * Real.pi)) :
    let operator := stripConstantPrincipal scalarStripDiagonalPrincipal δ
      (stripMatrixUpperPlanes fun s ↦ (A s : Mat (n + 1))) 4
    operator.IsFredholm ∧ operator.index =
      (∑ i, (⌊-l i / Real.pi⌋ - ⌊-r i / Real.pi⌋)) + 2 * k := by
  classical
  let χ (s : ℝ) := TauCeti.Floer.pregluingCutoff (s / R)
  let f (i : Fin (n + 1)) (s : ℝ) := r i + χ s * (l i - r i)
  let m (i : Fin (n + 1)) : ℤ := if i = 0 then k else 0
  let r' (i : Fin (n + 1)) := r i + (m i : ℝ) * (2 * Real.pi)
  let q₀ (i : Fin (n + 1)) (s : ℝ) := f i s + if i = 0 then θ s - ∑ j, f j s else 0
  have hχ : ContDiff ℝ ∞ χ := TauCeti.Floer.contDiff_pregluingCutoff.comp (contDiff_id.div_const R)
  have hf (i : Fin (n + 1)) : ContDiff ℝ ∞ (f i) :=
    contDiff_const.add (hχ.mul contDiff_const)
  have hq₀ (i : Fin (n + 1)) : ContDiff ℝ ∞ (q₀ i) := by
    change ContDiff ℝ ∞ (fun s ↦ f i s + if i = 0 then θ s - ∑ j, f j s else 0)
    apply (hf i).add
    by_cases hi : i = 0
    · simp only [hi, ite_true]
      exact hθ.sub (ContDiff.sum fun j _ ↦ hf j)
    · simpa only [hi, ite_false] using (contDiff_const (c := (0 : ℝ)))
  have hfL (s : ℝ) (hs : s ≤ -R) (i : Fin (n + 1)) : f i s = l i := by
    have h := TauCeti.Floer.pregluingCutoff_of_le_neg_one ((div_le_iff₀ hR).2 (by simpa using hs))
    simp only [f, χ, h, one_mul]
    ring
  have hfR (s : ℝ) (hs : R ≤ s) (i : Fin (n + 1)) : f i s = r i := by
    have h := TauCeti.Floer.pregluingCutoff_of_one_le ((one_le_div hR).2 hs)
    simp only [f, χ, h, zero_mul, add_zero]
  have hqL (i : Fin (n + 1)) (s : ℝ) (hs : s ≤ -R) : q₀ i s = l i := by
    simp only [q₀, hfL s hs, hThetaL s hs, sub_self, ite_self, add_zero]
  have hqR (i : Fin (n + 1)) (s : ℝ) (hs : R ≤ s) : q₀ i s = r' i := by
    simp only [q₀, hfR s hs, hThetaR s hs, add_sub_cancel_left, r', m]
    by_cases hi : i = 0 <;> simp [hi]
  have hSum (s : ℝ) : ∑ i, q₀ i s = θ s := by
    simp only [q₀, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  choose q hqEq using fun i ↦ exists_bcf_of_plateau (hq₀ i).continuous (hqL i) (hqR i)
  have hq (i : Fin (n + 1)) : ContDiff ℝ ∞ (q i : ℝ → ℝ) := by
    rw [hqEq i]
    exact hq₀ i
  let B (s : ℝ) := unitaryTorusHom (Fin (n + 1)) (fun i ↦ Circle.exp (-q₀ i s))
  have hB : ContDiff ℝ ∞ (fun s ↦ (B s : Mat (n + 1))) :=
    contDiff_diagonal_unitary fun i ↦ by
      simp only [Circle.coe_exp]
      exact (((Complex.ofRealCLM.contDiff.comp (hq₀ i).neg).mul contDiff_const).cexp)
  have hDet (s : ℝ) : detCircle (B s) = detCircle (A s) := by
    calc
      detCircle (B s) = Circle.exp (-(∑ i, q₀ i s)) := detCircle_torus_phase (fun i ↦ q₀ i s)
      _ = detCircle (A s) := by rw [hSum s, hPhase s]
  have hEnd (s : ℝ) (hs : R ≤ |s|) : B s = A s := by
    by_cases hs₀ : s ≤ 0
    · rw [abs_of_nonpos hs₀] at hs
      have hx : s ≤ -R := by linarith
      rw [hL s hx]
      apply congrArg (unitaryTorusHom (Fin (n + 1)))
      funext i
      rw [hqL i s hx]
    · have hx : R ≤ s := by simpa only [abs_of_pos (lt_of_not_ge hs₀)] using hs
      rw [hU s hx]
      apply congrArg (unitaryTorusHom (Fin (n + 1)))
      funext i
      rw [hqR i s hx]
      exact circle_exp_neg_add_turn (r i) (m i)
  let a (s : ℝ) : U (n + 1) := B s * (A s)⁻¹
  have hDetA (s : ℝ) : (a s : Mat (n + 1)).det = 1 := by
    rw [← coe_detCircle, show a s = B s * (A s)⁻¹ from rfl, map_mul, map_inv, hDet,
      mul_inv_cancel, Circle.coe_one]
  have haTail (s : ℝ) (hs : R ≤ |s|) : a s = 1 := by
    change B s * (A s)⁻¹ = 1
    rw [hEnd s hs, mul_inv_cancel]
  obtain ⟨b, hb, hbi, hEdge, hTail⟩ := exists_smooth_stripGauge_of_det_one
    (fun s ↦ (a s : Mat (n + 1))) (contDiff_complexMatrix_mul hB (contDiff_unitaryMatrix_inv hA))
    (fun s ↦ (a s).property) hDetA hR (fun s hs ↦ congrArg Subtype.val (haTail s hs))
  let P := stripMatrixUpperPlanes fun s ↦ (A s : Mat (n + 1))
  let Q := scalarStripDiagonalPlanes q
  have hMaps (side : Bool) (s : ℝ) :
      (P side s).map (stripMatrixOperator (b (s, if side then 1 else 0))).toLinearMap = Q side s := by
    cases side
    · change (stripRealProduct (n + 1)).map (stripMatrixOperator (b (s, 0))).toLinearMap =
        stripRealProduct (n + 1)
      rw [(hEdge s).1, stripMatrixOperator_one]
      exact Submodule.map_id _
    · change ((stripRealProduct (n + 1)).map (stripMatrixOperator (A s : Mat (n + 1))).toLinearMap).map
        (stripMatrixOperator (b (s, 1))).toLinearMap = Q true s
      have hAB : b (s, 1) * (A s : Mat (n + 1)) = (B s : Mat (n + 1)) := by
        rw [(hEdge s).2]
        have haA : a s * A s = B s := by
          change B s * (A s)⁻¹ * A s = B s
          rw [mul_assoc, inv_mul_cancel, mul_one]
        exact congrArg (fun U₁ : U (n + 1) ↦ (U₁ : Mat (n + 1))) haA
      rw [← Submodule.map_comp, ← ContinuousLinearMap.toLinearMap_comp, ← stripMatrixOperator_mul, hAB]
      have hDiag : (B s : Mat (n + 1)) = diagonal (fun i ↦ scalarStripAngleVector (q i s)) := by
        rw [show (B s : Mat (n + 1)) = diagonal (fun i ↦ (Circle.exp (-q₀ i s) : ℂ)) from
          coe_unitaryTorusHom _]
        congr 1
        funext i
        rw [Circle.coe_exp, scalarStripAngleVector, congrFun (hqEq i) s]
      rw [hDiag]
      exact stripRealProduct_map_diagonalAngle q s
  obtain ⟨hFred, hI, _⟩ := fredholm_index_scalarStripDiagonal_of_weight_gap q hq l r' hR.le hδ
    (fun i s hs ↦ (congrFun (hqEq i) s).trans (hqL i s hs))
    (fun i s hs ↦ (congrFun (hqEq i) s).trans (hqR i s hs))
    hLeftGap (fun i j ↦ scalarStripGap_add_fullTurns (hRightGap i) (m i) j)
  obtain ⟨hNative, hIndex⟩ := (fredholm_index_stripConstantPrincipal_of_plateau_matrixGauge P Q δ hδ
    b hb hbi hTail hMaps).2 hFred
  refine ⟨hNative, (hIndex.trans hI).trans ?_⟩
  have hFloor (i : Fin (n + 1)) :
      ⌊-r' i / Real.pi⌋ = ⌊-r i / Real.pi⌋ - 2 * m i := by
    rw [show -r' i / Real.pi = -r i / Real.pi - ((2 * m i : ℤ) : ℝ) by
      dsimp only [r']
      push_cast
      field_simp [Real.pi_ne_zero]
      ring, Int.floor_sub_intCast]
  calc
    (∑ i, (⌊-l i / Real.pi⌋ - ⌊-r' i / Real.pi⌋)) =
        ∑ i, ((⌊-l i / Real.pi⌋ - ⌊-r i / Real.pi⌋) + 2 * m i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hFloor i]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [m, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The phase of the actual determinant admits the stated left normalization.
Its right value specifies the full-turn correction to the scalar count. -/
theorem exists_normalized_stripDeterminantPhase
    {n : ℕ} (A : ℝ → U n) (hA : ContDiff ℝ ∞ (fun s ↦ (A s : Mat n)))
    (l r : Fin n → ℝ) (R : ℝ)
    (hL : ∀ s ≤ -R, A s = unitaryTorusHom _ (fun i ↦ Circle.exp (-l i)))
    (hU : ∀ s ≥ R, A s = unitaryTorusHom _ (fun i ↦ Circle.exp (-r i))) :
    ∃ (θ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ θ ∧ (∀ s, Circle.exp (-θ s) = detCircle (A s)) ∧
      (∀ s ≤ -R, θ s = ∑ i, l i) ∧ (∀ s ≥ R, θ s = (∑ i, r i) + k * (2 * Real.pi)) := by
  have hAC : Continuous A := continuous_induced_rng.2 hA.continuous
  let d : C(ℝ, Circle) := ⟨fun s ↦ (detCircle (A s))⁻¹, (continuous_detCircle.comp hAC).inv⟩
  have hDet : ContDiff ℝ ∞ (fun s ↦ (detCircle (A s) : ℂ)) := by
    simp only [coe_detCircle]
    exact ContDiff.matrix_det fun i j ↦ contDiff_pi.1 (contDiff_pi.1 hA i) j
  have hd : ContDiff ℝ ∞ (fun s ↦ (d s : ℂ)) := by
    change ContDiff ℝ ∞ (fun s ↦ (((detCircle (A s))⁻¹ : Circle) : ℂ))
    simp only [Circle.coe_inv_eq_conj]
    exact Complex.conjCLE.contDiff.comp hDet
  have hl (s : ℝ) (hs : s ≤ -R) : d s = Circle.exp (∑ i, l i) := by
    change (detCircle (A s))⁻¹ = _
    rw [hL s hs, detCircle_torus_phase, ← Circle.exp_neg, neg_neg]
  have hr (s : ℝ) (hs : R ≤ s) : d s = Circle.exp (∑ i, r i) := by
    change (detCircle (A s))⁻¹ = _
    rw [hU s hs, detCircle_torus_phase, ← Circle.exp_neg, neg_neg]
  obtain ⟨α, m, k, hα, hExp, hαL, hαR⟩ :=
    exists_bounded_contDiff_circle_angle_of_plateau d hd R (∑ i, l i) (∑ i, r i) hl hr
  let θ (s : ℝ) := α s - (m : ℝ) * (2 * Real.pi)
  refine ⟨θ, k - m, hα.sub contDiff_const, fun s ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have h (s : ℝ) : Circle.exp (θ s) = d s := by
      rw [show θ s = α s - (m : ℝ) * (2 * Real.pi) from rfl,
        Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, hExp s]
    rw [Circle.exp_neg, h s]
    exact inv_inv (detCircle (A s))
  · change α s - (m : ℝ) * (2 * Real.pi) = _
    rw [hαL s hs, add_sub_cancel_right]
  · change α s - (m : ℝ) * (2 * Real.pi) = _
    rw [hαR s hs, Int.cast_sub]
    ring

end JainFirst.Native.StripAnalysis

