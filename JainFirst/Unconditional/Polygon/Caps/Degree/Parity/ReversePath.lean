module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.BasePath

/-!
# The glued loop of a cap path and its reverse (node `cap-degree`, C1, optional)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g (two copies of the half-plane operator glued along the
reversed path). For a cap path `γ : Λ₀ → Λ₁` the reversed path `capPathReverse γ : Λ₁ → Λ₀` has the frames
`γ.frame (-x) ∘ γ.frameInv 1` (planes `γ.plane (-x)`). With constant sides (`σ₀ = capPathRefl`, `σ₁ = capPathRefl`), the
glued loop of GZ with input path `γ` and output path `capPathReverse γ` runs along `γ` and back, and

* **`gzLoop_maslovIndex_reverse`**: every loop with this circle family has Maslov index `0`.

The proof lifts the argument of `det (A ∘ γ.frame x ∘ A⁻¹)` continuously in `x ∈ ℝ` (`exists_capPath_angle`) and evaluates
the angle of the frame of the loop (`LoopFrames.lean`) at the two ends.
-/

public noncomputable section

open Complex Function Module Set TauCeti JainFirst.DiscSobolev
open scoped unitInterval ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.Unconditional.Polygon.Caps
open AffineEndRadiiCaps

section Reverse

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω : SymplecticForm V}
  {J : AlmostComplexStructure V} {Λs Λe : Submodule ℝ V}

/-- **The reversed cap path** `Λe → Λs`: frames `γ.frame (-x) ∘ γ.frameInv 1`, planes `γ.plane (-x)`. -/
@[expose] def capPathReverse (γ : CapPath Ω J Λs Λe) : CapPath Ω J Λe Λs where
  frame x := γ.frame (-x) ∘L γ.frameInv 1
  frameInv x := γ.frame 1 ∘L γ.frameInv (-x)
  smooth := (γ.smooth.comp contDiff_neg).clm_comp contDiff_const
  smoothInv := contDiff_const.clm_comp (γ.smoothInv.comp contDiff_neg)
  inv_frame x v := by
    simp only [ContinuousLinearMap.comp_apply, γ.inv_frame, γ.frame_inv]
  frame_inv x v := by
    simp only [ContinuousLinearMap.comp_apply, γ.inv_frame, γ.frame_inv]
  complexLinear x v := by
    rw [ContinuousLinearMap.comp_apply, capPath_frameInv_complexLinear, γ.complexLinear]
    rfl
  left x hx := by
    rw [γ.right (-x) (by linarith)]
    exact capPath_frame_comp_frameInv γ 1
  right x hx := by
    rw [γ.left (-x) (by linarith), γ.left (-1) le_rfl]
  lagrangian x := by
    rw [map_clm_comp, capPath_map_frameInv_one]
    exact γ.lagrangian (-x)
  map_one := by
    rw [map_clm_comp, capPath_map_frameInv_one, γ.left (-1) le_rfl, ContinuousLinearMap.coe_id,
      Submodule.map_id]

theorem capPathReverse_frame (γ : CapPath Ω J Λs Λe) (x : ℝ) :
    (capPathReverse γ).frame x = γ.frame (-x) ∘L γ.frameInv 1 := rfl

end Reverse

section Angle

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λs Λe : Submodule ℝ V}
  {rk : ℕ} (A : V ≃L[ℝ] (Fin rk → ℂ)) (hA : ∀ v, A (capJ J v) = Complex.I • A v)

/-- The complex form `A ∘ T ∘ A⁻¹` of a `J`-linear real map, as a complex-linear map. -/
@[expose] def cMap {T : V →L[ℝ] V} (hT : JComm J T) : (Fin rk → ℂ) →ₗ[ℂ] (Fin rk → ℂ) :=
  complexOfCommute (conjReal A T : (Fin rk → ℂ) →ₗ[ℝ] (Fin rk → ℂ)) (conjReal_commute A hA hT)

theorem cMap_apply {T : V →L[ℝ] V} (hT : JComm J T) (x : Fin rk → ℂ) :
    cMap A hA hT x = A (T (A.symm x)) := rfl

theorem cMap_comp {S T : V →L[ℝ] V} (hS : JComm J S) (hT : JComm J T) :
    cMap A hA (jComm_comp hS hT) = cMap A hA hS ∘ₗ cMap A hA hT := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [cMap_apply, LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.comp_apply,
    A.symm_apply_apply]

theorem cMap_congr {S T : V →L[ℝ] V} (hS : JComm J S) (hT : JComm J T) (h : S = T) :
    cMap A hA hS = cMap A hA hT := by
  subst h
  rfl

theorem cMap_id : cMap A hA (J := J) (T := ContinuousLinearMap.id ℝ V) (fun _ ↦ rfl) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  simp [cMap_apply]

/-- The complex frame of a cap path at `x`, as a complex-linear automorphism. -/
@[expose] def capCFrame (γ : CapPath Ω J Λs Λe) (x : ℝ) : (Fin rk → ℂ) ≃L[ℂ] (Fin rk → ℂ) :=
  complexEquivOfCommute (conjReal A (γ.frame x) : (Fin rk → ℂ) →ₗ[ℝ] (Fin rk → ℂ))
    (conjReal_commute A hA (γ.complexLinear x)) (conjReal_injective A (γ.frame_injective x))

theorem capCFrame_toLinearMap (γ : CapPath Ω J Λs Λe) (x : ℝ) :
    ((capCFrame A hA γ x).toLinearEquiv : (Fin rk → ℂ) →ₗ[ℂ] (Fin rk → ℂ)) =
      cMap A hA (γ.complexLinear x) :=
  complexEquivOfCommute_toLinearMap _ _ _

/-- `det (A ∘ γ.frame x ∘ A⁻¹)`. -/
@[expose] def capDet (γ : CapPath Ω J Λs Λe) (x : ℝ) : ℂ := LinearMap.det (cMap A hA (γ.complexLinear x))

theorem capDet_ne_zero (γ : CapPath Ω J Λs Λe) (x : ℝ) : capDet A hA γ x ≠ 0 := by
  rw [capDet, ← capCFrame_toLinearMap]
  exact (capCFrame A hA γ x).toLinearEquiv.isUnit_det'.ne_zero

theorem det_cMap_frameInv_mul (γ : CapPath Ω J Λs Λe) :
    LinearMap.det (cMap A hA (capPath_frameInv_complexLinear γ 1)) * capDet A hA γ 1 = 1 := by
  rw [capDet, ← LinearMap.det_comp, ← cMap_comp,
    cMap_congr A hA (T := ContinuousLinearMap.id ℝ V) _ (fun _ ↦ rfl) (by
      ext v
      exact γ.inv_frame 1 v), cMap_id, LinearMap.det_id]

theorem continuous_capCFrame (γ : CapPath Ω J Λs Λe) :
    Continuous fun x ↦ (capCFrame A hA γ x : (Fin rk → ℂ) →L[ℂ] (Fin rk → ℂ)) :=
  continuous_complexEquivOfCommute (fun x : ℝ ↦ conjReal A (γ.frame x))
    (continuous_const.clm_comp (γ.smooth.continuous.clm_comp continuous_const)) _ _

theorem capCFrame_eq_of_frame_eq (γ : CapPath Ω J Λs Λe) {x y : ℝ} (h : γ.frame x = γ.frame y) :
    capCFrame A hA γ x = capCFrame A hA γ y := by
  refine ContinuousLinearEquiv.ext (funext fun v ↦ ?_)
  change A (γ.frame x (A.symm v)) = A (γ.frame y (A.symm v))
  rw [h]

/-- **A continuous angle of the determinant along a cap path**: `θ` with
`det (A ∘ γ.frame x ∘ A⁻¹) = |det| e^{iθ(x)}` for all real `x`, constant for `x ≤ -1` and for `x ≥ 1`. -/
theorem exists_capPath_angle (γ : CapPath Ω J Λs Λe) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧
      (∀ x, capDet A hA γ x = ‖capDet A hA γ x‖ * Complex.exp (θ x * Complex.I)) ∧
      (∀ x, x ≤ -1 → θ x = θ (-1)) ∧ (∀ x, 1 ≤ x → θ x = θ 1) := by
  let f : ℝ → Circle := fun x ↦ (capCFrame A hA γ x).normalizedDet
  have hf : Continuous f := (continuous_capCFrame A hA γ).normalizedDet
  let p : Path (f (2 * ((0 : I) : ℝ) - 1)) (f (2 * ((1 : I) : ℝ) - 1)) :=
    { toFun := fun s ↦ f (2 * (s : ℝ) - 1)
      continuous_toFun := hf.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)
      source' := rfl
      target' := rfl }
  obtain ⟨Θ, hΘ⟩ := Circle.exists_lift p
  let q : ℝ → I := fun x ↦ Set.projIcc 0 1 zero_le_one ((x + 1) / 2)
  have hq : Continuous q := continuous_projIcc.comp ((continuous_id.add continuous_const).div_const 2)
  refine ⟨fun x ↦ Θ (q x), Θ.continuous.comp hq, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · -- the clamped parameter has the same frame
    have hframe : γ.frame (2 * ((q x : I) : ℝ) - 1) = γ.frame x := by
      rcases le_or_gt x (-1) with h1 | h1
      · rw [show q x = ⟨0, left_mem_Icc.2 zero_le_one⟩ from
          Set.projIcc_of_le_left _ (by linarith)]
        simp only [mul_zero, zero_sub]
        rw [γ.left _ le_rfl, γ.left _ h1]
      rcases le_or_gt 1 x with h2 | h2
      · rw [show q x = ⟨1, right_mem_Icc.2 zero_le_one⟩ from
          Set.projIcc_of_right_le _ (by linarith)]
        norm_num
        rw [γ.right _ h2]
      · rw [show q x = ⟨(x + 1) / 2, by constructor <;> linarith⟩ from
          Set.projIcc_of_mem _ ⟨by linarith, by linarith⟩]
        congr 1
        ring
    have h1 : Circle.exp (Θ (q x)) = f x := by
      rw [hΘ]
      change f (2 * ((q x : I) : ℝ) - 1) = f x
      simp only [f]
      rw [capCFrame_eq_of_frame_eq A hA γ hframe]
    have h2 := (capCFrame A hA γ x).det_eq_norm_mul_normalizedDet
    rw [capCFrame_toLinearMap] at h2
    change LinearMap.det (cMap A hA (γ.complexLinear x)) =
      ‖LinearMap.det (cMap A hA (γ.complexLinear x))‖ * Complex.exp ((Θ (q x) : ℂ) * Complex.I)
    rw [← Circle.coe_exp, h1]
    exact h2
  · change Θ (q x) = Θ (q (-1))
    rw [show q x = q (-1) by
      simp only [q]
      rw [Set.projIcc_of_le_left _ (by linarith), Set.projIcc_of_le_left _ (by norm_num)]]
  · change Θ (q x) = Θ (q 1)
    rw [show q x = q 1 by
      simp only [q]
      rw [Set.projIcc_of_right_le _ (by linarith), Set.projIcc_of_right_le _ (by norm_num)]]

end Angle

section ReverseLoop

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V}

theorem norm_mul_exp_of_eq {z : ℂ} {r φ : ℝ} (hr : 0 < r) (h : z = r * Complex.exp (φ * Complex.I)) :
    z = ‖z‖ * Complex.exp (φ * Complex.I) := by
  have hz : ‖z‖ = r := by
    rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  rw [hz]
  exact h

/-- **The glued loop of a cap path and its reverse has Maslov index `0`**: constant sides, input path `γ : Λ₀ → Λ₁`,
output path `capPathReverse γ : Λ₁ → Λ₀`. -/
theorem gzLoop_maslovIndex_reverse {Λ₀ Λ₁ : Submodule ℝ V} (hΛ₀ : Ω.IsLagrangian Λ₀)
    (hΛ₁ : Ω.IsLagrangian Λ₁) (γ : CapPath Ω J Λ₀ Λ₁) {rk : ℕ} (A : V ≃L[ℝ] (Fin rk → ℂ))
    (hA : ∀ v, A (capJ J v) = Complex.I • A v) {L L' : ℝ} (hL : 3 ≤ L) (hL' : 3 ≤ L')
    (Λl : TotallyRealLoop (Fin rk → ℂ))
    (hΛl : ∀ z : Circle, circlePlanes Λl z =
      (gzPlanes R γ (capPathReverse γ) (capPathRefl hΛ₀) (capPathRefl hΛ₁) L L' (z : ℂ)).map
        (A : V →ₗ[ℝ] (Fin rk → ℂ))) :
    Λl.maslovIndex = 0 := by
  have hL2 : 2 ≤ L := by linarith
  have hL2' : 2 ≤ L' := by linarith
  obtain ⟨θ, hθc, hθ, hθl, hθr⟩ := exists_capPath_angle A hA γ
  have hn1 : 0 < ‖capDet A hA γ 1‖ := norm_pos_iff.2 (capDet_ne_zero A hA γ 1)
  have hinv : LinearMap.det (cMap A hA (capPath_frameInv_complexLinear γ 1)) =
      ((‖capDet A hA γ 1‖⁻¹ : ℝ) : ℂ) * Complex.exp ((-θ 1 : ℝ) * Complex.I) := by
    rw [eq_inv_of_mul_eq_one_left (det_cMap_frameInv_mul A hA γ)]
    generalize hr : ‖capDet A hA γ 1‖ = r
    have h1 : capDet A hA γ 1 = (r : ℂ) * Complex.exp (θ 1 * Complex.I) := by
      rw [← hr]
      exact hθ 1
    rw [h1, mul_inv, ← Complex.exp_neg]
    push_cast
    ring_nf
  -- the frame of the loop
  have hframe (t : ℝ) : gzFrame R γ (capPathReverse γ) (capPathRefl hΛ₀) (capPathRefl hΛ₁) L L' t =
      γ.frame (-gzA4 R L' t) ∘L (γ.frameInv 1 ∘L (γ.frame (gzA2 R L t) ∘L
        (γ.frame (-gzA0 R L' t) ∘L γ.frameInv 1))) := by
    simp only [gzFrame, capPathReverse_frame, capPathRefl_frame, capPathRefl_frameInv,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_assoc]
  have hdet (t : I) : LinearMap.det ((gzCFrame R γ (capPathReverse γ) (capPathRefl hΛ₀)
      (capPathRefl hΛ₁) L L' A hA t).toLinearEquiv : (Fin rk → ℂ) →ₗ[ℂ] (Fin rk → ℂ)) =
      ‖LinearMap.det ((gzCFrame R γ (capPathReverse γ) (capPathRefl hΛ₀)
        (capPathRefl hΛ₁) L L' A hA t).toLinearEquiv : (Fin rk → ℂ) →ₗ[ℂ] (Fin rk → ℂ))‖ *
        Complex.exp (((θ (-gzA4 R L' t) + θ (gzA2 R L t) + θ (-gzA0 R L' t) - 2 * θ 1 : ℝ) : ℂ) *
          Complex.I) := by
    have hlin : ((gzCFrame R γ (capPathReverse γ) (capPathRefl hΛ₀) (capPathRefl hΛ₁) L L' A hA
        t).toLinearEquiv : (Fin rk → ℂ) →ₗ[ℂ] (Fin rk → ℂ)) =
        cMap A hA (γ.complexLinear (-gzA4 R L' t)) ∘ₗ
          (cMap A hA (capPath_frameInv_complexLinear γ 1) ∘ₗ
            (cMap A hA (γ.complexLinear (gzA2 R L t)) ∘ₗ (cMap A hA (γ.complexLinear (-gzA0 R L' t)) ∘ₗ
              cMap A hA (capPath_frameInv_complexLinear γ 1)))) := by
      refine LinearMap.ext fun x ↦ ?_
      change A (gzFrame R γ (capPathReverse γ) (capPathRefl hΛ₀) (capPathRefl hΛ₁) L L' t
        (A.symm x)) = _
      rw [hframe]
      simp only [cMap_apply, LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.comp_apply,
        A.symm_apply_apply]
    have hprod : LinearMap.det ((gzCFrame R γ (capPathReverse γ) (capPathRefl hΛ₀)
        (capPathRefl hΛ₁) L L' A hA t).toLinearEquiv : (Fin rk → ℂ) →ₗ[ℂ] (Fin rk → ℂ)) =
        capDet A hA γ (-gzA4 R L' t) * capDet A hA γ (gzA2 R L t) * capDet A hA γ (-gzA0 R L' t) *
          LinearMap.det (cMap A hA (capPath_frameInv_complexLinear γ 1)) ^ 2 := by
      rw [hlin]
      simp only [LinearMap.det_comp, capDet]
      ring
    have hpos : 0 < ‖capDet A hA γ (-gzA4 R L' t)‖ * ‖capDet A hA γ (gzA2 R L t)‖ *
        ‖capDet A hA γ (-gzA0 R L' t)‖ * (‖capDet A hA γ 1‖⁻¹) ^ 2 :=
      mul_pos (mul_pos (mul_pos (norm_pos_iff.2 (capDet_ne_zero A hA γ _))
        (norm_pos_iff.2 (capDet_ne_zero A hA γ _))) (norm_pos_iff.2 (capDet_ne_zero A hA γ _)))
        (pow_pos (inv_pos.2 hn1) 2)
    refine norm_mul_exp_of_eq hpos ?_
    have he : Complex.exp (((θ (-gzA4 R L' t) + θ (gzA2 R L t) + θ (-gzA0 R L' t) - 2 * θ 1 : ℝ) : ℂ) *
        Complex.I) = Complex.exp (θ (-gzA4 R L' t) * Complex.I) * Complex.exp (θ (gzA2 R L t) *
          Complex.I) * Complex.exp (θ (-gzA0 R L' t) * Complex.I) *
            Complex.exp ((-θ 1 : ℝ) * Complex.I) ^ 2 := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hprod, hinv, he]
    conv_lhs => rw [hθ (-gzA4 R L' t), hθ (gzA2 R L t), hθ (-gzA0 R L' t)]
    push_cast
    ring
  have key := sub_eq_maslovIndex_mul_pi_of_rotatedFrame Λl (outputPoint d)
    (gzCFrame R γ (capPathReverse γ) (capPathRefl hΛ₀) (capPathRefl hΛ₁) L L' A hA)
    (continuous_gzCFrame R γ (capPathReverse γ) (capPathRefl hΛ₀) (capPathRefl hΛ₁) L L' A hA)
    (circlePlanes_gzCFrame A hA hL2 hL2' Λl hΛl)
    (φ := fun t : I ↦ θ (-gzA4 R L' t) + θ (gzA2 R L t) + θ (-gzA0 R L' t) - 2 * θ 1)
    ((((hθc.comp ((continuous_gzA4 R L').neg.comp continuous_subtype_val)).add
      (hθc.comp ((continuous_gzA2 R L).comp continuous_subtype_val))).add
        (hθc.comp ((continuous_gzA0 R L').neg.comp continuous_subtype_val))).sub continuous_const)
    hdet
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero] at key
  rw [gzA4_one, gzA2_one, gzA0_one, gzA4_zero, gzA2_zero, gzA0_zero, neg_zero,
    hθr (gzIn R L (gzWb R)) (one_le_gzIn_gzWb R hL2),
    hθl (-gzOut R L' (gzWc R)) (by linarith [one_le_gzOut_gzWc R hL2']),
    hθr (-gzOut R L' (gzWd R)) (by linarith [gzOut_gzWd_le R hL2']),
    hθl (gzIn R L (gzWa R)) (gzIn_gzWa_le R hL2)] at key
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have key' : ((Λl.maslovIndex : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by
    push_cast
    apply mul_right_cancel₀ hπ
    linarith
  exact_mod_cast key'

end ReverseLoop

end JainFirst.Unconditional.Polygon.Caps.Degree
