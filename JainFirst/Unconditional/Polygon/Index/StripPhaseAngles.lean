module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.ReversePath
import all JainFirst.Unconditional.Polygon.Caps.Degree.Parity.ReversePath

/-! The integer Maslov readout for the four paths of strip excision. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped unitInterval

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open Floer NativeInterface NativeInterface.V2.MarkedAffineSplice Caps DiscSobolev
open AffineEndRadiiCaps

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

private theorem mul_of_detAngle {a b : ℂ} {α β : ℝ}
    (ha : a = ‖a‖ * Complex.exp (α * Complex.I))
    (hb : b = ‖b‖ * Complex.exp (β * Complex.I)) :
    a * b = ‖a * b‖ * Complex.exp (((α + β : ℝ) : ℂ) * Complex.I) := by
  rw [norm_mul, ofReal_mul, ofReal_add, add_mul, Complex.exp_add]
  conv_lhs => rw [ha, hb]
  ring

private theorem inv_of_detAngle {a : ℂ} {α : ℝ}
    (ha : a = ‖a‖ * Complex.exp (α * Complex.I)) :
    a⁻¹ = ‖a⁻¹‖ * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) := by
  rw [norm_inv, ofReal_inv, ofReal_neg, neg_mul, Complex.exp_neg]
  conv_lhs => rw [ha, mul_inv]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {Ω : SymplecticForm V} {J : AlmostComplexStructure V}
  {rk : ℕ} (e : V ≃L[ℝ] (Fin rk → ℂ)) (he : ∀ v, e (capJ J v) = Complex.I • e v)

def IsCapAngle {Λs Λe : Submodule ℝ V} (γ : CapPath Ω J Λs Λe) (θ : ℝ → ℝ) : Prop :=
  Continuous θ ∧ (∀ x, capDet e he γ x = ‖capDet e he γ x‖ * Complex.exp (θ x * Complex.I)) ∧
    (∀ x ≤ -1, θ x = θ (-1)) ∧ ∀ x ≥ 1, θ x = θ 1

/-- The positive boundary readout of strip excision adds the lower side and input
cap, subtracts the upper side, and adds the output cap in the reverse direction
from the outgoing chord's forward cap. -/
theorem gzLoop_maslovIndex_mul_pi_eq_frameAngles {m : ℕ} {d : Domain m} {hm : 1 ≤ m}
    (R : AffineEndRadii d hm)
    {Λ₀ Λ₁ Λ₀' Λ₁' : Submodule ℝ V}
    (γi : CapPath Ω J Λ₀' Λ₁') (γo : CapPath Ω J Λ₁ Λ₀)
    (σ₀ : CapPath Ω J Λ₀ Λ₀') (σ₁ : CapPath Ω J Λ₁ Λ₁')
    {L L' : ℝ} (hL : 2 ≤ L) (hL' : 2 ≤ L')
    (Λl : TotallyRealLoop (Fin rk → ℂ))
    (hΛl : ∀ z : Circle, circlePlanes Λl z =
      (gzPlanes R γi γo σ₀ σ₁ L L' z).map e.toLinearMap)
    (θi θo θ₀ θ₁ : ℝ → ℝ)
    (hi : IsCapAngle e he γi θi) (ho : IsCapAngle e he γo θo)
    (h₀ : IsCapAngle e he σ₀ θ₀) (h₁ : IsCapAngle e he σ₁ θ₁) :
    (Λl.maslovIndex : ℝ) * Real.pi =
      (θ₀ 1 - θ₀ (-1)) + (θi 1 - θi (-1)) -
        (θ₁ 1 - θ₁ (-1)) + (θo 1 - θo (-1)) := by
  let Θ (t : I) := θo (gzA4 R L' t) +
    (θ₁ (gzB3 R t) + (-θ₁ 1) + (θi (gzA2 R L t) + (θ₀ (gzB1 R t) + θo (gzA0 R L' t))))
  have hΘ : Continuous Θ := (ho.1.comp ((continuous_gzA4 R L').comp continuous_subtype_val)).add
    (((h₁.1.comp ((continuous_gzB3 R).comp continuous_subtype_val)).add continuous_const).add
      ((hi.1.comp ((continuous_gzA2 R L).comp continuous_subtype_val)).add
        ((h₀.1.comp ((continuous_gzB1 R).comp continuous_subtype_val)).add
          (ho.1.comp ((continuous_gzA0 R L').comp continuous_subtype_val)))))
  have hinv := inv_of_detAngle (h₁.2.1 1)
  have h₁inv : LinearMap.det (cMap e he (capPath_frameInv_complexLinear σ₁ 1)) =
      (capDet e he σ₁ 1)⁻¹ := eq_inv_of_mul_eq_one_left (det_cMap_frameInv_mul e he σ₁)
  have hdet (t : I) : LinearMap.det ((gzCFrame R γi γo σ₀ σ₁ L L' e he t).toLinearEquiv :
      (Fin rk → ℂ) →ₗ[ℂ] (Fin rk → ℂ)) =
      ‖LinearMap.det ((gzCFrame R γi γo σ₀ σ₁ L L' e he t).toLinearEquiv :
        (Fin rk → ℂ) →ₗ[ℂ] (Fin rk → ℂ))‖ * Complex.exp (Θ t * Complex.I) := by
    have hlin : ((gzCFrame R γi γo σ₀ σ₁ L L' e he t).toLinearEquiv :
        (Fin rk → ℂ) →ₗ[ℂ] (Fin rk → ℂ)) =
        cMap e he (γo.complexLinear (gzA4 R L' t)) ∘ₗ
          ((cMap e he (σ₁.complexLinear (gzB3 R t)) ∘ₗ
            cMap e he (capPath_frameInv_complexLinear σ₁ 1)) ∘ₗ
            (cMap e he (γi.complexLinear (gzA2 R L t)) ∘ₗ
              (cMap e he (σ₀.complexLinear (gzB1 R t)) ∘ₗ cMap e he (γo.complexLinear (gzA0 R L' t))))) := by
      apply LinearMap.ext
      intro x
      change e (gzFrame R γi γo σ₀ σ₁ L L' t (e.symm x)) = _
      simp only [gzFrame, cMap_apply, LinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [hlin]
    simp only [LinearMap.det_comp, capDet, h₁inv]
    exact mul_of_detAngle (ho.2.1 _) (mul_of_detAngle (mul_of_detAngle (h₁.2.1 _) hinv)
      (mul_of_detAngle (hi.2.1 _) (mul_of_detAngle (h₀.2.1 _) (ho.2.1 _))))
  have key := sub_eq_maslovIndex_mul_pi_of_rotatedFrame Λl (outputPoint d)
    (gzCFrame R γi γo σ₀ σ₁ L L' e he)
    (continuous_gzCFrame R γi γo σ₀ σ₁ L L' e he)
    (circlePlanes_gzCFrame e he hL hL' Λl hΛl) hΘ hdet
  have hb₀ : gzB1 R 0 = -2 := by
    rw [gzB1, clampIcc_of_le (gzTc_lt_gzTa R).le (gzTc_pos R).le, gzDepthT_gzTau, gzDepth_gzWc]
  have hb₁ : gzB1 R 1 = 2 := by
    rw [gzB1, clampIcc_of_ge (gzTc_lt_gzTa R).le
      ((gzTa_lt_gzTb R).trans ((gzTb_lt_gzTd R).trans (gzTd_lt_one R))).le,
      gzDepthT_gzTau, gzDepth_gzWa]
  have hb'₀ : gzB3 R 0 = 2 := by
    rw [gzB3, clampIcc_of_le (gzTb_lt_gzTd R).le
      ((gzTc_pos R).trans ((gzTc_lt_gzTa R).trans (gzTa_lt_gzTb R))).le, gzDepthT_gzTau, gzDepth_gzWb]
  have hb'₁ : gzB3 R 1 = -2 := by
    rw [gzB3, clampIcc_of_ge (gzTb_lt_gzTd R).le (gzTd_lt_one R).le, gzDepthT_gzTau, gzDepth_gzWd]
  simp only [Θ, Set.Icc.coe_one, Set.Icc.coe_zero, hb₀, hb₁, hb'₀, hb'₁, gzA0_zero, gzA0_one,
    gzA2_zero, gzA2_one, gzA4_zero, gzA4_one, h₀.2.2.1 (-2) (by norm_num),
    h₀.2.2.2 2 (by norm_num), h₁.2.2.1 (-2) (by norm_num), h₁.2.2.2 2 (by norm_num),
    hi.2.2.1 _ (gzIn_gzWa_le R hL), hi.2.2.2 _ (one_le_gzIn_gzWb R hL),
    ho.2.2.1 _ (gzOut_gzWd_le R hL'), ho.2.2.2 _ (one_le_gzOut_gzWc R hL')] at key
  linarith

end JainFirst.Unconditional.Polygon.Caps.Degree



namespace JainFirst.Floer

private def linearPhasePath (f : C(Circle, Circle)) (a b : ℝ) :
    Path (f (Circle.exp a)) (f (Circle.exp b)) where
  toFun t := f (Circle.exp (a + (b - a) * (t : ℝ)))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- A positively ordered four-arc partition of the circle reads the degree as
its four angle increments. Only the endpoints of the arc parameters enter. -/
theorem degree_mul_two_pi_eq_four_arc_angles (f : C(Circle, Circle))
    {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ a + 2 * Real.pi)
    (θ₀ θ₁ θ₂ θ₃ : I → ℝ)
    (h₀ : Continuous θ₀) (h₁ : Continuous θ₁) (h₂ : Continuous θ₂) (h₃ : Continuous θ₃)
    (hE₀ : ∀ t, Circle.exp (θ₀ t) = f (Circle.exp (a + (b - a) * (t : ℝ))))
    (hE₁ : ∀ t, Circle.exp (θ₁ t) = f (Circle.exp (b + (c - b) * (t : ℝ))))
    (hE₂ : ∀ t, Circle.exp (θ₂ t) = f (Circle.exp (c + (d - c) * (t : ℝ))))
    (hE₃ : ∀ t, Circle.exp (θ₃ t) = f (Circle.exp (d + (a + 2 * Real.pi - d) * (t : ℝ)))) :
    (Circle.degree f.toBasedLoop : ℝ) * (2 * Real.pi) =
      (θ₀ 1 - θ₀ 0) + (θ₁ 1 - θ₁ 0) + (θ₂ 1 - θ₂ 0) + (θ₃ 1 - θ₃ 0) := by
  let p : Path (f (Circle.exp a)) (f (Circle.exp a)) :=
    { toFun := fun t ↦ f (Circle.exp (a + 2 * Real.pi * (t : ℝ)))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp [Circle.exp_add, Circle.exp_two_pi] }
  have hD : Circle.degree f.toBasedLoop = Circle.degree p := by
    let H : C(I × I, Circle) := ⟨fun q ↦ f (Circle.exp ((q.1 : ℝ) * a + 2 * Real.pi * (q.2 : ℝ))),
      by fun_prop⟩
    refine Circle.degree_eq_of_homotopy _ _ H (fun t ↦ ?_) (fun t ↦ ?_) (fun s ↦ ?_)
    · rw [ContinuousMap.toBasedLoop_apply]
      change f (Circle.exp (((0 : I) : ℝ) * a + 2 * Real.pi * (t : ℝ))) = f (unitToCircle t)
      simp [unitToCircle_apply]
    · change f (Circle.exp (((1 : I) : ℝ) * a + 2 * Real.pi * (t : ℝ))) = p t
      simp [p]
    · simp [H, Circle.exp_add, Circle.exp_two_pi]
  obtain ⟨Θ, hΘ⟩ := Circle.exists_lift p
  let ρ (x : ℝ) : I := projIcc 0 1 zero_le_one ((x - a) / (2 * Real.pi))
  have hρ : Continuous ρ := continuous_projIcc.comp ((continuous_id.sub continuous_const).div_const _)
  have hρval {x : ℝ} (hx₀ : a ≤ x) (hx₁ : x ≤ a + 2 * Real.pi) :
      (ρ x : ℝ) = (x - a) / (2 * Real.pi) := by
    have hπ : 0 < 2 * Real.pi := by positivity
    exact (projIcc_of_mem zero_le_one
      ⟨div_nonneg (sub_nonneg.mpr hx₀) hπ.le, (div_le_one hπ).2 (by linarith)⟩ |> congrArg Subtype.val)
  have hρ₀ : ρ a = 0 := Subtype.ext (by rw [hρval le_rfl (by linarith [Real.pi_pos])]; simp)
  have hρ₁ : ρ (a + 2 * Real.pi) = 1 := by
    apply Subtype.ext
    have hπ : 0 < 2 * Real.pi := by positivity
    rw [hρval (by linarith) le_rfl, add_sub_cancel_left, div_self hπ.ne']
    rfl
  have hAngle (x y : ℝ) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ a + 2 * Real.pi) :
      Circle.angleChange (linearPhasePath f x y) = Θ (ρ y) - Θ (ρ x) := by
    let q (t : I) := x + (y - x) * (t : ℝ)
    have hq : Continuous q := continuous_const.add (continuous_const.mul continuous_subtype_val)
    rw [Circle.angleChange_eq_sub _ (θ := fun t ↦ Θ (ρ (q t))) (Θ.continuous.comp (hρ.comp hq)) ?_]
    · simp [q]
    · intro t
      rw [hΘ]
      change f (Circle.exp (a + 2 * Real.pi * (ρ (q t) : ℝ))) = f (Circle.exp (q t))
      have ht₀ := mul_nonneg (sub_nonneg.mpr hxy) t.property.1
      have ht₁ := mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr hxy)
      change (y - x) * (t : ℝ) ≤ (y - x) * 1 at ht₁
      rw [mul_one] at ht₁
      have hxq : a ≤ q t := by dsimp only [q]; linarith
      have hyq : q t ≤ a + 2 * Real.pi := by dsimp only [q]; linarith
      rw [hρval hxq hyq, mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]
      congr 2
      ring
  rw [hD, ← Circle.angleChange_eq_degree_mul, Circle.angleChange_eq_sub p Θ.continuous hΘ]
  have hInc₀ := Circle.angleChange_eq_sub (linearPhasePath f a b) h₀ hE₀
  have hInc₁ := Circle.angleChange_eq_sub (linearPhasePath f b c) h₁ hE₁
  have hInc₂ := Circle.angleChange_eq_sub (linearPhasePath f c d) h₂ hE₂
  have hInc₃ := Circle.angleChange_eq_sub (linearPhasePath f d (a + 2 * Real.pi)) h₃ hE₃
  rw [hAngle a b le_rfl hab (hbc.trans (hcd.trans hd))] at hInc₀
  rw [hAngle b c hab hbc (hcd.trans hd)] at hInc₁
  rw [hAngle c d (hab.trans hbc) hcd hd] at hInc₂
  rw [hAngle d (a + 2 * Real.pi) (hab.trans (hbc.trans hcd)) hd le_rfl] at hInc₃
  rw [hρ₀] at hInc₀
  rw [hρ₁] at hInc₃
  linarith

end JainFirst.Floer

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open Floer NativeInterface NativeInterface.V2.MarkedAffineSplice Caps DiscSobolev
open AffineEndRadiiCaps

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {Ω : SymplecticForm V} {J : AlmostComplexStructure V}
  {rk : ℕ} (e : V ≃L[ℝ] (Fin rk → ℂ)) (he : ∀ v, e (capJ J v) = Complex.I • e v)

/-- Exact positive boundary orientation of strip excision. A phase with the
four readouts of the same capped paths has the Maslov degree of the GZ loop. -/
theorem gzLoop_maslovIndex_eq_degree_of_four_arc_readout {m : ℕ} {d : Domain m} {hm : 1 ≤ m}
    (R : AffineEndRadii d hm)
    {Λ₀ Λ₁ Λ₀' Λ₁' : Submodule ℝ V}
    (γi : CapPath Ω J Λ₀' Λ₁') (γo : CapPath Ω J Λ₁ Λ₀)
    (σ₀ : CapPath Ω J Λ₀ Λ₀') (σ₁ : CapPath Ω J Λ₁ Λ₁')
    {L L' : ℝ} (hL : 2 ≤ L) (hL' : 2 ≤ L')
    (Λl : TotallyRealLoop (Fin rk → ℂ))
    (hΛl : ∀ z : Circle, circlePlanes Λl z =
      (gzPlanes R γi γo σ₀ σ₁ L L' z).map e.toLinearMap)
    (θi θo θ₀ θ₁ : ℝ → ℝ)
    (hi : IsCapAngle e he γi θi) (ho : IsCapAngle e he γo θo)
    (h₀ : IsCapAngle e he σ₀ θ₀) (h₁ : IsCapAngle e he σ₁ θ₁)
    (f : C(Circle, Circle))
    {a b c d' : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d') (hd : d' ≤ a + 2 * Real.pi)
    (τ₀ τ₁ τ₂ τ₃ : C(I, ℝ))
    (hτ₀ : τ₀ 0 = 1 ∧ τ₀ 1 = -1) (hτ₁ : τ₁ 0 = -1 ∧ τ₁ 1 = 1)
    (hτ₂ : τ₂ 0 = -1 ∧ τ₂ 1 = 1) (hτ₃ : τ₃ 0 = -1 ∧ τ₃ 1 = 1)
    (α₀ α₁ α₂ α₃ : ℝ)
    (hE₀ : ∀ t, Circle.exp (2 * θ₁ (τ₀ t) + α₀) = f (Circle.exp (a + (b - a) * (t : ℝ))))
    (hE₁ : ∀ t, Circle.exp (2 * θo (τ₁ t) + α₁) = f (Circle.exp (b + (c - b) * (t : ℝ))))
    (hE₂ : ∀ t, Circle.exp (2 * θ₀ (τ₂ t) + α₂) = f (Circle.exp (c + (d' - c) * (t : ℝ))))
    (hE₃ : ∀ t, Circle.exp (2 * θi (τ₃ t) + α₃) =
      f (Circle.exp (d' + (a + 2 * Real.pi - d') * (t : ℝ)))) :
    Λl.maslovIndex = Circle.degree f.toBasedLoop := by
  have h := gzLoop_maslovIndex_mul_pi_eq_frameAngles e he R γi γo σ₀ σ₁ hL hL' Λl hΛl
    θi θo θ₀ θ₁ hi ho h₀ h₁
  have h' := degree_mul_two_pi_eq_four_arc_angles f hab hbc hcd hd
    (fun t ↦ 2 * θ₁ (τ₀ t) + α₀) (fun t ↦ 2 * θo (τ₁ t) + α₁)
    (fun t ↦ 2 * θ₀ (τ₂ t) + α₂) (fun t ↦ 2 * θi (τ₃ t) + α₃)
    ((h₁.1.comp τ₀.continuous).const_mul 2 |>.add continuous_const)
    ((ho.1.comp τ₁.continuous).const_mul 2 |>.add continuous_const)
    ((h₀.1.comp τ₂.continuous).const_mul 2 |>.add continuous_const)
    ((hi.1.comp τ₃.continuous).const_mul 2 |>.add continuous_const)
    hE₀ hE₁ hE₂ hE₃
  simp only [hτ₀.1, hτ₀.2, hτ₁.1, hτ₁.2, hτ₂.1, hτ₂.2, hτ₃.1, hτ₃.2] at h'
  have heq : (Λl.maslovIndex : ℝ) = (Circle.degree f.toBasedLoop : ℝ) := by
    apply mul_right_cancel₀ (by positivity : 2 * Real.pi ≠ 0)
    linear_combination 2 * h - h'
  exact_mod_cast heq

end JainFirst.Unconditional.Polygon.Caps.Degree
