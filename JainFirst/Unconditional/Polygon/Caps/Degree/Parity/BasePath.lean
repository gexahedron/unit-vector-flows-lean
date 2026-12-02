module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.LoopMaslov

/-!
# The base cap paths and the Maslov index of the base loop (node `cap-degree`, C1 and CD-4a)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g, proof of Lemma 11.11 and (11.21): the index of the
half-plane operator is normalized on the base pair `(J Λ, Λ)` joined by the clockwise quarter turn `exp (-(π/2) χ J)`.
For a compatible pair `(Ω, J)` and a Lagrangian `Λ`:

* `jRot J θ = cos θ + sin θ J` (`= exp (θ J)`), symplectic, `J`-linear, `jRot a ∘ jRot b = jRot (a + b)`;
* `capPathRefl hΛ : CapPath Ω J Λ Λ`, the constant path (frame `1`), with `capPathRefl_endMap = refl`;
* `basePathIn hJ hΛ : CapPath Ω J (J Λ) Λ` and `basePathOut hJ hΛ : CapPath Ω J Λ (J Λ)`, both with the frames
  `baseFrame J x = jRot J (-(π/2) · capTransition x)` (`capTransition` from `CapPath.lean`: `0` for `x ≤ -1`, `1` for
  `x ≥ 1`); `jRot J (-(π/2)) = -J` maps `J Λ ↦ Λ` and `Λ ↦ J Λ`;
* **`gzLoop_maslovIndex_base`**: for the base configuration of GZ (`σ₀ = capPathRefl (J Λ)`, `σ₁ = capPathRefl Λ`,
  `γi = basePathIn`, `γo = basePathOut`) every loop `Λl` with the circle family of `GZIdentity` has
  `μ(Λl) = -rk`: read from `ζ₀` the loop is `e^{-iπψ(t)/2} L₀` with `ψ` increasing by `2` (a rotation by `-π`).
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

section Lagrangian

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω : SymplecticForm V}

/-- An injective map preserving `Ω` maps Lagrangian subspaces to Lagrangian subspaces. -/
theorem isLagrangian_map_of_symplectic [FiniteDimensional ℝ V] {Λ : Submodule ℝ V}
    (hΛ : Ω.IsLagrangian Λ) (T : V →ₗ[ℝ] V) (hT : ∀ u v, Ω (T u) (T v) = Ω u v)
    (hinj : Function.Injective T) : Ω.IsLagrangian (Λ.map T) := by
  refine SymplecticForm.IsIsotropic.isLagrangian_of_finrank ?_ ?_
  · rw [SymplecticForm.isIsotropic_iff]
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
    rw [hT]
    exact hΛ.symplecticForm_apply_eq_zero hw hw'
  · rw [← (Submodule.equivMapOfInjective T hinj Λ).finrank_eq, hΛ.two_mul_finrank]

end Lagrangian

section Refl

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω : SymplecticForm V}
  {J : AlmostComplexStructure V}

/-- **The constant cap path** at a Lagrangian plane (frame `1`). -/
@[expose] def capPathRefl {Λ : Submodule ℝ V} (hΛ : Ω.IsLagrangian Λ) : CapPath Ω J Λ Λ where
  frame _ := ContinuousLinearMap.id ℝ V
  frameInv _ := ContinuousLinearMap.id ℝ V
  smooth := contDiff_const
  smoothInv := contDiff_const
  inv_frame _ _ := rfl
  frame_inv _ _ := rfl
  complexLinear _ _ := rfl
  left _ _ := rfl
  right _ _ := rfl
  lagrangian _ := by
    rw [ContinuousLinearMap.coe_id, Submodule.map_id]
    exact hΛ
  map_one := by rw [ContinuousLinearMap.coe_id, Submodule.map_id]

theorem capPathRefl_frame {Λ : Submodule ℝ V} (hΛ : Ω.IsLagrangian Λ) (x : ℝ) :
    (capPathRefl (J := J) hΛ).frame x = ContinuousLinearMap.id ℝ V := rfl

theorem capPathRefl_frameInv {Λ : Submodule ℝ V} (hΛ : Ω.IsLagrangian Λ) (x : ℝ) :
    (capPathRefl (J := J) hΛ).frameInv x = ContinuousLinearMap.id ℝ V := rfl

theorem capPathRefl_endMap {Λ : Submodule ℝ V} (hΛ : Ω.IsLagrangian Λ) :
    (capPathRefl (J := J) hΛ).endMap = LinearEquiv.refl ℝ Λ := by
  ext w
  rfl

end Refl

section Rotation

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V}

variable (J) in
/-- **The rotation `exp (θ J) = cos θ + sin θ J`.** -/
@[expose] def jRot (θ : ℝ) : V →L[ℝ] V :=
  Real.cos θ • ContinuousLinearMap.id ℝ V + Real.sin θ • capJ J

theorem jRot_apply (θ : ℝ) (v : V) : jRot J θ v = Real.cos θ • v + Real.sin θ • J v := rfl

theorem jRot_zero : jRot J 0 = ContinuousLinearMap.id ℝ V := by
  ext v
  simp [jRot_apply]

theorem jRot_comp (a b : ℝ) : jRot J a ∘L jRot J b = jRot J (a + b) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, jRot_apply, J.apply_add, J.apply_smul, J.apply_apply,
    Real.cos_add, Real.sin_add]
  module

theorem jRot_complexLinear (θ : ℝ) (v : V) : jRot J θ (J v) = J (jRot J θ v) := by
  simp only [jRot_apply, J.apply_add, J.apply_smul, J.apply_apply]

theorem jRot_injective (θ : ℝ) : Function.Injective (jRot J θ) := fun v w h ↦ by
  have h' := congrArg (jRot J (-θ)) h
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, jRot_comp, neg_add_cancel,
    jRot_zero] at h'
  exact h'

theorem jRot_symplectic (hJ : Ω.Compatible J) (θ : ℝ) (u v : V) :
    Ω (jRot J θ u) (jRot J θ v) = Ω u v := by
  have h1 := hJ.invariant_apply u v
  have h2 := hJ.invariant.apply_add_apply_eq_zero u v
  rw [jRot_apply, jRot_apply]
  simp only [symplectic_add_left, symplectic_add_right, symplectic_smul_left, symplectic_smul_right]
  beta_reduce at h1 h2 ⊢
  linear_combination (Real.cos θ * Real.sin θ) * h2 + (Real.sin θ ^ 2) * h1 +
    Ω u v * Real.sin_sq_add_cos_sq θ

theorem jRot_neg_pi_div_two : jRot J (-(Real.pi / 2)) = -capJ J := by
  ext v
  simp [jRot_apply]

omit [FiniteDimensional ℝ V] in
theorem J_symplectic (hJ : Ω.Compatible J) (u v : V) : Ω (J u) (J v) = Ω u v := hJ.invariant_apply u v

theorem isLagrangian_map_J (hJ : Ω.Compatible J) {Λ : Submodule ℝ V} (hΛ : Ω.IsLagrangian Λ) :
    Ω.IsLagrangian (Λ.map J.toLinearMap) :=
  isLagrangian_map_of_symplectic hΛ J.toLinearMap (J_symplectic hJ) J.injective

theorem map_jRot_neg_pi_div_two (Λ : Submodule ℝ V) :
    Λ.map (jRot J (-(Real.pi / 2)) : V →ₗ[ℝ] V) = Λ.map J.toLinearMap := by
  rw [jRot_neg_pi_div_two, ContinuousLinearMap.toLinearMap_neg, Submodule.map_neg]
  rfl

omit [FiniteDimensional ℝ V] in
theorem map_J_map_J (Λ : Submodule ℝ V) : (Λ.map J.toLinearMap).map J.toLinearMap = Λ := by
  have hJJ : J.toLinearMap ∘ₗ J.toLinearMap = -LinearMap.id := by
    ext v
    simp
  rw [← Submodule.map_comp, hJJ, Submodule.map_neg, Submodule.map_id]

variable (J) in
/-- **The frame of the base paths**: the clockwise quarter turn `exp (-(π/2) χ(x) J)`. -/
@[expose] def baseFrame (x : ℝ) : V →L[ℝ] V := jRot J (-(Real.pi / 2) * capTransition x)

theorem baseFrame_contDiff : ContDiff ℝ ∞ (baseFrame (V := V) J) := by
  have hc : ContDiff ℝ ∞ fun x ↦ -(Real.pi / 2) * capTransition x :=
    contDiff_const.mul capTransition_contDiff
  exact ((Real.contDiff_cos.comp hc).smul contDiff_const).add
    ((Real.contDiff_sin.comp hc).smul contDiff_const)

theorem baseFrame_of_le {x : ℝ} (hx : x ≤ -1) : baseFrame (V := V) J x = ContinuousLinearMap.id ℝ V := by
  rw [baseFrame, capTransition_of_le hx, mul_zero, jRot_zero]

theorem baseFrame_of_ge {x : ℝ} (hx : 1 ≤ x) : baseFrame (V := V) J x = baseFrame J 1 := by
  rw [baseFrame, baseFrame, capTransition_of_ge hx, capTransition_of_ge le_rfl]

theorem baseFrame_one : baseFrame (V := V) J 1 = jRot J (-(Real.pi / 2)) := by
  rw [baseFrame, capTransition_of_ge le_rfl, mul_one]

/-- **The base input path** `J Λ → Λ`, frames `exp (-(π/2) χ J)`. -/
@[expose] def basePathIn (hJ : Ω.Compatible J) {Λ : Submodule ℝ V} (hΛ : Ω.IsLagrangian Λ) :
    CapPath Ω J (Λ.map J.toLinearMap) Λ :=
  ofFrame (baseFrame J) baseFrame_contDiff (fun x ↦ jRot_injective _)
    (fun x v ↦ jRot_complexLinear _ v) (fun x hx ↦ baseFrame_of_le hx) (fun x hx ↦ baseFrame_of_ge hx)
    (fun x ↦ isLagrangian_map_of_symplectic (isLagrangian_map_J hJ hΛ) _ (jRot_symplectic hJ _)
      (jRot_injective _))
    (by rw [baseFrame_one, map_jRot_neg_pi_div_two, map_J_map_J])

/-- **The base output path** `Λ → J Λ`, the same frames on the start plane `Λ`. -/
@[expose] def basePathOut (hJ : Ω.Compatible J) {Λ : Submodule ℝ V} (hΛ : Ω.IsLagrangian Λ) :
    CapPath Ω J Λ (Λ.map J.toLinearMap) :=
  ofFrame (baseFrame J) baseFrame_contDiff (fun x ↦ jRot_injective _)
    (fun x v ↦ jRot_complexLinear _ v) (fun x hx ↦ baseFrame_of_le hx) (fun x hx ↦ baseFrame_of_ge hx)
    (fun x ↦ isLagrangian_map_of_symplectic hΛ _ (jRot_symplectic hJ _) (jRot_injective _))
    (by rw [baseFrame_one, map_jRot_neg_pi_div_two])

theorem basePathIn_frame (hJ : Ω.Compatible J) {Λ : Submodule ℝ V} (hΛ : Ω.IsLagrangian Λ) (x : ℝ) :
    (basePathIn hJ hΛ).frame x = baseFrame J x := rfl

theorem basePathOut_frame (hJ : Ω.Compatible J) {Λ : Submodule ℝ V} (hΛ : Ω.IsLagrangian Λ) (x : ℝ) :
    (basePathOut hJ hΛ).frame x = baseFrame J x := rfl

/-- The base input path is the image of the base output path under `J`: `J (exp(θJ) Λ) = exp(θJ) (J Λ)`. -/
theorem basePathIn_plane (hJ : Ω.Compatible J) {Λ : Submodule ℝ V} (hΛ : Ω.IsLagrangian Λ) (x : ℝ) :
    (basePathIn hJ hΛ).plane x = ((basePathOut hJ hΛ).plane x).map (capJ J : V →ₗ[ℝ] V) := by
  change (Λ.map J.toLinearMap).map (baseFrame J x : V →ₗ[ℝ] V) =
    (Λ.map (baseFrame J x : V →ₗ[ℝ] V)).map (capJ J : V →ₗ[ℝ] V)
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  ext v
  exact (jRot_complexLinear _ v)

end Rotation

/-! ### The parameters of the frame at the two ends -/

section Ends

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

theorem gzA0_zero (L' : ℝ) : gzA0 R L' 0 = 0 := by
  rw [gzA0, clampIcc_of_mem ⟨le_rfl, (gzTc_pos R).le⟩, gzOutT_zero]

theorem gzA0_one (L' : ℝ) : gzA0 R L' 1 = gzOut R L' (gzWc R) := by
  rw [gzA0, clampIcc_of_ge (gzTc_pos R).le
    ((gzTc_lt_gzTa R).trans ((gzTa_lt_gzTb R).trans ((gzTb_lt_gzTd R).trans (gzTd_lt_one R)))).le,
    gzOutT_gzTc]

theorem gzA2_zero (L : ℝ) : gzA2 R L 0 = gzIn R L (gzWa R) := by
  rw [gzA2, clampIcc_of_le (gzTa_lt_gzTb R).le ((gzTc_pos R).trans (gzTc_lt_gzTa R)).le, gzInT_gzTau]

theorem gzA2_one (L : ℝ) : gzA2 R L 1 = gzIn R L (gzWb R) := by
  rw [gzA2, clampIcc_of_ge (gzTa_lt_gzTb R).le ((gzTb_lt_gzTd R).trans (gzTd_lt_one R)).le,
    gzInT_gzTau]

theorem gzA4_zero (L' : ℝ) : gzA4 R L' 0 = gzOut R L' (gzWd R) := by
  rw [gzA4, clampIcc_of_le (gzTd_lt_one R).le
    ((gzTc_pos R).trans ((gzTc_lt_gzTa R).trans ((gzTa_lt_gzTb R).trans (gzTb_lt_gzTd R)))).le,
    gzOutT_gzTd]

theorem gzA4_one (L' : ℝ) : gzA4 R L' 1 = 0 := by
  rw [gzA4, clampIcc_of_mem ⟨(gzTd_lt_one R).le, le_rfl⟩, gzOutT_one]

end Ends

/-! ### The base loop -/

section BaseLoop

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V}

/-- The rotation angle of the frame of the base loop. -/
@[expose] def gzBaseAngle (L L' t : ℝ) : ℝ :=
  -(Real.pi / 2) * (capTransition (gzA4 R L' t) + (capTransition (gzA2 R L t) +
    capTransition (gzA0 R L' t)))

theorem continuous_gzBaseAngle (L L' : ℝ) : Continuous (gzBaseAngle R L L') :=
  continuous_const.mul ((capTransition_contDiff.continuous.comp (continuous_gzA4 R L')).add
    ((capTransition_contDiff.continuous.comp (continuous_gzA2 R L)).add
      (capTransition_contDiff.continuous.comp (continuous_gzA0 R L'))))

/-- **The frame of the base loop is the rotation by `gzBaseAngle`.** -/
theorem gzFrame_base (hJ : Ω.Compatible J) {Λ : Submodule ℝ V} (hΛ : Ω.IsLagrangian Λ) (L L' t : ℝ) :
    gzFrame R (basePathIn hJ hΛ) (basePathOut hJ hΛ) (capPathRefl (isLagrangian_map_J hJ hΛ))
      (capPathRefl hΛ) L L' t = jRot J (gzBaseAngle R L L' t) := by
  simp only [gzFrame, basePathOut_frame, basePathIn_frame, capPathRefl_frame, capPathRefl_frameInv,
    baseFrame, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, jRot_comp, gzBaseAngle]
  congr 1
  ring

theorem conjReal_jRot {rk : ℕ} (A : V ≃L[ℝ] (Fin rk → ℂ)) (hA : ∀ v, A (capJ J v) = Complex.I • A v)
    (θ : ℝ) (x : Fin rk → ℂ) : conjReal A (jRot J θ) x = Complex.exp (θ * Complex.I) • x := by
  rw [conjReal_apply, jRot_apply, map_add, map_smul, map_smul, A.apply_symm_apply]
  have h := hA (A.symm x)
  rw [A.apply_symm_apply] at h
  change _ + Real.sin θ • A (capJ J (A.symm x)) = _
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, add_smul, mul_smul,
    Complex.coe_smul, Complex.coe_smul]

/-- **Base value (R4 of `research/agents/cap_degree/STATE.md`)**: for the base configuration of GZ (`σ₀`, `σ₁` constant
at `J Λ` and `Λ`, `γi = basePathIn : J Λ → Λ`, `γo = basePathOut : Λ → J Λ`, both with frames `exp (-(π/2) χ J)`), every
loop with the circle family of `GZIdentity` has Maslov index `-rk` (a rotation by `-π`). -/
theorem gzLoop_maslovIndex_base (hJ : Ω.Compatible J) {Λ : Submodule ℝ V} (hΛ : Ω.IsLagrangian Λ)
    {rk : ℕ} (A : V ≃L[ℝ] (Fin rk → ℂ)) (hA : ∀ v, A (capJ J v) = Complex.I • A v) {L L' : ℝ}
    (hL : 3 ≤ L) (hL' : 3 ≤ L') (Λl : TotallyRealLoop (Fin rk → ℂ))
    (hΛl : ∀ z : Circle, circlePlanes Λl z =
      (gzPlanes R (basePathIn hJ hΛ) (basePathOut hJ hΛ) (capPathRefl (isLagrangian_map_J hJ hΛ))
        (capPathRefl hΛ) L L' (z : ℂ)).map (A : V →ₗ[ℝ] (Fin rk → ℂ))) :
    Λl.maslovIndex = -(rk : ℤ) := by
  have hL2 : 2 ≤ L := by linarith
  have hL2' : 2 ≤ L' := by linarith
  set γi := basePathIn hJ hΛ
  set γo := basePathOut hJ hΛ
  set σ₀ := capPathRefl (J := J) (isLagrangian_map_J hJ hΛ)
  set σ₁ := capPathRefl (J := J) hΛ
  have hframe (t : I) : ((gzCFrame R γi γo σ₀ σ₁ L L' A hA t).toLinearEquiv :
      (Fin rk → ℂ) →ₗ[ℂ] (Fin rk → ℂ)) =
      Complex.exp (gzBaseAngle R L L' t * Complex.I) • LinearMap.id := by
    refine LinearMap.ext fun x ↦ ?_
    change conjReal A (gzFrame R γi γo σ₀ σ₁ L L' t) x = _
    rw [gzFrame_base R hJ hΛ, conjReal_jRot A hA]
    rfl
  have hdet (t : I) : LinearMap.det ((gzCFrame R γi γo σ₀ σ₁ L L' A hA t).toLinearEquiv :
      (Fin rk → ℂ) →ₗ[ℂ] (Fin rk → ℂ)) =
      ‖LinearMap.det ((gzCFrame R γi γo σ₀ σ₁ L L' A hA t).toLinearEquiv :
        (Fin rk → ℂ) →ₗ[ℂ] (Fin rk → ℂ))‖ *
        Complex.exp (((rk : ℝ) * gzBaseAngle R L L' t : ℝ) * Complex.I) := by
    have he : LinearMap.det ((gzCFrame R γi γo σ₀ σ₁ L L' A hA t).toLinearEquiv :
        (Fin rk → ℂ) →ₗ[ℂ] (Fin rk → ℂ)) =
        Complex.exp (((rk : ℝ) * gzBaseAngle R L L' t : ℝ) * Complex.I) := by
      rw [hframe, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun,
        ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [he, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul]
  have key := sub_eq_maslovIndex_mul_pi_of_rotatedFrame Λl (outputPoint d)
    (gzCFrame R γi γo σ₀ σ₁ L L' A hA) (continuous_gzCFrame R γi γo σ₀ σ₁ L L' A hA)
    (circlePlanes_gzCFrame A hA hL2 hL2' Λl hΛl)
    (φ := fun t ↦ (rk : ℝ) * gzBaseAngle R L L' t)
    (continuous_const.mul ((continuous_gzBaseAngle R L L').comp continuous_subtype_val)) hdet
  have h1 : gzBaseAngle R L L' ((1 : I) : ℝ) = -(Real.pi / 2) * (capTransition 0 + 2) := by
    rw [Set.Icc.coe_one, gzBaseAngle, gzA4_one, gzA2_one, gzA0_one,
      capTransition_of_ge (one_le_gzIn_gzWb R hL2), capTransition_of_ge (one_le_gzOut_gzWc R hL2')]
    ring
  have h0 : gzBaseAngle R L L' ((0 : I) : ℝ) = -(Real.pi / 2) * capTransition 0 := by
    rw [Set.Icc.coe_zero, gzBaseAngle, gzA4_zero, gzA2_zero, gzA0_zero,
      capTransition_of_le (gzOut_gzWd_le R hL2'), capTransition_of_le (gzIn_gzWa_le R hL2)]
    ring
  rw [h1, h0] at key
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have key' : ((Λl.maslovIndex : ℤ) : ℝ) = ((-(rk : ℤ) : ℤ) : ℝ) := by
    push_cast
    apply mul_right_cancel₀ hπ
    linarith
  exact_mod_cast key'

end BaseLoop

end JainFirst.Unconditional.Polygon.Caps.Degree
