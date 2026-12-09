module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.MaslovFrames

/-!
# A loop of totally real planes carrying a continuous orientation has even Maslov index

Seidel, *Fukaya categories and Picard–Lefschetz theory*, Prop. 11.13 / §11h–§11l (a loop of Lagrangian planes that
carries a continuous orientation has even Maslov index); McDuff–Salamon, *J-holomorphic curves and symplectic
topology*, Appendix C.3 (the Maslov index of a loop of totally real subspaces is the degree of its phase map).

The orientation is given LOCALLY: the circle is covered by open sets `U a`, each carrying a continuous family of real
frames `f a w : ℝ^r → ℂ^r` of the planes `circlePlanes Λ w`, and on overlaps two frames differ by a real change of
positive determinant. No parametrization of the circle is used.

* `loopMat f`: the complex matrix of a real frame (column `i` is `f eᵢ`); `loopMat_comp` (`f ∘ P` has matrix
  `loopMat f · P`), `det_loopMat_ne_zero` (frames of totally real planes have complex-independent columns),
  `toLin'_loopMat_ofReal` (the complexified frame maps the real coordinate plane `loopReal r` onto `range f`);
* **`maslovIndex_even_of_orientedCover`**: the phase `θ(w) = det(loopMat f)/|det(loopMat f)|` is independent of the
  positively related frame, hence a continuous map `Circle → Circle`, and the Maslov phase of the loop is `θ²`
  (TauCeti `maslovPhase_map`), so `μ(Λ) = 2 deg θ` (`maslovIndex_eq_degree`, `Circle.degree_map_pow`).
-/

public noncomputable section

open Complex Function Module Set TauCeti JainFirst.DiscSobolev
open scoped unitInterval ComplexConjugate

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

variable {r : ℕ}

/-- The real coordinate inclusion `ℝ^r → ℂ^r`. -/
@[expose] def loopOfReal (r : ℕ) : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℂ) :=
  LinearMap.pi fun i ↦ Complex.ofRealCLM.toLinearMap ∘ₗ LinearMap.proj i

theorem loopOfReal_apply (x : Fin r → ℝ) (j : Fin r) : loopOfReal r x j = (x j : ℂ) := rfl

/-- The real coordinate plane `ℝ^r ⊆ ℂ^r`. -/
@[expose] def loopReal (r : ℕ) : Submodule ℝ (Fin r → ℂ) := LinearMap.range (loopOfReal r)

/-- **The complex matrix of a real frame**: column `i` is `f eᵢ`. -/
@[expose] def loopMat (f : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℂ)) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun j i ↦ f (Pi.single i 1) j

theorem loopMat_apply (f : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℂ)) (j i : Fin r) :
    loopMat f j i = f (Pi.single i 1) j := rfl

theorem sum_single_eq (x : Fin r → ℝ) : ∑ i, x i • (Pi.single i 1 : Fin r → ℝ) = x := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- A real frame is the complexified matrix on real vectors. -/
theorem toLin'_loopMat_ofReal (f : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℂ)) (x : Fin r → ℝ) :
    Matrix.toLin' (loopMat f) (loopOfReal r x) = f x := by
  ext j
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  conv_rhs => rw [← sum_single_eq x, map_sum]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [loopMat_apply, loopOfReal_apply, map_smul, Pi.smul_apply, Complex.real_smul, mul_comm]

/-- **The matrix of `f ∘ P`** is `loopMat f · P`. -/
theorem loopMat_comp (f : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℂ)) (P : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ)) :
    loopMat (f ∘ₗ P) = loopMat f * (LinearMap.toMatrix' P).map Complex.ofRealHom := by
  ext j i
  rw [Matrix.mul_apply, loopMat_apply, LinearMap.comp_apply]
  conv_lhs => rw [← sum_single_eq (P (Pi.single i 1)), map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, Pi.smul_apply, Complex.real_smul, loopMat_apply, Matrix.map_apply,
    LinearMap.toMatrix'_apply, mul_comm]
  rfl

theorem det_loopMat_comp (f : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℂ)) (P : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ)) :
    (loopMat (f ∘ₗ P)).det = (loopMat f).det * ((LinearMap.det P : ℝ) : ℂ) := by
  rw [loopMat_comp, Matrix.det_mul, ← LinearMap.det_toMatrix' P]
  congr 1
  have h := RingHom.map_det Complex.ofRealHom (LinearMap.toMatrix' P)
  rw [RingHom.mapMatrix_apply] at h
  rw [← h]
  rfl

/-- **A frame of a totally real plane has an invertible complex matrix.** -/
theorem det_loopMat_ne_zero {f : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℂ)} (hf : Injective f)
    (hL : IsTotallyReal ((LinearMap.lsmul ℂ (Fin r → ℂ) Complex.I).restrictScalars ℝ)
      (LinearMap.range f)) :
    (loopMat f).det ≠ 0 := by
  have hv : LinearIndependent ℝ fun i : Fin r ↦ f (Pi.single i 1) := by
    simpa [Function.comp_def] using
      (LinearIndependent.map' (Pi.basisFun ℝ (Fin r)).linearIndependent f
        (LinearMap.ker_eq_bot.2 hf))
  have hc := hL.linearIndependent_complex hv fun i ↦ LinearMap.mem_range_self f _
  have hcols : LinearIndependent ℂ (loopMat f).col := hc
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_col_iff_isUnit.1 hcols) |>.ne_zero

/-- The complexified frame as a complex-linear automorphism. -/
@[expose] def loopCx {f : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℂ)} (hf : (loopMat f).det ≠ 0) :
    (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ) :=
  LinearMap.equivOfDetNeZero (Matrix.toLin' (loopMat f)) (by rwa [LinearMap.det_toLin'])

theorem det_loopCx {f : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℂ)} (hf : (loopMat f).det ≠ 0) :
    LinearMap.det ((loopCx hf : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ)) : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ)) =
      (loopMat f).det := by
  rw [← LinearMap.det_toLin' (loopMat f)]
  rfl

/-- The complexified frame maps the real coordinate plane onto the range of the frame. -/
theorem map_loopCx {f : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℂ)} (hf : (loopMat f).det ≠ 0) :
    (loopReal r).map (((loopCx hf : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ)) :
      (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ)).restrictScalars ℝ) = LinearMap.range f := by
  rw [loopReal, ← LinearMap.range_comp]
  congr 1
  refine LinearMap.ext fun x ↦ ?_
  exact toLin'_loopMat_ofReal f x

/-! ### The unit phase -/

/-- The unit phase `d / |d|` of a complex number. -/
@[expose] def loopUnit (d : ℂ) : ℂ := d / (‖d‖ : ℂ)

theorem norm_loopUnit {d : ℂ} (hd : d ≠ 0) : ‖loopUnit d‖ = 1 := by
  rw [loopUnit, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    div_self (norm_ne_zero_iff.2 hd)]

theorem loopUnit_mul_pos (d : ℂ) {p : ℝ} (hp : 0 < p) : loopUnit (d * (p : ℂ)) = loopUnit d := by
  by_cases hd : d = 0
  · simp [loopUnit, hd]
  rw [loopUnit, loopUnit, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hd' : ((‖d‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hd
  push_cast
  field_simp

theorem loopUnit_sq {d : ℂ} (hd : d ≠ 0) : loopUnit d ^ 2 = d / conj d := by
  have hn : ((‖d‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hd
  have hc : conj d ≠ 0 := (map_ne_zero _).2 hd
  have hmul : d * conj d = ((‖d‖ : ℝ) : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rw [loopUnit, div_pow, div_eq_div_iff (pow_ne_zero 2 hn) hc, ← hmul]
  ring

theorem continuousAt_loopUnit {d : ℂ} (hd : d ≠ 0) : ContinuousAt loopUnit d := by
  have hn : ((‖d‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hd
  exact continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt hn

theorem continuous_loopMat :
    Continuous fun g : (Fin r → ℝ) →L[ℝ] (Fin r → ℂ) ↦ loopMat (g : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℂ)) := by
  refine continuous_matrix fun j i ↦ ?_
  exact (continuous_apply j).comp
    ((ContinuousLinearMap.apply ℝ (Fin r → ℂ) (Pi.single i 1 : Fin r → ℝ)).continuous)

/-! ### The parity theorem -/

section Cover

variable (Λ : TotallyRealLoop (Fin r → ℂ)) {α : Type*} (U : α → Set Circle)
  (f : α → Circle → (Fin r → ℝ) →L[ℝ] (Fin r → ℂ))

/-- The hypotheses of an oriented cover of the circle family of `Λ`. -/
structure LoopOrientedCover : Prop where
  isOpen : ∀ a, IsOpen (U a)
  cover : ∀ w, ∃ a, w ∈ U a
  continuousOn : ∀ a, ContinuousOn (f a) (U a)
  injective : ∀ a, ∀ w ∈ U a, Injective (f a w)
  range_eq : ∀ a, ∀ w ∈ U a,
    LinearMap.range (f a w : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℂ)) = circlePlanes Λ w
  pos : ∀ a b, ∀ w ∈ U a, w ∈ U b → ∃ P : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ),
    (f b w : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℂ)) = (f a w : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℂ)) ∘ₗ P ∧
      0 < LinearMap.det P

variable {Λ U f}

theorem LoopOrientedCover.det_ne_zero (h : LoopOrientedCover Λ U f) {a : α} {w : Circle}
    (hw : w ∈ U a) : (loopMat (f a w : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℂ))).det ≠ 0 := by
  refine det_loopMat_ne_zero (h.injective a w hw) ?_
  rw [h.range_eq a w hw]
  exact (circlePlanes_isMaximalTotallyReal Λ w).isTotallyReal

/-- The phase of the cover at a circle point, read in a chosen member. -/
@[expose] def LoopOrientedCover.phase (h : LoopOrientedCover Λ U f) (w : Circle) : ℂ :=
  loopUnit (loopMat (f (h.cover w).choose w : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℂ))).det

theorem LoopOrientedCover.phase_eq (h : LoopOrientedCover Λ U f) {a : α} {w : Circle}
    (hw : w ∈ U a) :
    h.phase w = loopUnit (loopMat (f a w : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℂ))).det := by
  obtain ⟨P, hP, hdet⟩ := h.pos a (h.cover w).choose w hw (h.cover w).choose_spec
  rw [LoopOrientedCover.phase, hP, det_loopMat_comp, loopUnit_mul_pos _ hdet]

theorem LoopOrientedCover.norm_phase (h : LoopOrientedCover Λ U f) (w : Circle) :
    ‖h.phase w‖ = 1 :=
  norm_loopUnit (h.det_ne_zero (h.cover w).choose_spec)

theorem LoopOrientedCover.continuous_phase (h : LoopOrientedCover Λ U f) :
    Continuous h.phase := by
  refine continuous_iff_continuousAt.2 fun w ↦ ?_
  obtain ⟨a, ha⟩ := h.cover w
  have hev : h.phase =ᶠ[nhds w]
      fun y ↦ loopUnit (loopMat (f a y : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℂ))).det :=
    Filter.eventually_of_mem ((h.isOpen a).mem_nhds ha) fun y hy ↦ h.phase_eq hy
  refine ContinuousAt.congr ?_ hev.symm
  have hf : ContinuousAt (f a) w := (h.continuousOn a).continuousAt ((h.isOpen a).mem_nhds ha)
  have h1 : ContinuousAt (fun y ↦ (loopMat (f a y : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℂ))).det) w :=
    continuous_loopMat.matrix_det.continuousAt.comp hf
  exact ContinuousAt.comp (f := fun y ↦ (loopMat (f a y : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℂ))).det)
    (continuousAt_loopUnit (h.det_ne_zero ha)) h1

/-- The phase as a continuous map of the circle to itself. -/
@[expose] def LoopOrientedCover.phaseMap (h : LoopOrientedCover Λ U f) : C(Circle, Circle) where
  toFun w := { val := h.phase w, property := mem_sphere_zero_iff_norm.2 (h.norm_phase w) }
  continuous_toFun := (h.continuous_phase).subtype_mk _

theorem LoopOrientedCover.coe_phaseMap (h : LoopOrientedCover Λ U f) (w : Circle) :
    ((h.phaseMap w : Circle) : ℂ) = h.phase w := rfl

/-- **The Maslov phase of the loop is the square of the cover phase.** -/
theorem LoopOrientedCover.maslovPhase_eq (h : LoopOrientedCover Λ U f)
    (hL₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ (Fin r → ℂ) Complex.I).restrictScalars ℝ) (loopReal r))
    (t : I) : hL₀.maslovPhase (Λ.isMaximalTotallyReal t) = h.phase (unitToCircle t) ^ 2 := by
  obtain ⟨a, ha⟩ := h.cover (unitToCircle t)
  have hd := h.det_ne_zero ha
  have hΛ : Λ t = (loopReal r).map
      (((loopCx hd : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ)) : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ)).restrictScalars ℝ) := by
    rw [map_loopCx, h.range_eq a _ ha, circlePlanes_unitToCircle]
  rw [hL₀.maslovPhase_congr (Λ.isMaximalTotallyReal t) (hL₀.map_linearEquiv (loopCx hd)) hΛ,
    hL₀.maslovPhase_map, det_loopCx, h.phase_eq ha, loopUnit_sq hd]

/-- **Seidel, Prop. 11.13: a loop of totally real planes with a continuous orientation has even
Maslov index.** -/
theorem maslovIndex_even_of_orientedCover (h : LoopOrientedCover Λ U f) : Even Λ.maslovIndex := by
  obtain ⟨a, ha⟩ := h.cover (unitToCircle 0)
  have hd := h.det_ne_zero ha
  have hL₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ (Fin r → ℂ) Complex.I).restrictScalars ℝ)
      (loopReal r) := by
    refine (circlePlanes_isMaximalTotallyReal Λ (unitToCircle 0)).of_map_linearEquiv (loopCx hd) ?_
    rw [map_loopCx, h.range_eq a _ ha]
  let ϑ : Path (h.phaseMap (unitToCircle 0)) (h.phaseMap (unitToCircle 0)) :=
    { toFun := fun t ↦ h.phaseMap (unitToCircle t)
      continuous_toFun := h.phaseMap.continuous.comp unitToCircle.continuous
      source' := rfl
      target' := by
        show h.phaseMap (unitToCircle 1) = h.phaseMap (unitToCircle 0)
        rw [unitToCircle_one, unitToCircle_zero] }
  have hμ := Λ.maslovIndex_eq_degree hL₀ (ϑ.map (continuous_pow 2)) fun t ↦ by
    rw [h.maslovPhase_eq hL₀ t]
    simp [ϑ, LoopOrientedCover.coe_phaseMap]
  rw [hμ, Circle.degree_map_pow]
  exact ⟨Circle.degree ϑ, by push_cast; ring⟩

end Cover

end JainFirst.Unconditional.Polygon.Caps.Degree
