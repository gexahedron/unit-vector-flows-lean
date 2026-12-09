module

public import JainFirst.DiscSplitMaslov
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Path
import all JainFirst.DiscSplitMaslov
import all TauCeti.LinearAlgebra.TotallyReal.Maslov.Path
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Positive rotations in diagonal chord coordinates

In coordinates in which a transverse pair is `ℝⁿ` and
`diag (exp (i θⱼ)) ℝⁿ`, with `0 < θⱼ < π`, the positive cap rotates each coordinate
through `θⱼ`. The complementary positive cap rotates from `θⱼ` to `π`. Their frames
are isometries, their endpoint planes agree, and their concatenation has Maslov
index `n`. This computes the rank contribution of the two positive rotations.

These are actual paths of planes, with explicit frames and transversality proofs.
Choosing such coordinates for the tangent planes of a manifold chord, and constructing
the half-disc Sobolev excision maps, are separate from this finite-dimensional result.
-/

public noncomputable section

open Complex Module Real Set TauCeti
open scoped BigOperators ComplexConjugate unitInterval

namespace JainFirst.ChordCap

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι]

/-- The real coordinate plane in the finite complex coordinate space. -/
def realPlane (ι : Type*) : Submodule ℝ (ι → ℂ) :=
  Submodule.pi Set.univ fun _ ↦ Submodule.span ℝ {(1 : ℂ)}

/-- The complex diagonal frame with the specified real angles. -/
def rotationFrame (α : ι → ℝ) : (ι → ℂ) ≃L[ℂ] (ι → ℂ) :=
  ContinuousLinearEquiv.piCongrRight fun i ↦
    (LinearEquiv.smulOfNeZero ℂ ℂ (Complex.exp ((α i : ℂ) * Complex.I))
      (Complex.exp_ne_zero _)).toContinuousLinearEquiv

omit [Fintype ι] in
/-- The diagonal frame multiplies each coordinate by its unit complex phase. -/
@[simp]
theorem rotationFrame_apply (α : ι → ℝ) (v : ι → ℂ) (i : ι) :
    rotationFrame α v i = Complex.exp ((α i : ℂ) * Complex.I) * v i := by
  simp [rotationFrame]

/-- Diagonal positive rotations have no loss in the fibre norm. -/
@[simp]
theorem norm_rotationFrame (α : ι → ℝ) (v : ι → ℂ) :
    ‖rotationFrame α v‖ = ‖v‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2
    intro i
    simpa only [rotationFrame_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      using norm_le_pi_norm v i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (rotationFrame α v))).2
    intro i
    simpa only [rotationFrame_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      using norm_le_pi_norm (rotationFrame α v) i

/-- The inverse coordinates have the same norm as well. -/
@[simp]
theorem norm_rotationFrame_symm (α : ι → ℝ) (v : ι → ℂ) :
    ‖(rotationFrame α).symm v‖ = ‖v‖ := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    (norm_rotationFrame α ((rotationFrame α).symm v)).symm

/-- The frame depends continuously on its angles in the operator norm. -/
theorem continuous_rotationFrame :
    Continuous fun α : ι → ℝ ↦ (rotationFrame α : (ι → ℂ) →L[ℂ] (ι → ℂ)) := by
  classical
  let P (i : ι) : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
    (ContinuousLinearMap.single ℂ (fun _ ↦ ℂ) i).comp (ContinuousLinearMap.proj i)
  have he (α : ι → ℝ) : (rotationFrame α : (ι → ℂ) →L[ℂ] (ι → ℂ)) =
      ∑ i, Complex.exp ((α i : ℂ) * Complex.I) • P i := by
    ext v i
    simp [P, Finset.sum_apply, Pi.single_apply]
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ ↦
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_apply i)).mul continuous_const)).smul continuous_const

/-- The real coordinate plane rotated by the given angles. -/
def rotationPlane (α : ι → ℝ) : Submodule ℝ (ι → ℂ) :=
  (realPlane ι).map
    ((rotationFrame α).toLinearEquiv.toLinearMap.restrictScalars ℝ)

omit [Fintype ι] in
/-- Coordinatewise real coefficients describe precisely the rotated plane. -/
theorem mem_rotationPlane {α : ι → ℝ} {v : ι → ℂ} :
    v ∈ rotationPlane α ↔
      ∃ r : ι → ℝ, ∀ i, Complex.exp ((α i : ℂ) * Complex.I) * r i = v i := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h (i : ι) := Submodule.mem_span_singleton.1
      (Submodule.mem_pi.1 hw i (mem_univ i))
    choose r hr using h
    refine ⟨r, fun i ↦ ?_⟩
    change Complex.exp ((α i : ℂ) * Complex.I) * r i = rotationFrame α w i
    simpa only [smul_eq_mul, Complex.real_smul, mul_one, rotationFrame_apply] using
      congrArg (Complex.exp ((α i : ℂ) * Complex.I) * ·) (hr i)
  · rintro ⟨r, hr⟩
    refine ⟨fun i ↦ (r i : ℂ), Submodule.mem_pi.2 (fun i _ ↦ ?_), funext hr⟩
    exact Submodule.mem_span_singleton.2 ⟨r i, by simp⟩

omit [Fintype ι] in
/-- Every diagonal rotation is a maximal totally real plane. -/
theorem rotationPlane_maximal (α : ι → ℝ) :
    IsMaximalTotallyReal ((LinearMap.lsmul ℂ (ι → ℂ) Complex.I).restrictScalars ℝ)
      (rotationPlane α) :=
  DiscSobolev.splitRealPlane_maximal.map_linearEquiv (rotationFrame α).toLinearEquiv

omit [Fintype ι] in
/-- Zero angle gives the coordinate real plane. -/
@[simp]
theorem rotationPlane_zero : rotationPlane (0 : ι → ℝ) = realPlane ι := by
  have he : (rotationFrame (0 : ι → ℝ)).toLinearEquiv.toLinearMap.restrictScalars ℝ =
      LinearMap.id := by
    ext v i
    simp
  rw [rotationPlane, he, Submodule.map_id]

/-- Integer half-turns return every coordinate to its original real line. -/
theorem rotationPlane_pi_int (k : ι → ℤ) :
    rotationPlane (fun i ↦ π * (k i : ℝ)) = realPlane ι := by
  have he (t : I) : rotationPlane (fun i ↦ π * (k i : ℝ) * t) =
      DiscSobolev.splitRotatingLoop k t :=
    (DiscSobolev.splitRotatingPlanes_eq_map k t).symm
  calc
    rotationPlane (fun i ↦ π * (k i : ℝ)) = DiscSobolev.splitRotatingLoop k 1 := by
      simpa using he 1
    _ = DiscSobolev.splitRotatingLoop k 0 :=
      (DiscSobolev.splitRotatingLoop k).toFun_zero_eq_toFun_one.symm
    _ = rotationPlane (0 : ι → ℝ) := by
      have hzero : (fun i ↦ π * (k i : ℝ) * (0 : I)) = (0 : ι → ℝ) := by
        funext i
        simp
      rw [← he 0, hzero]
    _ = realPlane ι := rotationPlane_zero

omit [Fintype ι] in
/-- A nonzero angle strictly below a half-turn gives a transverse endpoint plane. -/
theorem rotationPlane_disjoint {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ Ioo 0 π) :
    Disjoint (rotationPlane (0 : ι → ℝ)) (rotationPlane θ) := by
  rw [Submodule.disjoint_def]
  intro v hv hθv
  obtain ⟨r, hr⟩ := mem_rotationPlane.1 hv
  obtain ⟨s, hs⟩ := mem_rotationPlane.1 hθv
  funext i
  have hvre : (v i).im = 0 := by simpa using congrArg Complex.im (hr i).symm
  have hi := congrArg Complex.im (hs i)
  have hz : s i = 0 := by
    have hsin := Real.sin_pos_of_pos_of_lt_pi (hθ i).1 (hθ i).2
    have : Real.sin (θ i) * s i = 0 := by
      simpa only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
        Complex.exp_ofReal_mul_I_im, mul_zero, zero_add, hvre] using hi
    exact (mul_eq_zero.1 this).resolve_left hsin.ne'
  simpa [hz] using (hs i).symm

omit [Fintype ι] in
/-- The endpoint pair is complementary, with no dimension or spectral premise. -/
theorem rotationPlane_isCompl {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ Ioo 0 π) :
    IsCompl (rotationPlane (0 : ι → ℝ)) (rotationPlane θ) := by
  refine ⟨rotationPlane_disjoint hθ, ?_⟩
  rw [codisjoint_iff, eq_top_iff]
  intro v _
  let s (i : ι) := (v i).im / Real.sin (θ i)
  let r (i : ι) := (v i).re - Real.cos (θ i) * s i
  refine Submodule.mem_sup.2 ⟨fun i ↦ (r i : ℂ), mem_rotationPlane.2 ⟨r, by simp⟩,
    rotationFrame θ (fun i ↦ (s i : ℂ)), mem_rotationPlane.2 ⟨s, by simp⟩, ?_⟩
  funext i
  have hsin := (Real.sin_pos_of_pos_of_lt_pi (hθ i).1 (hθ i).2).ne'
  change (r i : ℂ) + Complex.exp ((θ i : ℂ) * Complex.I) * (s i : ℂ) = v i
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.exp_ofReal_mul_I_re, Complex.ofReal_im, mul_zero, sub_zero]
    dsimp only [r]
    ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, mul_zero, zero_add]
    dsimp only [s]
    exact mul_div_cancel₀ _ hsin

/-- Rotating a real coordinate plane preserves the standard symplectic isotropy. -/
theorem rotationPlane_isotropic (α : ι → ℝ) {v w : ι → ℂ}
    (hv : v ∈ rotationPlane α) (hw : w ∈ rotationPlane α) :
    (∑ i, star (v i) * w i).im = 0 := by
  obtain ⟨r, hr⟩ := mem_rotationPlane.1 hv
  obtain ⟨s, hs⟩ := mem_rotationPlane.1 hw
  have h (i : ι) : conj (v i) * w i = (r i * s i : ℝ) := by
    rw [← hr i, ← hs i, map_mul, Complex.conj_ofReal]
    have he := Complex.norm_exp_ofReal_mul_I (α i)
    have hc : conj (Complex.exp ((α i : ℂ) * Complex.I)) *
        Complex.exp ((α i : ℂ) * Complex.I) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, he]
      norm_num
    push_cast
    calc
      _ = (conj (Complex.exp ((α i : ℂ) * Complex.I)) *
          Complex.exp ((α i : ℂ) * Complex.I)) * ((r i : ℂ) * s i) := by ring
      _ = _ := by rw [hc, one_mul]
  change (∑ i, conj (v i) * w i).im = 0
  simp_rw [h]
  simp

/-- A path of real angles gives an actual path of maximal totally real planes. -/
def rotationPath {α β : ι → ℝ} (γ : Path α β) : TotallyRealPath (ι → ℂ) where
  toFun t := rotationPlane (γ t)
  exists_frame := ⟨DiscSobolev.splitRealPlane ι, DiscSobolev.splitRealPlane_maximal,
    fun t ↦ rotationFrame (γ t), continuous_rotationFrame.comp γ.continuous, fun _ ↦ rfl⟩

/-- The positive cap in diagonal coordinates rotates from zero to the chord angles. -/
def positiveRotationPath (θ : ι → ℝ) : TotallyRealPath (ι → ℂ) :=
  rotationPath (Path.segment 0 θ)

/-- The complementary positive cap continues the rotation to a half-turn. -/
def positiveReturnPath (θ : ι → ℝ) : TotallyRealPath (ι → ℂ) :=
  rotationPath (Path.segment θ (fun _ ↦ π))

/-- The positive cap starts at the real coordinate plane. -/
@[simp]
theorem positiveRotationPath_zero (θ : ι → ℝ) :
    positiveRotationPath θ 0 = rotationPlane (0 : ι → ℝ) := by
  simp [positiveRotationPath, rotationPath]

/-- The two positive cap paths meet at exactly the chord endpoint plane. -/
@[simp]
theorem positiveRotationPath_one (θ : ι → ℝ) :
    positiveRotationPath θ 1 = rotationPlane θ := by
  simp [positiveRotationPath, rotationPath]

/-- The return cap starts at the same chord endpoint plane. -/
@[simp]
theorem positiveReturnPath_zero (θ : ι → ℝ) :
    positiveReturnPath θ 0 = rotationPlane θ := by
  simp [positiveReturnPath, rotationPath]

/-- The return cap closes at the real coordinate plane. -/
@[simp]
theorem positiveReturnPath_one (θ : ι → ℝ) :
    positiveReturnPath θ 1 = rotationPlane (0 : ι → ℝ) := by
  simpa [positiveReturnPath, rotationPath, rotationPlane_zero] using
    rotationPlane_pi_int (fun _ : ι ↦ (1 : ℤ))

private theorem det_rotationFrame (α : ι → ℝ) :
    LinearMap.det (rotationFrame α).toLinearEquiv.toLinearMap =
      Complex.exp (((∑ i, α i : ℝ) : ℂ) * Complex.I) := by
  change (LinearMap.piMap fun i ↦ ((LinearEquiv.smulOfNeZero ℂ ℂ
    (Complex.exp ((α i : ℂ) * Complex.I)) (Complex.exp_ne_zero _)) : ℂ →ₗ[ℂ] ℂ)).det = _
  rw [LinearMap.det_piMap]
  have h (i : ι) : ((LinearEquiv.smulOfNeZero ℂ ℂ
      (Complex.exp ((α i : ℂ) * Complex.I)) (Complex.exp_ne_zero _)) : ℂ →ₗ[ℂ] ℂ) =
      Complex.exp ((α i : ℂ) * Complex.I) • LinearMap.id := by ext; simp
  simp_rw [h, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_self, pow_one]
  rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

/-- A closed angle path with integral half-turn endpoints is a capped boundary loop. -/
def rotationLoop (k : ι → ℤ) (γ : Path (0 : ι → ℝ) (fun i ↦ π * (k i : ℝ))) :
    TotallyRealLoop (ι → ℂ) :=
  (rotationPath γ).toTotallyRealLoop (by
    change rotationPlane (γ 0) = rotationPlane (γ 1)
    rw [γ.source, γ.target, rotationPlane_zero, rotationPlane_pi_int])

/-- The Maslov index counts the actual half-turns of the coordinate cap paths. -/
theorem maslovIndex_rotationLoop (k : ι → ℤ)
    (γ : Path (0 : ι → ℝ) (fun i ↦ π * (k i : ℝ))) :
    (rotationLoop k γ).maslovIndex = ∑ i, k i := by
  have h := (rotationLoop k γ).sub_eq_maslovIndex_mul_pi
    (L₀ := realPlane ι) (fun t ↦ (rotationFrame (γ t)).toLinearEquiv)
    (fun _ ↦ by rfl)
    (φ := fun t ↦ ∑ i, γ t i)
    (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp γ.continuous)
    (fun t ↦ by rw [det_rotationFrame, Complex.norm_exp_ofReal_mul_I]; simp)
  simp only [γ.source, γ.target, Pi.zero_apply, Finset.sum_const_zero, sub_zero] at h
  rw [← Finset.mul_sum, ← Int.cast_sum, mul_comm] at h
  exact_mod_cast (mul_right_cancel₀ Real.pi_ne_zero h.symm)

/-- Concatenate the two positive cap paths, using the same chord angles at the seam. -/
def positiveCapLoop (θ : ι → ℝ) : TotallyRealLoop (ι → ℂ) :=
  rotationLoop (fun _ ↦ 1) ((Path.segment 0 θ).trans
    (Path.segment θ (fun _ ↦ π * ((1 : ℤ) : ℝ))))

/-- The two complementary positive caps contribute one Maslov unit per coordinate. -/
@[simp]
theorem maslovIndex_positiveCapLoop (θ : ι → ℝ) :
    (positiveCapLoop θ).maslovIndex = Fintype.card ι := by
  simpa [positiveCapLoop] using maslovIndex_rotationLoop (fun _ : ι ↦ (1 : ℤ))
    ((Path.segment 0 θ).trans (Path.segment θ (fun _ ↦ π * ((1 : ℤ) : ℝ))))

end JainFirst.ChordCap
