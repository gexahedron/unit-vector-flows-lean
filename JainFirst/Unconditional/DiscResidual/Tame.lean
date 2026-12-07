module

public import JainFirst.Native.NativeDiscFacePreglueCompactification
public import JainFirst.NativeInterface.V2.Strips
public import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv

/-!
# The datum's own metric on target tangent vectors

A strip datum `A : StripData form` carries `tame` and `invariant`. At every time `t` this is a
metric on each tangent space,
`tameNormSq A t x v = form.eval₂ x v (J_t(x) v)`, with no chart, frame or auxiliary metric.

* `tameNormSq`, `tameNorm`, `residualNorm` (deliverable D1).
* Nonnegativity, definiteness, homogeneity, invariance under `J_t`, the symmetric bilinear
  form `tameBilin`, Cauchy–Schwarz and the triangle inequality.
* `contMDiff_tameBilin`, `contMDiff_tameNormSq`: along smooth tangent fields over a smooth
  base map and a smooth time, both are smooth real functions.
-/

@[expose] public noncomputable section

open Bundle Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscResidual

open JainFirst.Floer JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The datum's symmetric bilinear form `g_t(u, w) = ω(u, J_t w)` on `T_x M`. -/
def tameBilin (A : StripData form) (t : ℝ) (x : M) (u w : TangentSpace I x) : ℝ :=
  form.eval₂ x u (A.complexStructure.tangentEndomorphism (t, x) w)

/-- The squared norm of the datum's own metric at time `t`. -/
def tameNormSq (A : StripData form) (t : ℝ) (x : M) (v : TangentSpace I x) : ℝ :=
  form.eval₂ x v (A.complexStructure.tangentEndomorphism (t, x) v)

/-- The norm of the datum's own metric at time `t`. -/
def tameNorm (A : StripData form) (t : ℝ) (x : M) (v : TangentSpace I x) : ℝ :=
  Real.sqrt (tameNormSq A t x v)

/-- The pointwise size of the original strip residual, measured in the datum's metric at the
strip time of the point. -/
def residualNorm (A : StripData form) (m : C(ChordInterval × ChordInterval, M))
    (z : ℝ × ℝ) : ℝ :=
  tameNorm A z.2 (stripMap m z) (stripResidual A m z)

variable (A : StripData form) (t : ℝ) (x : M)

theorem tameBilin_self (v : TangentSpace I x) : tameBilin A t x v v = tameNormSq A t x v := rfl

theorem tameNormSq_zero : tameNormSq A t x 0 = 0 := by
  simp only [tameNormSq, map_zero]
  exact SmoothBundleForm.eval₂_zero_left _ _ _

theorem tameNormSq_nonneg (v : TangentSpace I x) : 0 ≤ tameNormSq A t x v := by
  by_cases hv : v = 0
  · rw [hv, tameNormSq_zero]
  · exact (A.tame t x v hv).le

theorem tameNormSq_pos {v : TangentSpace I x} (hv : v ≠ 0) : 0 < tameNormSq A t x v :=
  A.tame t x v hv

theorem tameNormSq_eq_zero_iff (v : TangentSpace I x) : tameNormSq A t x v = 0 ↔ v = 0 := by
  constructor
  · intro h
    by_contra hv
    exact (tameNormSq_pos A t x hv).ne' h
  · rintro rfl
    exact tameNormSq_zero A t x

theorem tameNorm_nonneg (v : TangentSpace I x) : 0 ≤ tameNorm A t x v := Real.sqrt_nonneg _

theorem tameNorm_sq (v : TangentSpace I x) : tameNorm A t x v ^ 2 = tameNormSq A t x v :=
  Real.sq_sqrt (tameNormSq_nonneg A t x v)

theorem tameNorm_zero : tameNorm A t x 0 = 0 := by
  rw [tameNorm, tameNormSq_zero, Real.sqrt_zero]

theorem tameBilin_add_left (u u' w : TangentSpace I x) :
    tameBilin A t x (u + u') w = tameBilin A t x u w + tameBilin A t x u' w :=
  SmoothBundleForm.eval₂_add_left _ _ _ _ _

theorem tameBilin_add_right (u w w' : TangentSpace I x) :
    tameBilin A t x u (w + w') = tameBilin A t x u w + tameBilin A t x u w' := by
  simp only [tameBilin, map_add]
  exact SmoothBundleForm.eval₂_add_right _ _ _ _ _

theorem tameBilin_smul_left (c : ℝ) (u w : TangentSpace I x) :
    tameBilin A t x (c • u) w = c * tameBilin A t x u w :=
  SmoothBundleForm.eval₂_smul_left _ _ _ _ _

theorem tameBilin_smul_right (c : ℝ) (u w : TangentSpace I x) :
    tameBilin A t x u (c • w) = c * tameBilin A t x u w := by
  simp only [tameBilin, map_smul]
  exact SmoothBundleForm.eval₂_smul_right _ _ _ _ _

theorem tameBilin_neg_left (u w : TangentSpace I x) :
    tameBilin A t x (-u) w = -tameBilin A t x u w :=
  SmoothBundleForm.eval₂_neg_left _ _ _ _

theorem tameBilin_neg_right (u w : TangentSpace I x) :
    tameBilin A t x u (-w) = -tameBilin A t x u w := by
  simp only [tameBilin, map_neg]
  exact SmoothBundleForm.eval₂_neg_right _ _ _ _

/-- The datum's bilinear form is symmetric, by invariance of the structure. -/
theorem tameBilin_comm (u w : TangentSpace I x) : tameBilin A t x u w = tameBilin A t x w u := by
  have h := A.invariant t x u (A.complexStructure.tangentEndomorphism (t, x) w)
  rw [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply,
    SmoothBundleForm.eval₂_neg_right] at h
  unfold tameBilin
  rw [← h, SmoothBundleForm.eval₂_swap, neg_neg]

theorem tameNormSq_add (u w : TangentSpace I x) :
    tameNormSq A t x (u + w) =
      tameNormSq A t x u + 2 * tameBilin A t x u w + tameNormSq A t x w := by
  rw [← tameBilin_self, tameBilin_add_left, tameBilin_add_right, tameBilin_add_right,
    tameBilin_comm A t x w u, tameBilin_self, tameBilin_self]
  ring

theorem tameNormSq_smul (c : ℝ) (v : TangentSpace I x) :
    tameNormSq A t x (c • v) = c ^ 2 * tameNormSq A t x v := by
  rw [← tameBilin_self, tameBilin_smul_left, tameBilin_smul_right, tameBilin_self]
  ring

theorem tameNormSq_neg (v : TangentSpace I x) : tameNormSq A t x (-v) = tameNormSq A t x v := by
  rw [← tameBilin_self, tameBilin_neg_left, tameBilin_neg_right, neg_neg, tameBilin_self]

theorem tameNorm_smul (c : ℝ) (v : TangentSpace I x) :
    tameNorm A t x (c • v) = |c| * tameNorm A t x v := by
  rw [tameNorm, tameNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, tameNorm]

theorem tameNorm_neg (v : TangentSpace I x) : tameNorm A t x (-v) = tameNorm A t x v := by
  rw [tameNorm, tameNormSq_neg, tameNorm]

/-- The structure is an isometry of the datum's own metric. -/
theorem tameNormSq_J (v : TangentSpace I x) :
    tameNormSq A t x (A.complexStructure.tangentEndomorphism (t, x) v) = tameNormSq A t x v := by
  unfold tameNormSq
  rw [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply,
    SmoothBundleForm.eval₂_neg_right, SmoothBundleForm.eval₂_swap, neg_neg]

theorem tameNorm_J (v : TangentSpace I x) :
    tameNorm A t x (A.complexStructure.tangentEndomorphism (t, x) v) = tameNorm A t x v := by
  rw [tameNorm, tameNormSq_J, tameNorm]

/-- Cauchy–Schwarz for the datum's metric. -/
theorem tameBilin_le (u w : TangentSpace I x) :
    tameBilin A t x u w ≤ tameNorm A t x u * tameNorm A t x w := by
  set a := tameNorm A t x u
  set c := tameNorm A t x w
  have ha : 0 ≤ a := tameNorm_nonneg A t x u
  have hc : 0 ≤ c := tameNorm_nonneg A t x w
  have ha2 : tameNormSq A t x u = a ^ 2 := (tameNorm_sq A t x u).symm
  have hc2 : tameNormSq A t x w = c ^ 2 := (tameNorm_sq A t x w).symm
  rcases ha.eq_or_lt with ha0 | ha0
  · have hu : u = 0 := (tameNormSq_eq_zero_iff A t x u).1 (by rw [ha2, ← ha0]; ring)
    rw [hu, tameBilin, SmoothBundleForm.eval₂_zero_left, ← ha0, zero_mul]
  rcases hc.eq_or_lt with hc0 | hc0
  · have hw : w = 0 := (tameNormSq_eq_zero_iff A t x w).1 (by rw [hc2, ← hc0]; ring)
    rw [hw, tameBilin, map_zero, SmoothBundleForm.eval₂_zero_right, ← hc0, mul_zero]
  have h := tameNormSq_nonneg A t x (c • u + (-a) • w)
  rw [tameNormSq_add, tameNormSq_smul, tameNormSq_smul, tameBilin_smul_left,
    tameBilin_smul_right, ha2, hc2] at h
  have hac : 0 < a * c := mul_pos ha0 hc0
  nlinarith

theorem tameNorm_add_le (u w : TangentSpace I x) :
    tameNorm A t x (u + w) ≤ tameNorm A t x u + tameNorm A t x w := by
  rw [tameNorm, Real.sqrt_le_left (add_nonneg (tameNorm_nonneg A t x u)
    (tameNorm_nonneg A t x w)), tameNormSq_add]
  have h := tameBilin_le A t x u w
  have hu := tameNorm_sq A t x u
  have hw := tameNorm_sq A t x w
  nlinarith

/-- A bound on the square gives a bound on the norm. -/
theorem tameNorm_le_of_sq_le {v : TangentSpace I x} {C : ℝ} (hC : 0 ≤ C)
    (h : tameNormSq A t x v ≤ C ^ 2) : tameNorm A t x v ≤ C :=
  Real.sqrt_le_iff.2 ⟨hC, h⟩

section Smooth

variable {E' H' N : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- Applying the datum's structure, at a smooth time and along a smooth base map, to a smooth
field along that map gives a smooth field. -/
theorem contMDiff_J_apply {τ : N → ℝ} {b : N → M} {U : ∀ y : N, TangentSpace I (b y)}
    (hτ : ContMDiff I' 𝓘(ℝ) ∞ τ)
    (hU : ContMDiff I' I.tangent ∞ (fun y ↦ (⟨b y, U y⟩ : TangentBundle I M))) :
    ContMDiff I' I.tangent ∞ (fun y ↦ (⟨b y,
      A.complexStructure.tangentEndomorphism (τ y, b y) (U y)⟩ : TangentBundle I M)) := by
  have hb : ContMDiff I' I ∞ b :=
    (contMDiff_proj (TangentSpace I : M → Type)).comp hU
  exact (A.complexStructure.contMDiff_tangentEndomorphism.comp (hτ.prodMk hb)).clm_bundle_apply hU

/-- The datum's bilinear form along two smooth fields is smooth. -/
theorem contMDiff_tameBilin {τ : N → ℝ} {b : N → M} {U W : ∀ y : N, TangentSpace I (b y)}
    (hτ : ContMDiff I' 𝓘(ℝ) ∞ τ)
    (hU : ContMDiff I' I.tangent ∞ (fun y ↦ (⟨b y, U y⟩ : TangentBundle I M)))
    (hW : ContMDiff I' I.tangent ∞ (fun y ↦ (⟨b y, W y⟩ : TangentBundle I M))) :
    ContMDiff I' 𝓘(ℝ) ∞ (fun y ↦ tameBilin A (τ y) (b y) (U y) (W y)) :=
  SmoothForm.contMDiff_apply form hU (contMDiff_J_apply A hτ hW)

/-- The datum's squared norm along a smooth field is smooth. -/
theorem contMDiff_tameNormSq {τ : N → ℝ} {b : N → M} {U : ∀ y : N, TangentSpace I (b y)}
    (hτ : ContMDiff I' 𝓘(ℝ) ∞ τ)
    (hU : ContMDiff I' I.tangent ∞ (fun y ↦ (⟨b y, U y⟩ : TangentBundle I M))) :
    ContMDiff I' 𝓘(ℝ) ∞ (fun y ↦ tameNormSq A (τ y) (b y) (U y)) :=
  contMDiff_tameBilin A hτ hU hU

end Smooth

end JainFirst.Unconditional.DiscResidual
