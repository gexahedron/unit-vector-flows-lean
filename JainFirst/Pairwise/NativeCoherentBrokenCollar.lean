module

public import JainFirst.Unconditional.Gluing.CollarGluing

/-!
# Punctured collars on an unchanged open neck ray

Native coherent corrections are defined only past their retained threshold.
This dependent-domain adapter uses their actual open ray, without extending
the correction below that threshold. The collar chart is the original
quotient map at neck `1 / t`, with exactly the same image.

This supplies punctured collars, not native full convergence, coverage,
Sobolev realization, compatibility of different collars, or compactification.
-/

@[expose] public noncomputable section

open Filter Function Set Topology
open scoped Topology

namespace JainFirst.Analysis.NativeCoherentBrokenCollar

open JainFirst.Unconditional.Gluing

set_option autoImplicit false
set_option Elab.async false

/-- Reciprocal neck length identifies a punctured finite interval with the
original positive open neck ray. Both maps are literally reciprocal. -/
def reciprocalNeckHomeomorph {T : ℝ} (hT : 0 < T) :
    Ioo (0 : ℝ) (1 / T) ≃ₜ Ioi T where
  toFun t := ⟨1 / (t : ℝ), FaceCollars.one_div_mem_Ioi hT t.property⟩
  invFun R := ⟨1 / (R : ℝ), one_div_pos.2 (hT.trans R.property),
    one_div_lt_one_div_of_lt hT R.property⟩
  left_inv t := by
    apply Subtype.ext
    exact one_div_one_div (t : ℝ)
  right_inv R := by
    apply Subtype.ext
    exact one_div_one_div (R : ℝ)
  continuous_toFun := (continuous_const.div continuous_subtype_val
    (fun t ↦ t.property.1.ne')).subtype_mk _
  continuous_invFun := (continuous_const.div continuous_subtype_val
    (fun R ↦ (hT.trans R.property).ne')).subtype_mk _

@[simp] theorem reciprocalNeckHomeomorph_apply {T : ℝ} (hT : 0 < T)
    (t : Ioo (0 : ℝ) (1 / T)) :
    ((reciprocalNeckHomeomorph hT t : Ioi T) : ℝ) = 1 / (t : ℝ) := rfl

@[simp] theorem reciprocalNeckHomeomorph_symm_apply {T : ℝ} (hT : 0 < T)
    (R : Ioi T) :
    (((reciprocalNeckHomeomorph hT).symm R : Ioo (0 : ℝ) (1 / T)) : ℝ) =
      1 / (R : ℝ) := rfl

/-- The original quotient curve stays an open embedding after this exact
change of parameter, with its original target topology. -/
theorem isOpenEmbedding_reciprocal {X : Type*} [TopologicalSpace X]
    {T : ℝ} (hT : 0 < T) (g : Ioi T → X) (hg : IsOpenEmbedding g) :
    IsOpenEmbedding (g ∘ reciprocalNeckHomeomorph hT) :=
  hg.comp (reciprocalNeckHomeomorph hT).isOpenEmbedding

/-- The collar homeomorphism has exactly the original quotient-ray image. -/
def collarOfOpenEmbedding {X : Type*} [TopologicalSpace X]
    {T : ℝ} (hT : 0 < T) (g : Ioi T → X) (hg : IsOpenEmbedding g) :
    Ioo (0 : ℝ) (1 / T) ≃ₜ range g :=
  (reciprocalNeckHomeomorph hT).trans hg.isEmbedding.toHomeomorph

@[simp] theorem collarOfOpenEmbedding_apply_coe {X : Type*} [TopologicalSpace X]
    {T : ℝ} (hT : 0 < T) (g : Ioi T → X) (hg : IsOpenEmbedding g)
    (t : Ioo (0 : ℝ) (1 / T)) :
    (collarOfOpenEmbedding hT g hg t : X) = g (reciprocalNeckHomeomorph hT t) := by
  rw [collarOfOpenEmbedding, Homeomorph.trans_apply,
    IsEmbedding.toHomeomorph_apply_coe]

/-- Recover the open embedding of the unchanged neck ray from a collar
whose points have the exact reciprocal readback. -/
theorem isOpenEmbedding_of_collar {X : Type*} [TopologicalSpace X]
    {T : ℝ} (hT : 0 < T) (g : Ioi T → X) (hOpen : IsOpen (range g))
    (e : Ioo (0 : ℝ) (1 / T) ≃ₜ range g)
    (he : ∀ t, (e t : X) = g (reciprocalNeckHomeomorph hT t)) :
    IsOpenEmbedding g := by
  have hEmbedding := hOpen.isOpenEmbedding_subtypeVal.comp
    (e.isOpenEmbedding.comp (reciprocalNeckHomeomorph hT).symm.isOpenEmbedding)
  have hfun : (fun r : Ioi T ↦ (e ((reciprocalNeckHomeomorph hT).symm r) : X)) = g := by
    funext r
    rw [he, Homeomorph.apply_symm_apply]
  exact hfun ▸ hEmbedding

/-- A later neck only restricts the original open ray and its map. -/
theorem isOpenEmbedding_restrictRay {X : Type*} [TopologicalSpace X]
    {T N : ℝ} (hTN : T ≤ N) (g : Ioi T → X) (hg : IsOpenEmbedding g) :
    IsOpenEmbedding (fun r : Ioi N ↦ g ⟨r, hTN.trans_lt r.property⟩) := by
  have hsub : Ioi N ⊆ Ioi T := fun _ h ↦ hTN.trans_lt h
  exact hg.comp (IsOpenEmbedding.inclusion hsub
    (isOpen_Ioi.preimage continuous_subtype_val))

/-- A family of original quotient curves yields `FaceCollars` at one common
threshold, without choosing another correction or native representative. -/
def faceCollarsOfOpenEmbedding {X B : Type*} [TopologicalSpace X]
    {T : ℝ} (hT : 0 < T) (g : B → Ioi T → X)
    (hg : ∀ b, IsOpenEmbedding (g b)) : FaceCollars X B where
  radius _ := 1 / T
  radius_pos _ := one_div_pos.2 hT
  image b := range (g b)
  isOpen_image b := (hg b).isOpen_range
  chart b := collarOfOpenEmbedding hT (g b) (hg b)

/-- Exact readback of every assembled collar point to the original neck map. -/
theorem faceCollarsOfOpenEmbedding_chart {X B : Type*} [TopologicalSpace X]
    {T : ℝ} (hT : 0 < T) (g : B → Ioi T → X)
    (hg : ∀ b, IsOpenEmbedding (g b)) (b : B)
    (t : Ioo (0 : ℝ) (1 / T)) :
    ((faceCollarsOfOpenEmbedding hT g hg).chart b t : X) =
      g b (reciprocalNeckHomeomorph hT t) :=
  collarOfOpenEmbedding_apply_coe hT (g b) (hg b) t

/-- Tail membership is the same long-neck condition on the original map.
This parameter identity asserts no native convergence theorem. -/
theorem mem_tail_faceCollarsOfOpenEmbedding {X B : Type*} [TopologicalSpace X]
    {T : ℝ} (hT : 0 < T) (g : B → Ioi T → X)
    (hg : ∀ b, IsOpenEmbedding (g b)) {b : B} {η : ℝ} (hη : 0 < η) {x : X} :
    x ∈ (faceCollarsOfOpenEmbedding hT g hg).tail b η ↔
      ∃ R : Ioi T, 1 / η < (R : ℝ) ∧ g b R = x := by
  rw [FaceCollars.mem_tail]
  constructor
  · rintro ⟨t, ht, htx⟩
    change Ioo (0 : ℝ) (1 / T) at t
    refine ⟨reciprocalNeckHomeomorph hT t,
      one_div_lt_one_div_of_lt t.property.1 ht, ?_⟩
    exact (collarOfOpenEmbedding_apply_coe hT (g b) (hg b) t).symm.trans htx
  · rintro ⟨R, hR, hRx⟩
    refine ⟨(reciprocalNeckHomeomorph hT).symm R, ?_, ?_⟩
    · change 1 / (R : ℝ) < η
      rwa [div_lt_iff₀ (hT.trans R.property), ← div_lt_iff₀' hη]
    · change (collarOfOpenEmbedding hT (g b) (hg b)
        ((reciprocalNeckHomeomorph hT).symm R) : X) = x
      rw [collarOfOpenEmbedding_apply_coe, Homeomorph.apply_symm_apply]
      exact hRx

end JainFirst.Analysis.NativeCoherentBrokenCollar
