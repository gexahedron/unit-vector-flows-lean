module

public import JainFirst.Pairwise.TrineSpatialGluingSplicedProfiles

/-! Fixed frame alignments transport projector values and their true
first derivatives by one continuous linear operator. -/

public noncomputable section

open Function Set Filter
open scoped BoundedContinuousFunction ContDiff Topology

namespace JainFirst.Pairwise.TrineAmbient.GluingSplicedProjection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Endo" => V →L[ℝ] V

/-- Conjugation by a fixed original component alignment. -/
@[expose] def alignmentMap (e : V ≃L[ℝ] V) : Endo →L[ℝ] Endo :=
  (ContinuousLinearMap.compL ℝ V V V e.symm.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ V V V).flip e.toContinuousLinearMap)

@[simp] theorem alignmentMap_apply (e : V ≃L[ℝ] V) (p : Endo) (v : V) :
    alignmentMap e p v = e.symm (p (e v)) := rfl

/-- The same fixed operator acts continuously on full-line profiles. -/
@[expose] def align (e : V ≃L[ℝ] V) : (ℝ →ᵇ Endo) →L[ℝ] (ℝ →ᵇ Endo) :=
  (alignmentMap e).compLeftContinuousBounded ℝ

@[simp] theorem align_apply (e : V ≃L[ℝ] V) (p : ℝ →ᵇ Endo) (s : ℝ) :
    align e p s = alignmentMap e (p s) := rfl

theorem contDiff_align (e : V ≃L[ℝ] V) (p : ℝ →ᵇ Endo)
    (hp : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (align e p) :=
  (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (alignmentMap e)).comp hp

theorem hasDerivAt_align (e : V ≃L[ℝ] V) (p dp : ℝ →ᵇ Endo) (s : ℝ)
    (hp : HasDerivAt p (dp s) s) : HasDerivAt (align e p) (align e dp s) s :=
  (alignmentMap e).hasFDerivAt.comp_hasDerivAt s hp

/-- The aligned projection has exactly the original inverse-image plane. -/
theorem alignmentMap_projection (e : V ≃L[ℝ] V) (P : Submodule ℝ V) (p : Endo)
    (hIdem : p*p=p) (hP : ∀ v, p v=v ↔ v∈P) :
    (∀ v, alignmentMap e p v ∈ P.comap e.toLinearMap) ∧
      (∀ v ∈ P.comap e.toLinearMap, alignmentMap e p v = v) := by
  constructor
  · intro v
    change e (e.symm (p (e v))) ∈ P
    rw [e.apply_symm_apply]
    exact (hP (p (e v))).1 (DFunLike.congr_fun hIdem (e v))
  · intro v hv
    change e.symm (p (e v)) = v
    rw [(hP (e v)).2 hv,e.symm_apply_apply]

end JainFirst.Pairwise.TrineAmbient.GluingSplicedProjection
