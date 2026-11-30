module

public import JainFirst.StripSectionCayley
import all TauCeti.Analysis.Distribution.TestFunction.Banach

/-!
# Changes of frame in the supported section norm

A varying `Cᵏ` frame and its inverse give a continuous linear equivalence of the
supported `Cᵏ` endomorphism spaces. The equivalence preserves the exact boundary
condition. Rational Cayley changes of base commute with it pointwise, while its
continuity is established in the actual section norm.
-/

public noncomputable section

open Function Set TauCeti TopologicalSpace
open scoped ContDiff Distributions Topology

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {X F G H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {k : ℕ} {K : Compacts X}

/-- A bilinear operation with one fixed `Cᵏ` field is bounded on supported fields;
the fixed field need not have compact support or globally bounded derivatives. -/
def supportedFixedBilin (B : F →L[ℝ] G →L[ℝ] H) {g : X → G}
    (hg : ContDiff ℝ k g) :
    NormedContDiffMapSupportedIn X F k K →L[ℝ] NormedContDiffMapSupportedIn X H k K :=
  (NormedContDiffMapSupportedIn.continuousLinearEquiv ℝ X H k K).symm.toContinuousLinearMap ∘L
    ContDiffMapSupportedIn.bilinLeftCLM B hg ∘L
      (NormedContDiffMapSupportedIn.continuousLinearEquiv ℝ X F k K).toContinuousLinearMap

/-- Evaluation of multiplication by a fixed field is its actual pointwise operation. -/
@[simp]
theorem supportedFixedBilin_apply (B : F →L[ℝ] G →L[ℝ] H) {g : X → G}
    (hg : ContDiff ℝ k g) (f : NormedContDiffMapSupportedIn X F k K) (x : X) :
    supportedFixedBilin B hg f x = B (f x) (g x) := by
  simp only [supportedFixedBilin, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, NormedContDiffMapSupportedIn.continuousLinearEquiv_apply,
    NormedContDiffMapSupportedIn.continuousLinearEquiv_symm_apply,
    NormedContDiffMapSupportedIn.coe_ofContDiffMapSupportedIn,
    ContDiffMapSupportedIn.bilinLeftCLM_apply,
    NormedContDiffMapSupportedIn.coe_toContDiffMapSupportedIn]

section Frames

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (e : X → V ≃L[ℝ] W)
  (he : ContDiff ℝ k (fun x ↦ (e x : V →L[ℝ] W)))
  (hi : ContDiff ℝ k (fun x ↦ ((e x).symm : W →L[ℝ] V)))

/-- Conjugation by a varying frame is a bounded linear map in the supported `Cᵏ` norm. -/
def supportedFrameConj :
    NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K →L[ℝ]
      NormedContDiffMapSupportedIn X (W →L[ℝ] W) k K :=
  supportedFixedBilin (ContinuousLinearMap.compL ℝ W V W) hi ∘L
    supportedFixedBilin (ContinuousLinearMap.compL ℝ V V W).flip he

/-- Evaluation is the actual conjugation of fibre endomorphisms. -/
@[simp]
theorem supportedFrameConj_apply
    (C : NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K) (x : X) :
    supportedFrameConj e he hi C x = (e x).conjContinuousAlgEquiv (C x) := by
  simp only [supportedFrameConj, ContinuousLinearMap.comp_apply, supportedFixedBilin_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  rfl

/-- A `Cᵏ` change of bundle frame is a continuous linear equivalence of the actual
supported section spaces, with inverse given by the inverse frame. -/
def supportedFrameEquiv :
    NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K ≃L[ℝ]
      NormedContDiffMapSupportedIn X (W →L[ℝ] W) k K where
  toLinearMap := (supportedFrameConj e he hi).toLinearMap
  invFun := supportedFrameConj (fun x ↦ (e x).symm) hi he
  left_inv C := by
    ext x v
    simp only [supportedFrameConj_apply]
    simp [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply]
  right_inv C := by
    change supportedFrameConj e he hi
      (supportedFrameConj (fun x ↦ (e x).symm) hi he C) = C
    ext x v
    simp only [supportedFrameConj_apply]
    simp [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply]
  continuous_toFun := (supportedFrameConj e he hi).continuous
  continuous_invFun := (supportedFrameConj (fun x ↦ (e x).symm) hi he).continuous

/-- The continuous linear equivalence has the expected fibre formula. -/
@[simp]
theorem supportedFrameEquiv_apply
    (C : NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K) (x : X) :
    supportedFrameEquiv e he hi C x = (e x).conjContinuousAlgEquiv (C x) :=
  supportedFrameConj_apply e he hi C x

/-- A change of frame preserves exactly the fields vanishing on the prescribed boundary. -/
theorem supportedFrameEquiv_eqOn_zero_iff
    (C : NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K) (S : Set X) :
    EqOn (supportedFrameEquiv e he hi C : X → W →L[ℝ] W) 0 S ↔
      EqOn (C : X → V →L[ℝ] V) 0 S := by
  apply forall₂_congr
  intro x _
  simp only [supportedFrameEquiv_apply, Pi.zero_apply]
  constructor
  · intro h
    apply (e x).conjContinuousAlgEquiv.injective
    simpa only [map_zero, ContinuousAlgEquiv.coe_toAlgEquiv] using h
  · intro h
    rw [h, map_zero]

/-- The actual fibre Cayley transition commutes with the normed section frame change. -/
theorem supportedFrameEquiv_cayleyTransition
    (A B : X → V →L[ℝ] V)
    (C D : NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K)
    (hD : ∀ x, D x = cayleyTransition (A x) (B x) (C x)) (x : X) :
    supportedFrameEquiv e he hi D x =
      cayleyTransition ((e x).conjContinuousAlgEquiv (A x))
        ((e x).conjContinuousAlgEquiv (B x)) (supportedFrameEquiv e he hi C x) := by
  simp only [supportedFrameEquiv_apply, hD x]
  exact map_cayleyTransition (e x).conjContinuousAlgEquiv.toRingEquiv _ _ _

end Frames

end JainFirst.UREG
