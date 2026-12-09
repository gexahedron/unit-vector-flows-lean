module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# A single smooth ambient inverse on the injective frame locus

A smooth physical strip tube may be read in ambient dimensions larger than
its fibre dimension. A fixed Euclidean identification and the Gram inverse
give a single smooth left inverse on the entire injective locus. In
particular, local inverse choices in the translation formula can be
replaced by one global section readout without extending the native frame
arbitrarily on its image.
-/

@[expose] public noncomputable section

open Function Module Set
open scoped ContDiff InnerProductSpace

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

section Hilbert

variable {E W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] [FiniteDimensional ℝ E]

/-- Over the reals the Hilbert adjoint is a bounded real-linear operation. -/
def cobordismFixedBoundary_realAdjoint : (E →L[ℝ] W) →L[ℝ] (W →L[ℝ] E) where
  toLinearMap :=
    { toFun := ContinuousLinearMap.adjoint
      map_add' := ContinuousLinearMap.adjoint.map_add
      map_smul' := fun a L ↦ by
        rw [ContinuousLinearMap.adjoint.map_smulₛₗ]
        simp }
  cont := ContinuousLinearMap.adjoint.continuous

/-- The Gram matrix of an injective ambient frame is invertible. -/
theorem cobordismFixedBoundary_gramInvertible (A : E →L[ℝ] W) (hA : Injective A) :
    ((cobordismFixedBoundary_realAdjoint A).comp A).IsInvertible := by
  let G := (cobordismFixedBoundary_realAdjoint A).comp A
  have hG : Injective G := by
    apply (LinearMap.ker_eq_bot).mp
    apply bot_unique
    intro x hx
    have hz : G x = 0 := hx
    have h := ContinuousLinearMap.adjoint_inner_left A x (A x)
    change ⟪G x, x⟫_ℝ = ⟪A x, A x⟫_ℝ at h
    rw [hz, inner_zero_left, real_inner_self_eq_norm_sq] at h
    have h0 : A x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm)
    exact (Submodule.mem_bot ℝ).2 (hA (h0.trans (map_zero A).symm))
  let e := (LinearEquiv.ofBijective G.toLinearMap ⟨hG, LinearMap.injective_iff_surjective.mp hG⟩).toContinuousLinearEquiv
  exact ⟨e, rfl⟩

/-- The Euclidean least-squares readout, with the original vector model. -/
def cobordismFixedBoundary_hilbertLeftInverse (A : E →L[ℝ] W) : W →L[ℝ] E :=
  ((cobordismFixedBoundary_realAdjoint A).comp A).inverse.comp (cobordismFixedBoundary_realAdjoint A)

theorem cobordismFixedBoundary_hilbertLeftInverse_left (A : E →L[ℝ] W) (hA : Injective A) :
    LeftInverse (cobordismFixedBoundary_hilbertLeftInverse A) A :=
  fun x ↦ (cobordismFixedBoundary_gramInvertible A hA).inverse_apply_self x

theorem contDiffOn_cobordismFixedBoundary_hilbertLeftInverse :
    ContDiffOn ℝ ∞ (cobordismFixedBoundary_hilbertLeftInverse (E := E) (W := W))
      {A | Injective A} := by
  have h : ContDiffOn ℝ ∞ (fun A : E →L[ℝ] W ↦
      (cobordismFixedBoundary_realAdjoint A).comp A) {A | Injective A} :=
    (cobordismFixedBoundary_realAdjoint.contDiff.clm_comp contDiff_id).contDiffOn
  have hAdj : ContDiffOn ℝ ∞ (cobordismFixedBoundary_realAdjoint (E := E) (W := W))
      {A | Injective A} := (cobordismFixedBoundary_realAdjoint (E := E) (W := W)).contDiff.contDiffOn
  exact (h.clm_inverse (fun A hA ↦ cobordismFixedBoundary_gramInvertible A hA)).clm_comp hAdj

end Hilbert

section Normed

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local notation "E₂" => (EuclideanSpace ℝ (Fin (finrank ℝ E)))
local notation "W₂" => (EuclideanSpace ℝ (Fin (finrank ℝ W)))

/-- The fixed source Euclidean identification. It is not assumed to be an
isometry for the original max norm. -/
def cobordismFixedBoundary_euclideanSource : E ≃L[ℝ] E₂ :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

abbrev cobordismFixedBoundary_euclideanMatrix (A : E →L[ℝ] W) : E₂ →L[ℝ] W₂ :=
  (cobordismFixedBoundary_euclideanSource (E := W)).toContinuousLinearMap.comp
    (A.comp (cobordismFixedBoundary_euclideanSource (E := E)).symm.toContinuousLinearMap)

/-- A single left inverse on the entire ambient injective-frame locus.
Off that locus its values will not enter the actual strip construction. -/
def cobordismFixedBoundary_smoothLeftInverse (A : E →L[ℝ] W) : W →L[ℝ] E :=
  (cobordismFixedBoundary_euclideanSource (E := E)).symm.toContinuousLinearMap.comp
    ((cobordismFixedBoundary_hilbertLeftInverse (cobordismFixedBoundary_euclideanMatrix A)).comp
      (cobordismFixedBoundary_euclideanSource (E := W)).toContinuousLinearMap)

private theorem injective_cobordismFixedBoundary_euclideanMatrix (A : E →L[ℝ] W) (hA : Injective A) :
    Injective (cobordismFixedBoundary_euclideanMatrix A) :=
  (cobordismFixedBoundary_euclideanSource (E := W)).injective.comp
    (hA.comp (cobordismFixedBoundary_euclideanSource (E := E)).symm.injective)

theorem cobordismFixedBoundary_smoothLeftInverse_left (A : E →L[ℝ] W) (hA : Injective A) :
    LeftInverse (cobordismFixedBoundary_smoothLeftInverse A) A := by
  intro x
  let e := cobordismFixedBoundary_euclideanSource (E := E)
  let w := cobordismFixedBoundary_euclideanSource (E := W)
  have he := cobordismFixedBoundary_hilbertLeftInverse_left (cobordismFixedBoundary_euclideanMatrix A)
    (injective_cobordismFixedBoundary_euclideanMatrix A hA) (e x)
  change cobordismFixedBoundary_hilbertLeftInverse (cobordismFixedBoundary_euclideanMatrix A) (w (A (e.symm (e x)))) = e x at he
  rw [e.symm_apply_apply] at he
  change e.symm (cobordismFixedBoundary_hilbertLeftInverse (cobordismFixedBoundary_euclideanMatrix A) (w (A x))) = x
  rw [he, e.symm_apply_apply]

theorem contDiffOn_cobordismFixedBoundary_smoothLeftInverse :
    ContDiffOn ℝ ∞ (cobordismFixedBoundary_smoothLeftInverse (E := E) (W := W))
      {A | Injective A} := by
  let e := cobordismFixedBoundary_euclideanSource (E := E)
  let w := cobordismFixedBoundary_euclideanSource (E := W)
  have h : ContDiff ℝ ∞ (cobordismFixedBoundary_euclideanMatrix (E := E) (W := W)) :=
    contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)
  have hm : MapsTo (cobordismFixedBoundary_euclideanMatrix (E := E) (W := W))
      {A : E →L[ℝ] W | Injective A} {A : E₂ →L[ℝ] W₂ | Injective A} :=
    fun A hA ↦ injective_cobordismFixedBoundary_euclideanMatrix A hA
  have hs := contDiffOn_cobordismFixedBoundary_hilbertLeftInverse.comp h.contDiffOn hm
  exact (contDiffOn_const (c := e.symm.toContinuousLinearMap)).clm_comp
    (hs.clm_comp (contDiffOn_const (c := w.toContinuousLinearMap)))

end Normed
end JainFirst.Pairwise
