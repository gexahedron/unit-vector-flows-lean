module

public import Mathlib.LinearAlgebra.Prod

@[expose] public section

/-!
# The algebra required by the two-ended Floer filtration

The geometric input is an upper triangular strip map on `U × W`.
Its square-zero identity is proved from the two end squares and the
cross-block compactification identity; no total curvature is assumed.
`Acyclic d` means that every `d`-cycle is a `d`-boundary; square-zero is
supplied separately. No cone, grading, homology quotient, category,
finite-dimensionality, field, or characteristic assumption is used.
-/

namespace JainFirst.Pairwise.TwoBlockAcyclicity

variable {K U W : Type*} [Ring K]
  [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

def Acyclic {M : Type*} [AddCommGroup M] [Module K M]
    (d : M →ₗ[K] M) : Prop :=
  ∀ x, d x = 0 → ∃ y, d y = x

def triangular (dU : U →ₗ[K] U) (a : W →ₗ[K] U) (dW : W →ₗ[K] W) :
    (U × W) →ₗ[K] (U × W) :=
  (dU.coprod a).prod (dW.comp (LinearMap.snd K U W))

@[simp] theorem triangular_apply (dU : U →ₗ[K] U) (a : W →ₗ[K] U)
    (dW : W →ₗ[K] W) (p : U × W) :
    triangular dU a dW p = (dU p.1 + a p.2, dW p.2) := rfl

/-- The diagonal end complexes and the cross-block strip-boundary identity
prove the total square-zero relation. No curvature scalar for the total
complex is assumed. The statement works over an arbitrary coefficient ring. -/
theorem triangular_square_zero
    (dU : U →ₗ[K] U) (a : W →ₗ[K] U) (dW : W →ₗ[K] W)
    (hU : dU.comp dU = 0) (hW : dW.comp dW = 0)
    (hCross : dU.comp a + a.comp dW = 0) :
    (triangular dU a dW).comp (triangular dU a dW) = 0 := by
  apply LinearMap.ext
  intro p
  apply Prod.ext
  · have hU' : dU (dU p.1) = 0 :=
      congrArg (fun f : U →ₗ[K] U => f p.1) hU
    have hCross' : dU (a p.2) + a (dW p.2) = 0 :=
      congrArg (fun f : W →ₗ[K] U => f p.2) hCross
    change dU (dU p.1 + a p.2) + a (dW p.2) = 0
    rw [map_add, hU', zero_add]
    exact hCross'
  · change dW (dW p.2) = 0
    exact congrArg (fun f : W →ₗ[K] W => f p.2) hW

/-- The pointwise form feeds directly into the three acyclicity lemmas below. -/
theorem triangular_square_apply_eq_zero
    (dU : U →ₗ[K] U) (a : W →ₗ[K] U) (dW : W →ₗ[K] W)
    (hU : dU.comp dU = 0) (hW : dW.comp dW = 0)
    (hCross : dU.comp a + a.comp dW = 0) (p : U × W) :
    triangular dU a dW (triangular dU a dW p) = 0 :=
  congrArg (fun f : (U × W) →ₗ[K] (U × W) => f p)
    (triangular_square_zero dU a dW hU hW hCross)

/-- If the total complex and its upper block are acyclic, the lower
block is acyclic. This is the needed implication when the known sphere
complex is the upper block and the torus complex the lower block. -/
theorem lower_of_total_and_upper
    (dU : U →ₗ[K] U) (a : W →ₗ[K] U) (dW : W →ₗ[K] W)
    (hSquare : ∀ p, triangular dU a dW (triangular dU a dW p) = 0)
    (hTotal : Acyclic (triangular dU a dW)) (hUpper : Acyclic dU) :
    Acyclic dW := by
  intro w hw
  have ha : dU (a w) = 0 := by
    have h := congrArg Prod.fst (hSquare (0, w))
    simpa [hw] using h
  obtain ⟨u, hu⟩ := hUpper (a w) ha
  have hClosed : triangular dU a dW (-u, w) = 0 := by
    simp [hu, hw]
  obtain ⟨p, hp⟩ := hTotal (-u, w) hClosed
  exact ⟨p.2, congrArg Prod.snd hp⟩

/-- The same implication with the two blocks exchanged. This covers
the opposite ordering of the two ends in the planar projection. -/
theorem upper_of_total_and_lower
    (dU : U →ₗ[K] U) (a : W →ₗ[K] U) (dW : W →ₗ[K] W)
    (hSquare : ∀ p, triangular dU a dW (triangular dU a dW p) = 0)
    (hTotal : Acyclic (triangular dU a dW)) (hLower : Acyclic dW) :
    Acyclic dU := by
  intro u hu
  have hClosed : triangular dU a dW (u, 0) = 0 := by
    simp [hu]
  obtain ⟨p, hp⟩ := hTotal (u, 0) hClosed
  have hpClosed : dW p.2 = 0 := congrArg Prod.snd hp
  obtain ⟨z, hz⟩ := hLower p.2 hpClosed
  let q := p - triangular dU a dW (0, z)
  have hq : q.2 = 0 := by simp [q, hz]
  have hDq : triangular dU a dW q = (u, 0) := by
    change triangular dU a dW (p - triangular dU a dW (0, z)) = (u, 0)
    rw [map_sub, hp, hSquare, sub_zero]
  refine ⟨q.1, ?_⟩
  simpa [hq] using congrArg Prod.fst hDq

/-- For completeness, acyclicity of both diagonal blocks implies
acyclicity of the triangular differential. -/
theorem total_of_upper_and_lower
    (dU : U →ₗ[K] U) (a : W →ₗ[K] U) (dW : W →ₗ[K] W)
    (hSquare : ∀ p, triangular dU a dW (triangular dU a dW p) = 0)
    (hUpper : Acyclic dU) (hLower : Acyclic dW) :
    Acyclic (triangular dU a dW) := by
  intro p hp
  have hLowerClosed : dW p.2 = 0 := congrArg Prod.snd hp
  obtain ⟨w, hw⟩ := hLower p.2 hLowerClosed
  let q := p - triangular dU a dW (0, w)
  have hq : q.2 = 0 := by simp [q, hw]
  have hDq : triangular dU a dW q = 0 := by
    change triangular dU a dW (p - triangular dU a dW (0, w)) = 0
    rw [map_sub, hp, hSquare, sub_zero]
  have hUpperClosed : dU q.1 = 0 := by
    simpa [hq] using congrArg Prod.fst hDq
  obtain ⟨u, hu⟩ := hUpper q.1 hUpperClosed
  refine ⟨(u, w), ?_⟩
  apply Prod.ext
  · have hqFirst : q.1 = p.1 - a w := by simp [q]
    simp [hu, hqFirst]
  · exact hw

end JainFirst.Pairwise.TwoBlockAcyclicity
