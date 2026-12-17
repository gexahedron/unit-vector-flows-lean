module

public import JainFirst.Pairwise.EdgeReplacement

/-!
# Propagating primitives for the original strip matrices

The property `Acyclic d` used by the graph endpoint is the inclusion
`ker d ⊆ range d`: every vector killed by `d` has a primitive. Its definition
does not assert `d.comp d = 0`. The arguments below use only the cross-block
identity of the triangular strip matrix, together with the original
`ChainRetract`. They do not require square-zero identities for either
diagonal strip matrix.

This is an algebraic reduction of the required geometric input. It does not
construct the cross-block boundary count, continuation maps or homotopy.
The original square-zero Floer interfaces and their proofs remain available.
-/

@[expose] public section

namespace JainFirst.Pairwise

open TwoBlockAcyclicity

variable {K U W : Type*} [Ring K]
  [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

namespace TwoBlockAcyclicity

/-- Primitives in the total and upper spaces give primitives in the lower
space. The cross-block identity supplies the only closure fact needed. -/
theorem lower_of_total_and_upper_of_cross
    (dU : U →ₗ[K] U) (a : W →ₗ[K] U) (dW : W →ₗ[K] W)
    (hCross : dU.comp a + a.comp dW = 0)
    (hTotal : Acyclic (triangular dU a dW)) (hUpper : Acyclic dU) :
    Acyclic dW := by
  intro w hw
  have ha : dU (a w) = 0 := by
    have h : dU (a w) + a (dW w) = 0 :=
      congrArg (fun f : W →ₗ[K] U => f w) hCross
    simpa [hw] using h
  obtain ⟨u, hu⟩ := hUpper (a w) ha
  have hClosed : triangular dU a dW (-u, w) = 0 := by
    simp [hu, hw]
  obtain ⟨p, hp⟩ := hTotal (-u, w) hClosed
  exact ⟨p.2, congrArg Prod.snd hp⟩

/-- Primitives in the total and lower spaces give primitives in the upper
space. Correct only the upper primitive, using the cross-block identity. -/
theorem upper_of_total_and_lower_of_cross
    (dU : U →ₗ[K] U) (a : W →ₗ[K] U) (dW : W →ₗ[K] W)
    (hCross : dU.comp a + a.comp dW = 0)
    (hTotal : Acyclic (triangular dU a dW)) (hLower : Acyclic dW) :
    Acyclic dU := by
  intro u hu
  have hClosed : triangular dU a dW (u, 0) = 0 := by
    simp [hu]
  obtain ⟨p, hp⟩ := hTotal (u, 0) hClosed
  have hpUpper : dU p.1 + a p.2 = u := congrArg Prod.fst hp
  have hpLower : dW p.2 = 0 := congrArg Prod.snd hp
  obtain ⟨z, hz⟩ := hLower p.2 hpLower
  have ha : dU (a z) = -a p.2 := by
    have h : dU (a z) + a (dW z) = 0 :=
      congrArg (fun f : W →ₗ[K] U => f z) hCross
    rw [hz] at h
    exact eq_neg_of_add_eq_zero_left h
  refine ⟨p.1 - a z, ?_⟩
  rw [map_sub, ha, sub_neg_eq_add, hpUpper]

/-- Primitives in both diagonal spaces give primitives in the triangular
space. This implication also needs only the cross-block identity. -/
theorem total_of_upper_and_lower_of_cross
    (dU : U →ₗ[K] U) (a : W →ₗ[K] U) (dW : W →ₗ[K] W)
    (hCross : dU.comp a + a.comp dW = 0)
    (hUpper : Acyclic dU) (hLower : Acyclic dW) :
    Acyclic (triangular dU a dW) := by
  intro p hp
  have hpUpper : dU p.1 + a p.2 = 0 := congrArg Prod.fst hp
  have hpLower : dW p.2 = 0 := congrArg Prod.snd hp
  obtain ⟨z, hz⟩ := hLower p.2 hpLower
  have ha : dU (a z) = -a p.2 := by
    have h : dU (a z) + a (dW z) = 0 :=
      congrArg (fun f : W →ₗ[K] U => f z) hCross
    rw [hz] at h
    exact eq_neg_of_add_eq_zero_left h
  have hClosed : dU (p.1 - a z) = 0 := by
    rw [map_sub, ha, sub_neg_eq_add]
    exact hpUpper
  obtain ⟨u, hu⟩ := hUpper (p.1 - a z) hClosed
  refine ⟨(u, z), ?_⟩
  apply Prod.ext
  · simp [hu, hz]
  · exact hz

end TwoBlockAcyclicity

/-- The original geometric edge comparison propagates the primitive
property without asking for either end matrix to square to zero. -/
theorem EdgeComparison.torus_acyclic_of_cross
    {s : U →ₗ[K] U} {t : W →ₗ[K] W}
    (e : EdgeComparison s t) (h : Acyclic s) : Acyclic t := by
  cases e with
  | sphereUpper a cross c =>
    exact lower_of_total_and_upper_of_cross s a t cross (c.acyclic h) h
  | sphereLower a cross c =>
    exact upper_of_total_and_lower_of_cross t a s cross (c.acyclic h) h

end JainFirst.Pairwise
