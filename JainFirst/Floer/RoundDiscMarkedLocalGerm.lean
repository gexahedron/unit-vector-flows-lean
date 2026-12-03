module

public import JainFirst.Floer.RoundTrineDiscMarkedReturnTopology
import all JainFirst.Floer.RoundTrineDiscMarkedReturnTopology

/-! Passing from the actual local return and nearby representatives to an open germ. -/

public noncomputable section

open Filter Function Set Topology

namespace JainFirst.PaperFaithful.Pearl2

/-- Nearby representatives of an injective physical readout determine
an open homeomorphic germ with the same representatives. The local
return only needs to prove continuity for sections inside its carrier. -/
theorem exists_roundDiscMarkedLocalGerm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (F : X → Y) (x₀ : X) (U : Set X) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hF : ContinuousOn F U) (hInj : InjOn F U) (P : Y → X → Prop)
    (hCov : ∀ᶠ p in 𝓝 (F x₀), ∃ x ∈ U, F x = p ∧ P p x)
    (hR : ∀ (N : Set Y) (inv : Y → X),
      (∀ p ∈ N, inv p ∈ U ∧ F (inv p) = p) → ContinuousOn inv N) :
    ∃ J : OpenPartialHomeomorph X Y, x₀ ∈ J.source ∧ J x₀ = F x₀ ∧
      ∀ x ∈ J.source, x ∈ U ∧ J x = F x ∧ P (J x) x := by
  classical
  obtain ⟨N, hN, hNo, hn⟩ := _root_.mem_nhds_iff.1 hCov
  let inv (p : Y) : X := if hp : p ∈ N then (hN hp).choose else x₀
  have hInv (p : Y) (hp : p ∈ N) : inv p ∈ U ∧ F (inv p) = p ∧ P p (inv p) := by
    simpa only [inv, dite_eq_left hp] using (hN hp).choose_spec
  have hic := hR N inv (fun p hp ↦ ⟨(hInv p hp).1, (hInv p hp).2.1⟩)
  let J := roundDiscMarkedOpenChart F inv hU hNo hF hic hInj
    (fun p hp ↦ (hInv p hp).1) (fun p hp ↦ (hInv p hp).2.1)
  refine ⟨J, ⟨hx₀, hn⟩, rfl, ?_⟩
  intro x hx
  have hN' : F x ∈ N := hx.2
  have hInv' : inv (F x) = x := J.left_inv hx
  have hp := (hInv (F x) hN').2.2
  rw [hInv'] at hp
  exact ⟨hx.1, rfl, hp⟩

end JainFirst.PaperFaithful.Pearl2
