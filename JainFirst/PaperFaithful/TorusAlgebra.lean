module

public import JainFirst.CliffordClosedOpenCompletion
import all JainFirst.EquatorCompletion
import all JainFirst.CliffordClosedOpenCompletion
import all JainFirst.KoszulJacobian
import all JainFirst.Floer.CliffordCompletion

/-!
# The algebraic torus step, with its geometric limitation explicit

This assembles the critical-value, completion and Koszul-map results used in the
proof of Theorem 3.1. It concerns the canonical algebraic Koszul complex and its
canonical map. No equality with a geometrically counted closed-open map is asserted.
In particular this theorem does not discharge Smith's Proposition C.7 for a chord model.
-/

public noncomputable section

open JainFirst.EquatorJacobian JainFirst.Floer

namespace JainFirst.PaperFaithful

/-- Every family of nonzero sphere weights has a critical completion with zero critical
value, potential in the square of its maximal ideal, and bijective canonical Koszul map.
No nondegeneracy or reducedness hypothesis is used. -/
theorem torus_algebraic_step
    {k ι : Type} [Field k] [CharP k 2] [IsAlgClosed k] [Fintype ι] [DecidableEq ι]
    (q : ι → kˣ) :
    ∃ roots : ι → kˣ,
      (∀ i, (roots i : k) ^ 2 = (q i : k)) ∧
      evaluation roots (laurentPotential (fun i ↦ (q i : k))) = 0 ∧
      algebraMap (Laurent ι k) (Completion roots)
        (laurentPotential (fun i ↦ (q i : k))) ∈
          IsLocalRing.maximalIdeal (Completion roots) ^ 2 ∧
      Function.Bijective (completedClosedOpen roots
        (koszulComplex ι (fun i ↦ (q i : k)))
        (CliffordClosedOpen.koszulLengthZero (fun i ↦ (q i).ne_zero))) := by
  obtain ⟨roots, hroot, hmap⟩ :=
    CliffordClosedOpen.exists_completed_koszulLengthZero_bijective q
  exact ⟨roots, hroot, evaluation_potential roots hroot,
    completedPotential_mem_maximalIdeal_sq roots hroot, hmap⟩

end JainFirst.PaperFaithful
