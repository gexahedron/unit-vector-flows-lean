module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Relative
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! For these self pairs, all integral second relative classes belong
to the relative Hurewicz image used by capped Floer theory. -/

public noncomputable section

open CategoryTheory Set TauCeti

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

variable {M : Type} [TopologicalSpace M] [SimplyConnectedSpace M]
  (L : Set M) [PathConnectedSpace L]

/-- Degree-two relative Hurewicz is onto for a path-connected brane in
a simply connected ambient space. The brane may have nontrivial π₁. -/
theorem selfBrane_relativeHurewicz_surjective (b : L) :
    Function.Surjective fun a : RelHomotopyGroup (Fin 1) ⟨TopPair.ofSubset (X := TopCat.of M) L,b⟩ ↦
      (RelHomotopyGroup.hurewicz (ModuleCat.of ℤ ℤ) 1 a).hom 1 := by
  refine RelHomotopyGroup.surjective_hurewicz (Y := TopCat.of M) (B := L) (n := 0) b
    (fun x ↦ ⟨(b : M),b.property,PathConnectedSpace.joined x (b : M)⟩)
    (isPathConnected_iff_pathConnectedSpace.2 inferInstance) ?_
  intro k hk
  obtain rfl : k = 0 := by omega
  refine RelHomotopyGroup.subsingleton_of_subsingleton_homotopyGroup
    (N := Fin 0) (X := ⟨TopPair.ofSubset (X := TopCat.of M) L,b⟩) ?_ ?_
  · change Subsingleton (HomotopyGroup (Fin 0) L b)
    exact HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
  · change Subsingleton (HomotopyGroup (Option (Fin 0)) M b.val)
    have : Subsingleton (HomotopyGroup (Fin 1) M b.val) :=
      HomotopyGroup.pi1EquivFundamentalGroup.subsingleton
    exact (HomotopyGroup.congrEquiv (finSuccEquiv 0)).symm.subsingleton

end JainFirst.Floer
