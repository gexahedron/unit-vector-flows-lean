module

public import JainFirst.Unconditional.FixedContinuationChain.Represents

/-! Reference caps may be any fixed function of the full chord and clock. Both endpoint contributions cancel over the signed source minus the matched chain. -/


@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Function Manifold Set TauCeti
open scoped unitInterval ContDiff Manifold

namespace JainFirst.Unconditional.FixedContinuationChain

open JainFirst.Unconditional.CrossBlock

open JainFirst.Floer JainFirst.Native.StripAnalysis JainFirst.Pairwise
open JainFirst.Pairwise.TrineThomChain JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

local notation "Fₘ" D:max => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "Core" D:max => mixedStageCobordismRelativeComplexCore D
local notation "DetCore" D:max => mixedStageCobordismRelativeDeterminantCore D
local notation "Ref" D:max => mixedStageCobordismRelativeReference D
local notation "Q" => squareBoundaryPair

attribute [local instance] complexEuclideanRealInnerProduct


theorem matched_cap_difference {X B : Type*} [AddCommGroup B] {N : ℕ}
    (cap : X → B) {o i : X} {a b : Fin (N+1) → X} (A : B) (F : Fin (N+1) → B)
    (ho : a 0 = o) (hi : b (Fin.last N) = i) (hm : ∀ j : Fin N, b j.castSucc = a j.succ) :
    (A + cap i - cap o) - ∑ j, (F j + cap (b j) - cap (a j)) = A - ∑ j, F j := by
  simp only [add_sub_assoc,Finset.sum_add_distrib]
  rw [sum_end_differences (fun j ↦ cap (a j)) (fun j ↦ cap (b j))
    (fun j ↦ congrArg cap (hm j)),ho,hi]
  abel


end JainFirst.Unconditional.FixedContinuationChain
