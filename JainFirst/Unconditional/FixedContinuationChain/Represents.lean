module

public import JainFirst.Unconditional.FixedContinuationChain.PhysicalPiece

/-! Index an actual labelled class by a tapered representative with the very same full faces. The chain is enumerated from output to input in the signed-square convention. -/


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


namespace Piece

variable {D : Type} [Fintype D] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR) {L : Bool → Set (Xₘ D)}
  (C : MixedStageCobordismRelativeSections D L)
  (c : (ℝ × (I → Xₘ D)) → ℝ)

local notation "Key" => ℝ × (I → Xₘ D)
local notation "Cl" => PolygonClass (TopCat.of (Xₘ D)) L

def Represents (o i : Key) (A : Cl) (k : ℤ) : Prop :=
  ∃ p : Piece W L, p.face false = o ∧ p.face true = i ∧ p.classAt 1 = A ∧ Indexed C c p k

theorem represented_chain
    {N : ℕ} {o i : Key} {a b : Fin (N+1) → Key}
    {A : Cl} {B : Fin (N+1) → Cl} {k : ℤ} {l : Fin (N+1) → ℤ}
    (ho : a 0 = o) (hi : b (Fin.last N) = i) (hm : ∀ j : Fin N, b j.castSucc = a j.succ)
    (hu : Represents W C c o i A k)
    (hv : ∀ j, Represents W C c (a j) (b j) (B j) (l j)) :
    ∃ Z : (PolygonClass.boundary (X := TopCat.of (Xₘ D)) L).ker,
      Z.val = A - ∑ j, B j ∧ k - ∑ j, l j = C.maslov Z := by
  obtain ⟨p,hpo,hpi,hp,hu⟩ := hu
  unfold Represents at hv
  choose q hqo hqi hq hv using hv
  obtain ⟨Z,hZ,hI⟩ := chain_index C c p q
    ((hqo 0).trans (ho.trans hpo.symm))
    ((hqi _).trans (hi.trans hpi.symm))
    (fun j ↦ (hqi _).trans ((hm j).trans (hqo _).symm)) hu hv
  refine ⟨Z,?_,hI⟩
  simpa only [hp,hq] using hZ

end Piece


end JainFirst.Unconditional.FixedContinuationChain
