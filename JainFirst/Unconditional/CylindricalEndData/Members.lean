module

public import JainFirst.Unconditional.CylindricalEndData.Construction
public import JainFirst.Unconditional.CylindricalEndData.FirstLemmas
import all JainFirst.Floer.V4.PairExistence.ChordFlowPhysicalFreeRegion

/-!
# Package M of `cylindrical-test-curves--end-perturbations`: what every member keeps

`membersOfFamily : MembersOfFamily G φ edge hRef upper hUpper hR`. For every end family `Q` (any height with the
compact end hypotheses, any collar) and every parameter and index: the Hamiltonian; the slices `Jref` at time `0`
and `upper i` at time `1` (the permitted region avoids `t ∉ (0, 1)`); the seed's structure on the moving collar
(chord germs); the seed at `p = 0`; endpoint nondegeneracy, finite chord carriers and the common final-frame lower
slice from the first lemmas (`FirstLemmas.lean`).
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndData

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Native.Slice.Block.F3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Fₛ" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))
local notation "P" => originalHeightData hRef upper hUpper

private theorem stripData_eq_of' {A B : StripData (sphereProductForm (Dart E))}
    (hH : A.hamiltonian = B.hamiltonian) (hJ : A.complexStructure = B.complexStructure) :
    A = B := by
  rcases A with ⟨HA, JA, tA, iA⟩
  rcases B with ⟨HB, JB, tB, iB⟩
  dsimp only at hH hJ
  subst hH hJ
  rfl

/-- **Package M.** -/
theorem membersOfFamily : MembersOfFamily G φ edge hRef upper hUpper hR := by
  intro a hEnd hFinite U Q p i
  have hNotFree (t : ℝ) (ht : t = 0 ∨ t = 1) (x : Mₛ) :
      (t, x) ∉ endFreeRegion hRef upper hUpper a U := by
    intro h
    have h1 := (endFreeRegion_subset hRef upper hUpper a U h).1
    rcases ht with rfl | rfl
    · exact lt_irrefl _ h1.1
    · exact lt_irrefl _ h1.2
  have hSlice (j : Finset E × Bool) (t : ℝ) (ht : t = 0 ∨ t = 1) :
      (Q.data p j).complexStructure.freezeSmooth t = (P a j).complexStructure.freezeSmooth t :=
    freezeSmooth_eq_of_tangentEndomorphism_eq fun x v ↦
      DFunLike.congr_fun (Q.frozen p j (t, x) (Or.inr (hNotFree t ht x))) v
  have hLower (j : Finset E × Bool) : (Q.data p j).complexStructure.freezeSmooth 0 = Jref :=
    (hSlice j 0 (Or.inl rfl)).trans (seed_freeze_zero hRef upper hUpper a j)
  have hFlow : chordFlow (P a i) = chordFlow (P a (∅, false)) :=
    chordFlow_eq_of_hamiltonian (by
      ext z
      exact Eq.refl (sphereProductHeight a z.2))
  refine ⟨Q.sameHamiltonian p i, hLower i,
    (hSlice i 1 (Or.inr rfl)).trans (seed_freeze_one hRef upper hUpper a i), ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    apply Q.frozen p i q (Or.inr ?_)
    intro h
    have hq' : chordFlow (P a (∅, false)) q.1 0 q.2 ∈ U := by
      rw [← hFlow]
      exact hq
    exact h.2 hq'
  · apply stripData_eq_of' (Q.sameHamiltonian 0 i)
    apply ContMDiffAlmostComplexStructureFamily.ext
    intro q v
    exact DFunLike.congr_fun (Q.frozen 0 i q (Or.inl rfl)) v
  · exact (nondegenerateChordEndpoints_iff_of_hamiltonian (Q.sameHamiltonian p i) _ _).2 (hEnd i)
  · exact ((chordEquivOfHamiltonian (Q.sameHamiltonian p i) _ _).finite_iff).2 (hFinite i)
  · intro j
    exact finalFrame_freezeSmooth_zero_eq
      ((Q.sameHamiltonian p i).trans (Q.sameHamiltonian p j).symm)
      ((hLower i).trans (hLower j).symm)

end JainFirst.Unconditional.CylindricalEndData
