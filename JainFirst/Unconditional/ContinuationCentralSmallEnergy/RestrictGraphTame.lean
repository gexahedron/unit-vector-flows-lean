module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.OpenTameRegion
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff

/-! The compact graph may be viewed in its original open tame neighborhood;
the form and structure are restrictions, not replacements. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def restrictGraphStructure (J : SmoothAlmostComplexStructure I M) (U : Opens M) :
    SmoothAlmostComplexStructure I U :=
  ((J.toContMDiff ⊤).restrictOpen U).toSmooth

theorem restrictGraphStructure_tame {form : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} (U : Opens M)
    (hU : (U : Set M) ⊆ graphTameLocus form J) :
    SmoothTwoForm.Tames (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val form)
      (restrictGraphStructure J U) := by
  rw [SmoothTwoForm.tames_iff]
  intro x v hv
  change 0 < (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val form).eval₂ x v
    (restrictGraphStructure J U x v)
  rw [SmoothForm.eval₂_mpullback, Manifold.mfderiv_subtype_val]
  have hJ : restrictGraphStructure J U x v = (Manifold.tangentSpaceOpenEquiv (I := I) x).symm
      (J (x : M) (Manifold.tangentSpaceOpenEquiv (I := I) x v)) := by
    rw [restrictGraphStructure, ContMDiffAlmostComplexStructure.toSmooth_apply,
      ContMDiffAlmostComplexStructure.restrictOpen_apply,
      SmoothAlmostComplexStructure.toContMDiff_apply]
  erw [hJ, ContinuousLinearEquiv.apply_symm_apply]
  exact hU x.property _ (fun h ↦ hv ((Manifold.tangentSpaceOpenEquiv (I := I) x).injective
    (h.trans (map_zero _).symm)))

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.restrictGraphStructure_tame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.restrictGraphStructure_tame
