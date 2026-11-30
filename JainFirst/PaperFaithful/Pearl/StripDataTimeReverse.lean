module

public import JainFirst.Floer.Strip
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Reversing strip time for the affine half-turn reverses the
Hamiltonian coefficient and reparametrizes the compatible structure. -/

@[expose] public noncomputable section

open TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

def stripTimeReversal : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun t ↦ 1 - t, (contDiff_const.sub contDiff_id).contMDiff⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

private theorem stripTimeReversal_tangentEndomorphism (P : StripData form) (t : ℝ) (x : M) :
    (P.complexStructure.comp stripTimeReversal).tangentEndomorphism (t,x) =
      P.complexStructure.tangentEndomorphism (1 - t,x) := by
  simp only [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
    ContMDiffAlmostComplexStructureFamily.comp_toEndomorphism_apply]
  rfl

/-- The smooth pair profile of the same perturbation in reversed strip time. -/
def StripData.reverseTime (P : StripData form) : StripData form where
  hamiltonian := ⟨fun p ↦ -P.hamiltonian (1 - p.1,p.2),
    (P.hamiltonian.contMDiff.comp
      ((stripTimeReversal.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).neg⟩
  complexStructure := P.complexStructure.comp stripTimeReversal
  tame t x v hv := by
    rw [stripTimeReversal_tangentEndomorphism]
    exact P.tame (1 - t) x v hv
  invariant t x v w := by
    rw [stripTimeReversal_tangentEndomorphism]
    exact P.invariant (1 - t) x v w

@[simp] theorem StripData.reverseTime_hamiltonian (P : StripData form) (t : ℝ) (x : M) :
    P.reverseTime.hamiltonian (t,x) = -P.hamiltonian (1 - t,x) := rfl

@[simp] theorem StripData.reverseTime_endomorphism (P : StripData form) (t : ℝ) (x : M) :
    P.reverseTime.complexStructure.tangentEndomorphism (t,x) =
      P.complexStructure.tangentEndomorphism (1 - t,x) :=
  stripTimeReversal_tangentEndomorphism P t x

end JainFirst.Floer
