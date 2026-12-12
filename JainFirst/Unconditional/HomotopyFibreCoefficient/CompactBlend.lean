module

public import JainFirst.Unconditional.HomotopyFibreCoefficient.Profiles
public import JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import Mathlib.Tactic.Linarith
import all JainFirst.Floer.ContinuationCore
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Interpolation of the actual compact structures

The two Cayley paths use their original compatible endpoints. When the
arguments agree on the same constant tail, each path has its corresponding
endpoint value. At interior arguments use equality of the frozen structures.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.HomotopyFibreCoefficient

open JainFirst.Pairwise JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.NativeInterface.V2 JainFirst.Unconditional.ContinuationData
  NativeRelativeContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => ℝ × ℝ
local notation "Λ" => HilbertParameters

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

theorem freeze_eq {F : SmoothFamily form} {T S : ℝ} {a b : Point}
    (h : AgreesAt (F.data T) (F.data S) a b) :
    F.complexStructure.freezeSmooth (T,a) = F.complexStructure.freezeSmooth (S,b) := by
  apply SmoothAlmostComplexStructure.ext
  intro x v
  change (F.complexStructure.freezeSmooth (T,a)).toEndomorphism x v =
    (F.complexStructure.freezeSmooth (S,b)).toEndomorphism x v
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply,
    ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
  exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L v) (h.2 x)

theorem SameProfile.blend [FiniteDimensional ℝ E]
    (F G : SmoothFamily form) (g : ℝ × Point → ℝ)
    (hg : ContMDiff (ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ) ∞ g)
    {T S : ℝ} {a b : Point} (h : SameProfile (g (T,a)) (g (S,b)))
    (hF : AgreesAt (F.data T) (F.data S) a b)
    (hG : AgreesAt (G.data T) (G.data S) a b) :
    AgreesAt ((SmoothFamily.blend F G g hg).data T)
      ((SmoothFamily.blend F G g hg).data S) a b := by
  rcases h with he | hL | hR
  · constructor
    · intro x
      change F.hamiltonian ((T,a),x) + Real.smoothTransition (g (T,a)) *
        (G.hamiltonian ((T,a),x) - F.hamiltonian ((T,a),x)) =
        F.hamiltonian ((S,b),x) + Real.smoothTransition (g (S,b)) *
        (G.hamiltonian ((S,b),x) - F.hamiltonian ((S,b),x))
      have hf : F.hamiltonian ((T,a),x) = F.hamiltonian ((S,b),x) := hF.1 x
      have hh : G.hamiltonian ((T,a),x) = G.hamiltonian ((S,b),x) := hG.1 x
      rw [he,hf,hh]
    · intro x
      change (SmoothFamily.blendStructure F G g (T,a)).toEndomorphism x =
        (SmoothFamily.blendStructure F G g (S,b)).toEndomorphism x
      unfold SmoothFamily.blendStructure
      rw [he,(F.freeze_compatible (T,a)).cayleyPath_congr (G.freeze_compatible (T,a)).tames
        (F.freeze_compatible (S,b)) (G.freeze_compatible (S,b)).tames
        (freeze_eq hF) (freeze_eq hG)]
  · exact (SmoothFamily.blend_left F G g hg hL.1).trans
      (hF.trans (SmoothFamily.blend_left F G g hg hL.2).symm)
  · exact (SmoothFamily.blend_right F G g hg hR.1).trans
      (hG.trans (SmoothFamily.blend_right F G g hg hR.2).symm)

theorem SameProfile.member {D₀ : ContinuationData form} {A B : StripData form}
    {O K : Set M} (Q : AdmissibleContinuationFamily D₀ A B O K)
    {u v : ℝ} (h : SameProfile u v) (c : HilbertParameters) (t : ℝ) :
    AgreesAt (Q.data c) (Q.data c) (u,t) (v,t) := by
  rcases h with h | h | h
  · subst u
    exact AgreesAt.refl _ _
  · exact (agreesAt_of_exact (Q.exact_negative c) h.1 0 t).trans
      (agreesAt_of_exact (Q.exact_negative c) h.2 0 t).symm
  · exact (agreesAt_of_exact (Q.exact_positive c) h.1 0 t).trans
      (agreesAt_of_exact (Q.exact_positive c) h.2 0 t).symm

theorem SameProfile.direction {D₀ : ContinuationData form} {A B : StripData form}
    {O K : Set M} (Q : AdmissibleContinuationFamily D₀ A B O K)
    {u v : ℝ} (h : SameProfile u v) (c : HilbertParameters) (t : ℝ) (x : M) :
    Q.perturbation c ((u,t),x) = Q.perturbation c ((v,t),x) := by
  have hc := (h.member Q c t).1 x
  have hz := (h.member Q 0 t).1 x
  simp only [Q.data_def,ContinuationData.perturbHamiltonian_apply,one_smul,
    Q.perturbation_zero,sub_zero] at hc hz
  linarith

end JainFirst.Unconditional.HomotopyFibreCoefficient
