module

public import JainFirst.Floer.ContinuationCore
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CayleyPath
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Abel
import Mathlib.Geometry.Manifold.Algebra.Structures
import all JainFirst.Floer.ContinuationCore
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Native cylindrical continuation between independently chosen strip data

This constructs the actual PDE between a graph-stage datum and a separately
selected common-image datum, before putting the latter in the final-time
frame. The Hamiltonian is affinely interpolated, while the compatible target
structures are interpolated in Cayley coordinates. Outside the transition
window both parts of the equation are literally the prescribed ones. No
relationship between the two Hamiltonians or the two structures is required.

This construction alone does not assert regularity, compactness or a count
of solutions of the resulting continuation equation.
-/

@[expose] public noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "S" => 𝓘(ℝ, ℝ × ℝ)

/-- The actual smooth affine interpolation of the native Hamiltonians.
The clock may be chosen, translated, or run back and forth. -/
def cylindricalInterpolationHamiltonian (P Q : StripData form)
    (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) : C^∞⟮(S).prod I, (ℝ × ℝ) × M; 𝓘(ℝ), ℝ⟯ := by
  let r : (ℝ × ℝ) × M → ℝ × M := fun q ↦ (q.1.2, q.2)
  have hr : ContMDiff ((S).prod I) (𝓘(ℝ).prod I) ∞ r :=
    (contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hχ : ContMDiff ((S).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × ℝ) × M ↦ Real.smoothTransition (a q.1.1)) :=
    (Real.smoothTransition.contDiff.comp (ha.comp contDiff_fst)).contMDiff.comp contMDiff_fst
  let h₀ := P.hamiltonian.contMDiff.comp hr
  let h₁ := Q.hamiltonian.contMDiff.comp hr
  have hMul : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_fst.mul contDiff_snd).contMDiff
  exact ⟨fun q ↦ P.hamiltonian (r q) + Real.smoothTransition (a q.1.1) *
    (Q.hamiltonian (r q) - P.hamiltonian (r q)), h₀.add (hMul.comp (hχ.prodMk (h₁.sub h₀)))⟩

@[simp] theorem cylindricalInterpolationHamiltonian_apply (P Q : StripData form)
    (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (z : ℝ × ℝ) (x : M) :
    cylindricalInterpolationHamiltonian P Q a ha (z, x) = P.hamiltonian (z.2, x) +
      Real.smoothTransition (a z.1) * (Q.hamiltonian (z.2, x) - P.hamiltonian (z.2, x)) := rfl

theorem stripData_freezeSmooth_compatible (P : StripData form) (t : ℝ) :
    form.Compatible (P.complexStructure.freezeSmooth t) := by
  refine ⟨SmoothTwoForm.invariant_iff.mpr ?_, SmoothTwoForm.tames_iff.mpr ?_⟩
  · intro x u v
    change form.eval₂ x ((P.complexStructure.freezeSmooth t).toEndomorphism x u)
      ((P.complexStructure.freezeSmooth t).toEndomorphism x v) = _
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    exact P.invariant t x u v
  · intro x u hu
    change 0 < form.eval₂ x u ((P.complexStructure.freezeSmooth t).toEndomorphism x u)
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    exact P.tame t x u hu

variable [FiniteDimensional ℝ E]

/-- At each longitudinal slice take the Cayley path between the two actual
smooth end structures frozen at the same transverse time. -/
def cylindricalInterpolationStructure (P Q : StripData form)
    (a : ℝ → ℝ) (z : ℝ × ℝ) : SmoothAlmostComplexStructure I M :=
  (stripData_freezeSmooth_compatible P z.2).cayleyPath
    (stripData_freezeSmooth_compatible Q z.2).tames (a z.1)

/-- Compatibility holds everywhere along the actual joining path. -/
theorem cylindricalInterpolationStructure_compatible (P Q : StripData form)
    (a : ℝ → ℝ) (z : ℝ × ℝ) :
    form.Compatible (cylindricalInterpolationStructure P Q a z) :=
  (stripData_freezeSmooth_compatible P z.2).compatible_cayleyPath
    (stripData_freezeSmooth_compatible Q z.2) (a z.1)

/-- The path is jointly smooth in the two domain variables and target point. -/
def cylindricalInterpolationComplexFamily (P Q : StripData form)
    (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) :
    ContMDiffAlmostComplexStructureFamily I M S (ℝ × ℝ) ⊤ := by
  let K (D : StripData form) (z : ℝ × ℝ) := D.complexStructure.freezeSmooth z.2
  have hpr : ContMDiff ((S).prod I) (𝓘(ℝ).prod I) ∞
      (fun q : (ℝ × ℝ) × M ↦ (q.1.2, q.2)) :=
    (contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hK (D : StripData form) :
      ContMDiff ((S).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun q : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
          ((K D q.1).toEndomorphism q.2)) := by
    apply (D.complexStructure.contMDiff_tangentEndomorphism.comp hpr).congr
    intro q
    simp only [Function.comp_apply, K,
      ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    congr 1
    ext v
    exact (D.complexStructure.tangentEndomorphism_apply (q.1.2, q.2) v).symm
  have hτ : ContMDiff S 𝓘(ℝ) ∞ (fun z : ℝ × ℝ ↦ a z.1) :=
    (ha.comp contDiff_fst).contMDiff
  refine ContMDiffAlmostComplexStructureFamily.ofContMDiff
    (fun q ↦ (cylindricalInterpolationStructure P Q a q.1).toEndomorphism q.2) ?_ ?_
  · exact SmoothTwoForm.Compatible.contMDiff_cayleyPath_family
      (K₀ := K P) (K₁ := K Q) (fun z ↦ stripData_freezeSmooth_compatible P z.2)
      (fun z ↦ (stripData_freezeSmooth_compatible Q z.2).tames) (hK P) (hK Q) hτ
  · intro q v
    exact (cylindricalInterpolationStructure P Q a q.1).apply_apply q.2 v

/-- Concrete native continuation data with an arbitrary smooth longitudinal
clock. Take `id` for the one-way comparison. -/
def cylindricalInterpolation (P Q : StripData form)
    (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) : ContinuationData form where
  hamiltonian := cylindricalInterpolationHamiltonian P Q a ha
  complexStructure := cylindricalInterpolationComplexFamily P Q a ha
  tame z x v hv := by
    change 0 < form.eval₂ x v ((cylindricalInterpolationStructure P Q a z).toEndomorphism x v)
    exact (SmoothTwoForm.tames_iff.mp
      (cylindricalInterpolationStructure_compatible P Q a z).tames) x v hv
  invariant z x v w := by
    change form.eval₂ x ((cylindricalInterpolationStructure P Q a z).toEndomorphism x v)
      ((cylindricalInterpolationStructure P Q a z).toEndomorphism x w) = _
    exact (SmoothTwoForm.invariant_iff.mp
      (cylindricalInterpolationStructure_compatible P Q a z).invariant) x v w

/-- The native continuation datum from the positive-end datum `Q` to the
negative-end datum `P`, using the actual strip convention for input/output. -/
def cylindricalContinuationBetween (P Q : StripData form) : ContinuationData form :=
  cylindricalInterpolation P Q id contDiff_id

/-- The true negative-end Hamiltonian and complex structure, before taking
any limit of solutions. -/
theorem cylindricalInterpolation_negative (P Q : StripData form)
    (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) {s : ℝ} (hs : a s ≤ 0) :
    (∀ t x, (cylindricalInterpolation P Q a ha).hamiltonian ((s, t), x) =
      P.hamiltonian (t, x)) ∧
    (∀ t x, (cylindricalInterpolation P Q a ha).complexStructure.tangentEndomorphism
      ((s, t), x) = P.complexStructure.tangentEndomorphism (t, x)) := by
  constructor
  · intro t x
    change cylindricalInterpolationHamiltonian P Q a ha ((s, t), x) = _
    rw [cylindricalInterpolationHamiltonian_apply, Real.smoothTransition.zero_of_nonpos hs,
      zero_mul, add_zero]
  · intro t x
    change (cylindricalInterpolationStructure P Q a (s, t)).toEndomorphism x = _
    unfold cylindricalInterpolationStructure
    rw [SmoothTwoForm.Compatible.cayleyPath_of_nonpos _ _ hs,
      ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    rfl

/-- The true positive-end Hamiltonian and complex structure, before taking
any limit of solutions. -/
theorem cylindricalInterpolation_positive (P Q : StripData form)
    (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) {s : ℝ} (hs : 1 ≤ a s) :
    (∀ t x, (cylindricalInterpolation P Q a ha).hamiltonian ((s, t), x) =
      Q.hamiltonian (t, x)) ∧
    (∀ t x, (cylindricalInterpolation P Q a ha).complexStructure.tangentEndomorphism
      ((s, t), x) = Q.complexStructure.tangentEndomorphism (t, x)) := by
  constructor
  · intro t x
    change cylindricalInterpolationHamiltonian P Q a ha ((s, t), x) = _
    rw [cylindricalInterpolationHamiltonian_apply, Real.smoothTransition.one_of_one_le hs, one_mul]
    abel
  · intro t x
    change (cylindricalInterpolationStructure P Q a (s, t)).toEndomorphism x = _
    unfold cylindricalInterpolationStructure
    rw [SmoothTwoForm.Compatible.cayleyPath_of_one_le _ _ hs,
      ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    rfl

end JainFirst.Floer
