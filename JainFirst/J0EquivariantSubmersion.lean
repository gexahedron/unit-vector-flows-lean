module

public import TauCeti.Geometry.Manifold.RegularValue.Fibre
public import JainFirst.J0EquivariantEvaluation
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Smooth equivariant evaluation is submersive over a free homogeneous base

For an equivariant map to a Lie group acting by translation, the orbit through each
point supplies a smooth right section. Differentiating that section proves that
evaluation is a submersion. If the source and base dimensions agree, compact source
then gives finite fibres over every point, without a generic-value restriction.
-/

public noncomputable section

open Function Module Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst

variable {E F H H' G X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [TopologicalSpace X] [ChartedSpace H' X]
  [MulAction G X] [ContMDiffSMul I J 1 G X]

/-- The smooth orbit section through each point makes an equivariant map to the
translation action of a Lie group regular at every point of its source. -/
theorem isRegularPoint_equivariantEvaluation (f : X → G)
    (hf : MDifferentiable J I f)
    (heq : ∀ (g : G) x, f (g • x) = g * f x) (x : X) :
    IsRegularPoint J I f x := by
  let s (g : G) : X := (g * (f x)⁻¹) • x
  have hs : ContMDiff I J 1 s :=
    (contMDiff_id.mul contMDiff_const).smul contMDiff_const
  have hsx : s (f x) = x := by simp [s]
  have hfs : f ∘ s = id := by
    funext g
    simp [s, heq, mul_assoc]
  have h := mfderiv_comp (f x) (hf (s (f x)))
    ((hs.mdifferentiable (by simp)) (f x))
  rw [hfs, mfderiv_id, hsx] at h
  apply isRegularPoint_iff.2
  intro v
  exact ⟨mfderiv I J s (f x) v, (DFunLike.congr_fun h v).symm⟩

/-- Every point is a regular value of a smooth equivariant evaluation map to a free
homogeneous base, after identifying that base with the group. -/
theorem isRegularValue_equivariantEvaluation (f : X → G)
    (hf : MDifferentiable J I f)
    (heq : ∀ (g : G) x, f (g • x) = g * f x) (p : G) :
    IsRegularValue J I f p := by
  rw [isRegularValue_iff]
  intro x _
  exact isRegularPoint_equivariantEvaluation f hf heq x

/-- In equal finite dimensions, smooth equivariance gives a covering. Discreteness
of the actual identity fibre is proved from submersivity and the dimension equality. -/
theorem isCoveringMap_equivariantEvaluation_of_smooth
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (f : X → G) (hf : ContMDiff J I 1 f)
    (heq : ∀ (g : G) x, f (g • x) = g * f x)
    (hdim : finrank ℝ F = finrank ℝ E) : IsCoveringMap f := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := I) (n := ∞)
  have : ContinuousSMul G X := ContMDiffSMul.continuousSMul (I := I) (I' := J) 1
  have hd := (isRegularValue_equivariantEvaluation f (hf.mdifferentiable (by simp))
    heq (1 : G)).isDiscrete_preimage hdim
  have hd' : DiscreteTopology {x // f x = 1} := by
    have he : f ⁻¹' {1} = {x | f x = 1} := by ext x; simp
    rw [he] at hd
    exact hd.to_subtype
  exact isCoveringMap_equivariantEvaluation f hf.continuous heq

/-- In equal finite dimensions, compactness makes every fibre finite. The statement
uses the actual set-theoretic fibre of evaluation. -/
theorem finite_equivariantEvaluationFiber_of_smooth
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [CompactSpace X] [T2Space G]
    (f : X → G) (hf : ContMDiff J I 1 f)
    (heq : ∀ (g : G) x, f (g • x) = g * f x)
    (hdim : finrank ℝ F = finrank ℝ E) (p : G) :
    Finite {x // f x = p} :=
  ((isRegularValue_equivariantEvaluation f (hf.mdifferentiable (by simp)) heq p).finite_preimage
    hdim hf.continuous).to_subtype

end JainFirst
