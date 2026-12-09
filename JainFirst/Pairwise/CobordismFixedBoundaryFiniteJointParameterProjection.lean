module

public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointZeroChart
public import TauCeti.Analysis.Fredholm.Parametric
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Literal finite-parameter projection of a weighted joint zero chart

The inverse of the already constructed zero chart is differentiated in
its original kernel coordinates. Injectivity persists on an explicit
open part of the very same chart. Because the nearby joint Fredholm
linearization is onto and has constant index, its kernel is exactly the
image of the inverse derivative there.
-/

public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointZeroChart

set_option autoImplicit false

variable {X P Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : X × P → Y} {D : X × P →L[ℝ] Y} {U : Set (X × P)} {hzero : f 0 = 0}
  (Z : CobordismFixedBoundaryFiniteJointZeroChart f D U hzero)

/-- The original inverse zero chart with values in the ambient product. -/
@[expose] def ambientInverse (k : D.ker) : X × P :=
  ((Z.chart.symm k : ↥{q | f q = 0}) : X × P)

/-- Forget the state of the actual zero named by the chart coordinate. -/
@[expose] def parameterProjection (k : D.ker) : P := (Z.ambientInverse k).2

theorem ambientInverse_zero : Z.ambientInverse 0 = 0 := by
  change ((Z.chart.symm 0 : ↥{q | f q = 0}) : X × P) = 0
  rw [Z.inverse_origin]

theorem parameterProjection_zero : Z.parameterProjection 0 = 0 :=
  congrArg Prod.snd Z.ambientInverse_zero

theorem chart_target_zero : (0 : D.ker) ∈ Z.chart.target := by
  have hz : (⟨0,hzero⟩ : ↥{q | f q = 0}) ∈ Z.chart.source := by
    rw [Z.chart_source]
    exact Z.neighborhood_zero
  rw [← Z.chart_origin]
  exact Z.chart.map_source hz

theorem ambientInverse_mem (k : D.ker) (hk : k ∈ Z.chart.target) :
    Z.ambientInverse k ∈ U := by
  have h := Z.chart.map_target hk
  rw [Z.chart_source] at h
  exact Z.neighborhood_subset h

theorem ambientInverse_smooth : ContDiffOn ℝ ∞ Z.ambientInverse Z.chart.target :=
  Z.inverse_smooth

theorem parameterProjection_smooth : ContDiffOn ℝ ∞ Z.parameterProjection Z.chart.target :=
  Z.ambientInverse_smooth.snd

theorem hasStrictFDerivAt_parameterProjection_zero :
    HasStrictFDerivAt Z.parameterProjection
      ((ContinuousLinearMap.snd ℝ X P).comp D.ker.subtypeL) 0 :=
  Z.inverse_derivative.snd

theorem hasFDerivAt_ambientInverse (k : D.ker) (hk : k ∈ Z.chart.target) :
    HasFDerivAt Z.ambientInverse (fderiv ℝ Z.ambientInverse k) k :=
  ((Z.ambientInverse_smooth.contDiffAt (Z.chart.open_target.mem_nhds hk)).differentiableAt
    (by simp)).hasFDerivAt

/-- The derivative is the literal parameter component of the derivative
of the very same chart inverse, at any point in its target. -/
theorem hasFDerivAt_parameterProjection (k : D.ker) (hk : k ∈ Z.chart.target) :
    HasFDerivAt Z.parameterProjection
      ((ContinuousLinearMap.snd ℝ X P).comp (fderiv ℝ Z.ambientInverse k)) k :=
  (Z.hasFDerivAt_ambientInverse k hk).snd

/-- Shrink by the open immersion condition of the original inverse, not
by replacing its parameter projection or its zero set. -/
@[expose] def tangentTarget : Set D.ker :=
  Z.chart.target ∩ (fderiv ℝ Z.ambientInverse) ⁻¹' {A | Injective A}

section FiniteKernel

variable [FiniteDimensional ℝ D.ker]

theorem isOpen_tangentTarget : IsOpen Z.tangentTarget :=
  (Z.ambientInverse_smooth.continuousOn_fderiv_of_isOpen Z.chart.open_target
    (by simp)).isOpen_inter_preimage Z.chart.open_target ContinuousLinearMap.isOpen_injective

omit [FiniteDimensional ℝ D.ker] in
theorem zero_mem_tangentTarget : (0 : D.ker) ∈ Z.tangentTarget := by
  refine ⟨Z.chart_target_zero, ?_⟩
  have h₀ : fderiv ℝ Z.ambientInverse 0 = D.ker.subtypeL :=
    Z.inverse_derivative.hasFDerivAt.fderiv
  change Injective (fderiv ℝ Z.ambientInverse 0)
  rw [h₀]
  exact Subtype.val_injective

/-- In the actual nearby tangent kernel, the exact inverse derivative is
a continuous linear isomorphism. Its injectivity holds on tangentTarget;
the dimension equality below follows from surjective Fredholmness and
the constant joint index in the fixed-boundary specialization. -/
theorem exists_tangentEquiv {k : D.ker} (hk : k ∈ Z.tangentTarget)
    {A : X × P →L[ℝ] Y} [FiniteDimensional ℝ A.ker]
    (hA : HasFDerivAt f A (Z.ambientInverse k))
    (hdim : Module.finrank ℝ D.ker = Module.finrank ℝ A.ker) :
    ∃ e : D.ker ≃L[ℝ] A.ker, ∀ v, ((e v : A.ker) : X × P) = fderiv ℝ Z.ambientInverse k v := by
  let G := fderiv ℝ Z.ambientInverse k
  have hG : Injective G := hk.2
  have hz : f ∘ Z.ambientInverse = fun _ : D.ker ↦ 0 :=
    funext fun v ↦ (Z.chart.symm v).property
  have hAG := (hA.comp k (Z.hasFDerivAt_ambientInverse k hk.1)).fderiv
  rw [hz, fderiv_const_apply] at hAG
  have ht (v : D.ker) : G v ∈ A.ker := by
    change A (G v) = 0
    exact DFunLike.congr_fun hAG.symm v
  let R := G.codRestrict A.ker ht
  have hi : Injective R := fun _ _ h ↦ hG (congrArg Subtype.val h)
  have ho : Surjective R :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := R.toLinearMap)).1 hi
  let e : D.ker ≃L[ℝ] A.ker :=
    (LinearEquiv.ofBijective R.toLinearMap ⟨hi,ho⟩).toContinuousLinearEquiv
  exact ⟨e, fun _ ↦ rfl⟩

/-- Away from the centre the derivative is the linear parameter
projection of the actual nearby joint kernel, in the chosen coordinates.
In particular its surjectivity is precisely the fixed-parameter
regularity of the actual equation at the corresponding zero. -/
theorem exists_parameterProjection_derivative {k : D.ker} (hk : k ∈ Z.tangentTarget)
    {A₁ : X →L[ℝ] Y} {A₂ : P →L[ℝ] Y} [FiniteDimensional ℝ (A₁.coprod A₂).ker]
    (hA : HasFDerivAt f (A₁.coprod A₂) (Z.ambientInverse k))
    (hOn : Surjective (A₁.coprod A₂))
    (hdim : Module.finrank ℝ D.ker = Module.finrank ℝ (A₁.coprod A₂).ker) :
    ∃ e : D.ker ≃L[ℝ] (A₁.coprod A₂).ker,
      (∀ v, ((e v : (A₁.coprod A₂).ker) : X × P) = fderiv ℝ Z.ambientInverse k v) ∧
      HasFDerivAt Z.parameterProjection ((A₁.parameterProj A₂).comp e.toContinuousLinearMap) k ∧
      (Surjective (fderiv ℝ Z.parameterProjection k) ↔ Surjective A₁) := by
  obtain ⟨e, he⟩ := Z.exists_tangentEquiv hk hA hdim
  have hEq : (ContinuousLinearMap.snd ℝ X P).comp (fderiv ℝ Z.ambientInverse k) =
      (A₁.parameterProj A₂).comp e.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.parameterProj_apply, ContinuousLinearEquiv.coe_coe] using
      congrArg Prod.snd (he v).symm
  have hDer := hEq ▸ Z.hasFDerivAt_parameterProjection k hk.1
  refine ⟨e, he, hDer, ?_⟩
  rw [hDer.fderiv, ← A₁.parameterProj_surjective_iff A₂ hOn]
  change Surjective ((A₁.parameterProj A₂) ∘ e) ↔ Surjective (A₁.parameterProj A₂)
  exact ⟨fun h ↦ h.of_comp, fun h ↦ h.comp e.surjective⟩

/-- The shrunk coordinate target corresponds to all the actual zeros in
one open neighborhood of the original solution. -/
theorem exists_ambient_tangentNeighborhood :
    ∃ W : Set (X × P), IsOpen W ∧ (0 : X × P) ∈ W ∧ W ⊆ U ∧
      Subtype.val ⁻¹' W = Z.chart.symm '' Z.tangentTarget := by
  let S : Set ↥{q | f q = 0} := Z.chart.symm '' Z.tangentTarget
  have ho : IsOpen S :=
    Z.chart.symm.isOpen_image_of_subset_source Z.isOpen_tangentTarget (fun _ hk ↦ hk.1)
  have hs : S ⊆ Subtype.val ⁻¹' Z.neighborhood := by
    rintro z ⟨k,hk,rfl⟩
    rw [← Z.chart_source]
    exact Z.chart.map_target hk.1
  obtain ⟨W₀, hW₀, heq⟩ := isOpen_induced_iff.1 ho
  have hz : (⟨0,hzero⟩ : ↥{q | f q = 0}) ∈ S :=
    ⟨0, Z.zero_mem_tangentTarget, Z.inverse_origin⟩
  have hz₀ : (0 : X × P) ∈ W₀ := by
    change (⟨0,hzero⟩ : ↥{q | f q = 0}) ∈ Subtype.val ⁻¹' W₀
    rw [heq]
    exact hz
  refine ⟨W₀ ∩ Z.neighborhood, hW₀.inter Z.neighborhood_open,
    ⟨hz₀,Z.neighborhood_zero⟩, fun _ h ↦ Z.neighborhood_subset h.2, ?_⟩
  rw [preimage_inter, heq, inter_eq_left.2 hs]

end FiniteKernel

end JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointZeroChart
