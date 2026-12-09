module

public import Mathlib.Topology.DiscreteSubset
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Isolation of transverse strip endpoints

For two transverse embeddings, the difference of their coordinate parametrizations has an
invertible differential at a common point. Its local injectivity isolates the intersection,
with the subspace topology supplied by the embeddings.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst

variable {E F₀ F₁ H H₀ H₁ M N₀ N₁ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- The intersection of two transverse smooth embeddings is discrete. The transversality
condition is that the two differential images are complementary at each common point. -/
theorem isDiscrete_range_inter_of_transverse_embeddings {i₀ : N₀ → M} {i₁ : N₁ → M}
    (hi₀ : IsSmoothEmbedding I₀ I ∞ i₀) (hi₁ : IsSmoothEmbedding I₁ I ∞ i₁)
    (htrans : ∀ p q, i₀ p = i₁ q →
      IsCompl (LinearMap.range (mfderiv I₀ I i₀ p).toLinearMap)
        (LinearMap.range (mfderiv I₁ I i₁ q).toLinearMap)) :
    IsDiscrete (range i₀ ∩ range i₁) := by
  classical
  let X := (range i₀ ∩ range i₁ : Set M)
  change IsDiscrete X
  apply isDiscrete_iff_discreteTopology.mpr
  apply discreteTopology_iff_nhds.mpr
  intro x
  let f₀ (y : X) : N₀ := y.2.1.choose
  let f₁ (y : X) : N₁ := y.2.2.choose
  have hf₀ (y : X) : i₀ (f₀ y) = y.1 := y.2.1.choose_spec
  have hf₁ (y : X) : i₁ (f₁ y) = y.1 := y.2.2.choose_spec
  have hf₀c : Continuous f₀ :=
    hi₀.isEmbedding.isInducing.continuous_iff.mpr (by
      simpa only [Function.comp_def, hf₀] using (continuous_subtype_val :
        Continuous (Subtype.val : X → M)))
  have hf₁c : Continuous f₁ :=
    hi₁.isEmbedding.isInducing.continuous_iff.mpr (by
      simpa only [Function.comp_def, hf₁] using (continuous_subtype_val :
        Continuous (Subtype.val : X → M)))
  let p := f₀ x
  let q := f₁ x
  let χ := extChartAt I x.1
  let U := χ.source
  have hU : IsOpen U := isOpen_extChartAt_source _
  let Ω := (i₀ ⁻¹' U) ×ˢ (i₁ ⁻¹' U)
  have hΩ : IsOpen Ω :=
    (hU.preimage hi₀.isImmersion.contMDiff.continuous).prod
      (hU.preimage hi₁.isImmersion.contMDiff.continuous)
  have hp : (p, q) ∈ Ω := by
    refine ⟨?_, ?_⟩
    · change i₀ (f₀ x) ∈ U
      rw [hf₀]
      exact mem_extChartAt_source x.1
    · change i₁ (f₁ x) ∈ U
      rw [hf₁]
      exact mem_extChartAt_source x.1
  let G (w : N₀ × N₁) := χ (i₀ w.1) - χ (i₁ w.2)
  have hχ : ContMDiffOn I 𝓘(ℝ, E) ∞ χ U := by
    change ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I x.1) (extChartAt I x.1).source
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have hsm₀ : ContMDiffOn (I₀.prod I₁) 𝓘(ℝ, E) ∞ (fun w : N₀ × N₁ ↦ χ (i₀ w.1)) Ω :=
    hχ.comp (hi₀.isImmersion.contMDiff.comp contMDiff_fst).contMDiffOn (fun _ hw ↦ hw.1)
  have hsm₁ : ContMDiffOn (I₀.prod I₁) 𝓘(ℝ, E) ∞ (fun w : N₀ × N₁ ↦ χ (i₁ w.2)) Ω :=
    hχ.comp (hi₁.isImmersion.contMDiff.comp contMDiff_snd).contMDiffOn (fun _ hw ↦ hw.2)
  have hsm : ContMDiffOn (I₀.prod I₁) 𝓘(ℝ, E) ∞ G Ω := hsm₀.sub hsm₁
  let A : F₀ →L[ℝ] E := mfderiv I₀ I i₀ p
  let B : F₁ →L[ℝ] E := mfderiv I₁ I i₁ q
  let D := (A.comp (ContinuousLinearMap.fst ℝ F₀ F₁)) -
    (B.comp (ContinuousLinearMap.snd ℝ F₀ F₁))
  have hD : mfderiv (I₀.prod I₁) 𝓘(ℝ, E) G (p, q) = D := by
    have hc : HasMFDerivAt I 𝓘(ℝ, E) χ x.1 (ContinuousLinearMap.id ℝ E) :=
      TauCeti.hasMFDerivAt_extChartAt_self x.1
    have h₀ : HasMFDerivAt I₀ 𝓘(ℝ, E) (χ ∘ i₀) p A := by
      have h : HasMFDerivAt I 𝓘(ℝ, E) χ (i₀ p) (ContinuousLinearMap.id ℝ E) := by
        change HasMFDerivAt I 𝓘(ℝ, E) χ (i₀ (f₀ x)) _
        rwa [hf₀]
      have hd := (hi₀.isImmersion.contMDiff p).mdifferentiableAt (by simp)
      exact (h.comp p hd.hasMFDerivAt).congr_mfderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    have h₁ : HasMFDerivAt I₁ 𝓘(ℝ, E) (χ ∘ i₁) q B := by
      have h : HasMFDerivAt I 𝓘(ℝ, E) χ (i₁ q) (ContinuousLinearMap.id ℝ E) := by
        change HasMFDerivAt I 𝓘(ℝ, E) χ (i₁ (f₁ x)) _
        rwa [hf₁]
      have hd := (hi₁.isImmersion.contMDiff q).mdifferentiableAt (by simp)
      exact (h.comp q hd.hasMFDerivAt).congr_mfderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact ((h₀.comp (p, q) (hasMFDerivAt_fst (p, q))).sub
      (h₁.comp (p, q) (hasMFDerivAt_snd (p, q)))).mfderiv
  have hL : IsCompl (LinearMap.range A.toLinearMap) (LinearMap.range B.toLinearMap) :=
    htrans p q ((hf₀ x).trans (hf₁ x).symm)
  have hA : Injective A := hi₀.isImmersion.mfderiv_injective (by simp) p
  have hB : Injective B := hi₁.isImmersion.mfderiv_injective (by simp) q
  have hInj : Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro z hz
    have hEq : A z.1 = B z.2 := sub_eq_zero.mp hz
    have hz₀ : A z.1 = 0 := Submodule.disjoint_def.mp hL.disjoint _ ⟨z.1, rfl⟩
      ⟨z.2, hEq.symm⟩
    exact Prod.ext (hA (by simpa using hz₀)) (hB (by simpa using hEq.symm.trans hz₀))
  have hSurj : Surjective D := by
    intro v
    have hv : v ∈ LinearMap.range A.toLinearMap ⊔ LinearMap.range B.toLinearMap := by
      rw [hL.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨v₀, ⟨a, rfl⟩, v₁, ⟨b, rfl⟩, hv⟩ := Submodule.mem_sup.mp hv
    exact ⟨(a, -b), by simpa [D, sub_neg_eq_add] using hv⟩
  let e := (LinearEquiv.ofBijective D.toLinearMap ⟨hInj, hSurj⟩).toContinuousLinearEquiv
  have hloc : IsLocalDiffeomorphAt (I₀.prod I₁) 𝓘(ℝ, E) ∞ G (p, q) := by
    apply isLocalDiffeomorphAt_of_mfderiv_eq hsm hΩ hp
      BoundarylessManifold.isInteriorPoint (by simp) (e := e)
    rw [hD]
    rfl
  obtain ⟨S, hS, hS₀⟩ := hloc.exists_mem_nhds_injOn
  have hnear := (hf₀c.prodMk hf₁c).tendsto x hS
  have hsing : ({x} : Set X) ∈ 𝓝 x := by
    filter_upwards [hnear] with y hy
    have hG (z : X) : G (f₀ z, f₁ z) = 0 := by
      change χ (i₀ (f₀ z)) - χ (i₁ (f₁ z)) = 0
      rw [hf₀, hf₁, sub_self]
    have hpq := hS₀ hy (mem_of_mem_nhds hS) ((hG y).trans (hG x).symm)
    exact Set.mem_singleton_iff.mpr (Subtype.ext ((hf₀ y).symm.trans
      ((congrArg (fun w : N₀ × N₁ ↦ i₀ w.1) hpq).trans (hf₀ x))))
  exact le_antisymm (le_pure_iff.mpr hsing) (pure_le_nhds x)

end JainFirst
