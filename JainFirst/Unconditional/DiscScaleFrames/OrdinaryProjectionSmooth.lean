module

public import JainFirst.Native.StripAnalysis.StripPlaneProjection
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Orthogonal projection from a jointly smooth finite spanning family

The original boundary generators need not be independent. Constant rank on
an open parameter domain is enough: fixed linear combinations give a basis
locally. This permits simultaneous scale and longitudinal parameters.
-/

public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Unconditional.DiscScaleFrames

variable {B H : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- A constant-rank family specified by its actual smooth finite generators
has a smooth orthogonal projector on the same open parameter domain. -/
theorem contDiffOn_starProjection_of_spanning
    {ι : Type*} [Fintype ι] {U : Set B} (hU : IsOpen U)
    (P : B → Submodule ℝ H) {n : ℕ}
    (hRank : ∀ z ∈ U, Module.finrank ℝ (P z) = n)
    (q : B → ι → H) (hq : ∀ i, ContDiffOn ℝ ∞ (fun z ↦ q z i) U)
    (hqP : ∀ z ∈ U, Submodule.span ℝ (range (q z)) = P z) :
    ContDiffOn ℝ ∞ (fun z ↦ (P z).starProjection) U := by
  classical
  apply hU.contDiffOn_iff.2
  intro z₀ hz₀
  let F := EuclideanSpace ℝ (Fin n)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let e : F ≃L[ℝ] P z₀ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [F, hRank z₀ hz₀])
  have hb (i : Fin n) : (e (b i) : H) ∈ Submodule.span ℝ (range (q z₀)) := by
    rw [hqP z₀ hz₀]
    exact (e (b i)).property
  choose a ha using fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hb i)
  let u (z : B) (i : Fin n) : H := ∑ j, a i j • q z j
  have hu₀ (i : Fin n) : u z₀ i = (e (b i) : H) := ha i
  have hu (i : Fin n) : ContDiffAt ℝ ∞ (fun z ↦ u z i) z₀ := by
    apply ContDiffAt.sum
    intro j _
    exact contDiffAt_const.smul ((hq j).contDiffAt (hU.mem_nhds hz₀))
  have hmem (z : B) (hz : z ∈ U) (i : Fin n) : u z i ∈ P z := by
    apply Submodule.sum_mem
    intro j _
    apply (P z).smul_mem
    rw [← hqP z hz]
    exact Submodule.subset_span (mem_range_self j)
  let A (z : B) : F →L[ℝ] H := ∑ i,
    ContinuousLinearMap.smulRightL ℝ F H (EuclideanSpace.proj i) (u z i)
  have hA : ContDiffAt ℝ ∞ A z₀ := by
    apply ContDiffAt.sum
    intro i _
    exact (ContinuousLinearMap.smulRightL ℝ F H (EuclideanSpace.proj i)).contDiff.contDiffAt.comp z₀ (hu i)
  have hA_apply (z : B) (v : F) : A z v = ∑ i, v i • u z i := by
    simp only [A, sum_apply, ContinuousLinearMap.smulRightL_apply_apply,
      ContinuousLinearMap.smulRight_apply]
    rfl
  have hA₀ : A z₀ = (P z₀).subtypeL ∘L e.toContinuousLinearMap := by
    ext v
    rw [hA_apply]
    simp only [hu₀, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      ContinuousLinearEquiv.coe_coe, ← (P z₀).coe_smul, ← (P z₀).coe_sum,
      ← map_smul, ← map_sum]
    exact congrArg (fun x : F ↦ (e x : H)) (by simpa [b] using b.sum_repr v)
  have hInj : Injective (A z₀) := by
    rw [hA₀]
    exact Subtype.val_injective.comp e.injective
  have hGram : ContinuousAt (fun z ↦ ContinuousLinearMap.adjoint (A z) ∘L A z) z₀ :=
    (ContinuousLinearMap.adjoint.continuous.continuousAt.comp hA.continuousAt).clm_comp
      hA.continuousAt
  have hUnits : ∀ᶠ z in 𝓝 z₀, IsUnit (ContinuousLinearMap.adjoint (A z) ∘L A z) :=
    hGram (Units.isOpen.mem_nhds
      ((ContinuousLinearMap.isUnit_adjoint_comp_self_iff _).mpr hInj))
  refine (hA.starProjection_range hInj).congr_of_eventuallyEq ?_
  filter_upwards [hUnits, hU.mem_nhds hz₀] with z hz hzU
  have hle : (A z).range ≤ P z := by
    rintro _ ⟨v, rfl⟩
    change A z v ∈ P z
    rw [hA_apply]
    exact Submodule.sum_mem _ fun i _ ↦ (P z).smul_mem _ (hmem z hzU i)
  have hi := (ContinuousLinearMap.isUnit_adjoint_comp_self_iff (A z)).mp hz
  have heq : (A z).range = P z := Submodule.eq_of_le_of_finrank_eq hle <| by
    rw [show Module.finrank ℝ ((A z).range) = Module.finrank ℝ F from
      LinearMap.finrank_range_of_inj hi, hRank z hzU]
    simp [F]
  simp [heq]

end JainFirst.Unconditional.DiscScaleFrames
