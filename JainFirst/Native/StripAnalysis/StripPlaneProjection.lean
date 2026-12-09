module

public import TauCeti.Analysis.InnerProductSpace.RangeProjection
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Smooth orthogonal projections onto the actual moving boundary planes

The finite spanning family specifies the plane, even where its columns are redundant.
Locally, fixed linear combinations of those columns yield a basis.
-/

public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Native.StripAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The orthogonal projection of a constant-rank family with smooth finite spanning vectors
is smooth in the original Hilbert fibre. -/
theorem contDiff_starProjection_of_spanning
    {ι : Type*} [Fintype ι] (P : ℝ → Submodule ℝ V) {n : ℕ}
    (hRank : ∀ s, Module.finrank ℝ (P s) = n)
    (q : ℝ → ι → V) (hq : ∀ i, ContDiff ℝ ∞ (fun s ↦ q s i))
    (hqP : ∀ s, Submodule.span ℝ (range (q s)) = P s) :
    ContDiff ℝ ∞ (fun s ↦ (P s).starProjection) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro s₀
  let F := EuclideanSpace ℝ (Fin n)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let e : F ≃L[ℝ] P s₀ := ContinuousLinearEquiv.ofFinrankEq (by simp [F, hRank])
  have hb (i : Fin n) : (e (b i) : V) ∈ Submodule.span ℝ (range (q s₀)) := by
    rw [hqP]
    exact (e (b i)).property
  choose a ha using fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hb i)
  let u (s : ℝ) (i : Fin n) : V := ∑ j, a i j • q s j
  have hu₀ (i : Fin n) : u s₀ i = (e (b i) : V) := ha i
  have hu (i : Fin n) : ContDiff ℝ ∞ (fun s ↦ u s i) := by
    apply ContDiff.sum
    intro j _
    exact contDiff_const.smul (hq j)
  have hmem (s : ℝ) (i : Fin n) : u s i ∈ P s := by
    apply Submodule.sum_mem
    intro j _
    apply (P s).smul_mem
    rw [← hqP]
    exact Submodule.subset_span (mem_range_self j)
  let A (s : ℝ) : F →L[ℝ] V := ∑ i,
    ContinuousLinearMap.smulRightL ℝ F V (EuclideanSpace.proj i) (u s i)
  have hA : ContDiff ℝ ∞ A := by
    apply ContDiff.sum
    intro i _
    exact (ContinuousLinearMap.smulRightL ℝ F V (EuclideanSpace.proj i)).contDiff.comp (hu i)
  have hA_apply (s : ℝ) (z : F) : A s z = ∑ i, z i • u s i := by
    simp only [A, sum_apply, ContinuousLinearMap.smulRightL_apply_apply,
      ContinuousLinearMap.smulRight_apply]
    rfl
  have hA₀ : A s₀ = (P s₀).subtypeL ∘L e.toContinuousLinearMap := by
    ext z
    rw [hA_apply]
    simp only [hu₀, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      ContinuousLinearEquiv.coe_coe, ← (P s₀).coe_smul, ← (P s₀).coe_sum, ← map_smul, ← map_sum]
    exact congrArg (fun x : F ↦ (e x : V)) (by simpa [b] using b.sum_repr z)
  have hInj : Injective (A s₀) := by
    rw [hA₀]
    exact Subtype.val_injective.comp e.injective
  have hGram : Continuous (fun s ↦ ContinuousLinearMap.adjoint (A s) ∘L A s) :=
    (ContinuousLinearMap.adjoint.continuous.comp hA.continuous).clm_comp hA.continuous
  have hUnits : ∀ᶠ s in 𝓝 s₀, IsUnit (ContinuousLinearMap.adjoint (A s) ∘L A s) :=
    (Units.isOpen.preimage hGram).mem_nhds
      ((ContinuousLinearMap.isUnit_adjoint_comp_self_iff _).mpr hInj)
  refine (hA.contDiffAt.starProjection_range hInj).congr_of_eventuallyEq ?_
  filter_upwards [hUnits] with s hs
  have hle : (A s).range ≤ P s := by
    rintro _ ⟨z, rfl⟩
    change A s z ∈ P s
    rw [hA_apply]
    exact Submodule.sum_mem _ fun i _ ↦ (P s).smul_mem _ (hmem s i)
  have hi := (ContinuousLinearMap.isUnit_adjoint_comp_self_iff (A s)).mp hs
  have heq : (A s).range = P s := Submodule.eq_of_le_of_finrank_eq hle <| by
    rw [show Module.finrank ℝ ((A s).range) = Module.finrank ℝ F from
      LinearMap.finrank_range_of_inj hi, hRank]
    simp [F]
  simp [heq]

end JainFirst.Native.StripAnalysis

