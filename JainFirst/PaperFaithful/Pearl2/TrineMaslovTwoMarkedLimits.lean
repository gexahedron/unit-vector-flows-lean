module

public import JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoVariableCompactness
public import JainFirst.Floer.V2.TriangleSweep
import all JainFirst.Floer.DiscAnalysis
import all JainFirst.Floer.V2.TriangleSweep

/-! Both ordered boundary marks on a varying Maslov-two disc have a
class-preserving limit in the same actual conformal parametrization. -/

public noncomputable section

open Filter Function Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

/-- The two marks and both evaluations are retained by one subsequence
and the same source automorphisms. Coincident limit marks are allowed. -/
theorem triangle_maslovTwo_twoMarked_limit
    (J : ℕ → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hJ : ∀ n, trineProductForm.Tames (J n)) (hconv : StructuresConverge J triangleProductStructure)
    (u : (n : ℕ) → HolomorphicDisc triangleModel triangle (J n))
    (hu : ∀ n, trineRelativeMaslov (u n).val.relClass = 2) (z : ℕ → Fin 2 → discBoundary) :
    ∃ (σ : ℕ → ℕ) (v : HolomorphicDisc triangleModel triangle triangleProductStructure)
        (ρ : ℕ → DiscAutomorphism) (w : Fin 2 → discBoundary),
      StrictMono σ ∧ trineRelativeMaslov v.val.relClass = 2 ∧
      TendstoUniformlyOn (fun n ↦ (u (σ n)).val ∘ (ρ n).toFun) v.val atTop closedDisc ∧
      (∀ j, Tendsto (fun n ↦ (ρ n).invFun (z (σ n) j)) atTop (𝓝 ((w j).val : ℂ))) ∧
      (∀ j, Tendsto (fun n ↦ (u (σ n)).val (z (σ n) j)) atTop (𝓝 (v.val (w j)))) ∧
      ∀ᶠ n in atTop, (u (σ n)).val.relClass = v.val.relClass := by
  obtain ⟨σ, v, hσ, hv, ⟨ρ, hmaps, -⟩, hB⟩ := triangle_maslovTwo_limit_of_tame J hJ hconv u hu
  let a (n : ℕ) (j : Fin 2) : ℂ := (ρ n).invFun (z (σ n) j)
  have ha (n : ℕ) (j : Fin 2) : a n j ∈ discBoundary := (ρ n).boundary_inv (z (σ n) j).property
  obtain ⟨q, hq, τ, hτ, hparam⟩ :=
    ((isCompact_sphere (0 : ℂ) 1).prod (isCompact_sphere (0 : ℂ) 1)).tendsto_subseq
      (x := fun n ↦ (a n 0, a n 1)) (fun n ↦ ⟨ha n 0, ha n 1⟩)
  let w : Fin 2 → discBoundary := ![⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩]
  have ht (j : Fin 2) : Tendsto (fun n ↦ a (τ n) j) atTop (𝓝 ((w j).val : ℂ)) := by
    fin_cases j
    · exact continuous_fst.continuousAt.tendsto.comp hparam
    · exact continuous_snd.continuousAt.tendsto.comp hparam
  have hm := hmaps.seq_tendstoUniformlyOn τ hτ.tendsto_atTop
  refine ⟨σ ∘ τ, v, ρ ∘ τ, w, hσ.comp hτ, hv, hm, ht, ?_, hτ.tendsto_atTop.eventually hB⟩
  intro j
  have hWD : ((w j).val : ℂ) ∈ closedDisc := sphere_subset_closedBall (w j).property
  have hT : Tendsto (fun n ↦ a (τ n) j) atTop (𝓝[closedDisc] ((w j).val : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨ht j, Eventually.of_forall fun n ↦ sphere_subset_closedBall (ha (τ n) j)⟩
  have he := hm.tendsto_comp (v.val.smooth.continuousOn _ hWD) hT
  convert he using 1
  funext n
  exact congrArg (u (σ (τ n))).val ((ρ (τ n)).inverse.2
    (sphere_subset_closedBall (z (σ (τ n)) j).property)).symm

/-- The integral class label also retains the mod-two sweep of the
whole boundary of every component on the extracted subsequence. -/
theorem triangle_discBoundary_eventually_eq
    {u : ℕ → Disc triangleModel triangle} {v : Disc triangleModel triangle}
    (h : ∀ᶠ n in atTop, (u n).relClass = v.relClass) :
    ∀ᶠ n in atTop, V2.triangleDiscBoundary (u n) = V2.triangleDiscBoundary v := by
  filter_upwards [h] with n hn
  unfold V2.triangleDiscBoundary
  rw [hn]

end JainFirst.Floer
