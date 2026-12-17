module

public import JainFirst.Floer.V4.PairExistence.EndpointSard
import all JainFirst.Floer.V4.PairExistence.EndpointSard

/-!
# A null exceptional set for native endpoint transversality

The existing incidence-manifold argument gives more than density: one null
set contains every bad parameter. Retaining this exceptional set permits a
single parameter to serve a countable family of endpoint problems.
-/

public noncomputable section

open Function Module Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

variable {P A B M EP EA EB EM HP HA HB HM : Type}
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HP] [TopologicalSpace HA] [TopologicalSpace HB] [TopologicalSpace HM]
  {IP : ModelWithCorners ℝ EP HP} {IA : ModelWithCorners ℝ EA HA}
  {IB : ModelWithCorners ℝ EB HB} {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [IP.Boundaryless] [IA.Boundaryless] [IB.Boundaryless] [I.Boundaryless]


variable [MeasurableSpace EP] [BorelSpace EP]

/-- All bad parameters lie in one chartwise-null critical-value set. -/
theorem exists_null_bad_endpointParameters
    [SecondCountableTopology P] [SecondCountableTopology A] [SecondCountableTopology B]
    (F : P × A → M) (g : B → M)
    (hF : ContMDiff (IP.prod IA) I ∞ F) (hg : ContMDiff IB I ∞ g)
    (hsub : ∀ z, Surjective (mfderiv (IP.prod IA) I F z))
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EM) :
    ∃ S : Set P, IsNullSet IP S ∧ ∀ a ∉ S, ∀ p : A × B, F (a, p.1) = g p.2 →
      Injective (mfderiv (IA.prod IB) 𝓘(ℝ, EM)
        (fun q : A × B ↦ extChartAt I (g p.2) (F (a, q.1)) -
          extChartAt I (g p.2) (g q.2)) p) := by
  have htrans (p : (P × A) × B) (_hp : F p.1 = g p.2) :
      (mfderiv (IP.prod IA) I F p.1).range ⊔
        (((tangentSpaceCast I (g p.2) (F p.1)).toContinuousLinearMap).comp
          (mfderiv IB I g p.2)).range = ⊤ := by
    rw [LinearMap.range_eq_top.2 (hsub p.1), top_sup_eq]
  let Z := {q : (P × A) × B // F q.1 = g q.2}
  let IZ := 𝓘(ℝ, Fin (finrank ℝ (EP × EA) + finrank ℝ EB - finrank ℝ EM) → ℝ)
  let : ChartedSpace _ Z := transverseFiberProductChartedSpace (by simp) hF hg htrans
  let : IsManifold IZ ∞ Z := isManifold_transverseFiberProduct (by simp) hF hg htrans
  let pr : Z → P × A := fun z ↦ z.1.1
  let π : Z → P := Prod.fst ∘ pr
  have hval : ContMDiff IZ ((IP.prod IA).prod IB) ∞ (Subtype.val : Z → (P × A) × B) :=
    (isSmoothEmbedding_coe_transverseFiberProduct (by simp) hF hg htrans).contMDiff
  have hpr : ContMDiff IZ (IP.prod IA) ∞ pr := hval.fst
  have hπ : ContMDiff IZ IP ∞ π := hpr.fst
  have hdim' : finrank ℝ (Fin (finrank ℝ (EP × EA) + finrank ℝ EB - finrank ℝ EM) → ℝ) =
      finrank ℝ EP := by
    simp only [Module.finrank_fin_fun, Module.finrank_prod]
    omega
  let S : Set P := π '' {z | ¬ IsRegularPoint IZ IP π z}
  refine ⟨S, isNullSet_image_criticalPoints hdim' (hπ.mdifferentiable (by simp)), ?_⟩
  intro a ha p hp
  have hregular : IsRegularValue IZ IP π a := by
    intro z hz
    by_contra hbad
    exact ha ⟨z, hbad, hz⟩
  let z : Z := ⟨((a, p.1), p.2), hp⟩
  have hsurj : Surjective (mfderiv IZ IP π z) := by
    change IsRegularValue IZ IP π a at hregular
    exact hregular z rfl
  have hinj : Injective (mfderiv IZ IP π z) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').mpr hsurj
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hf : MDifferentiableAt IA I (fun y ↦ F (a, y)) p.1 :=
    (hF.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have ht := eq_of_mfderiv_endpointSub_eq_zero (fun y ↦ F (a, y)) g p.1 p.2 hp hf
    (hg.mdifferentiableAt (by simp)) v hv
  rw [mfderiv_fixedParameter_apply F hF] at ht
  obtain ⟨ξ, hξ₁, hξ₂⟩ := exists_mfderiv_eq_of_transverseFiberProduct
    (by simp) hF hg htrans z (0, v.1) v.2 ht
  have hπξ : mfderiv IZ IP π z ξ = 0 := by
    rw [show π = Prod.fst ∘ pr by rfl, mfderiv_comp_apply z mdifferentiableAt_fst
      (hpr.mdifferentiableAt (by simp)), mfderiv_fst]
    exact congrArg Prod.fst hξ₁
  have hξ : ξ = 0 := hinj (hπξ.trans (map_zero _).symm)
  subst ξ
  exact Prod.ext (by simpa using (congrArg Prod.snd hξ₁).symm) (by simpa using hξ₂.symm)


end JainFirst.Floer.V4
