module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.PhysicalGraphEnergy
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback

/-! Continuation graph equations and area estimates for local maps, before
any removable boundary value or asymptotic chord is chosen. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I

/-- The original Hamiltonian-perturbed Cauchy–Riemann equation for a local
map, with no global boundary, compactification or chord premises. -/
def LocalContinuationEquation (D : ContinuationData form) (v : R2 → M) (z : R2) : Prop :=
  mfderiv Ib I v z (0,1) -
      form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z,x)) (v z) =
    D.complexStructure.tangentEndomorphism (z,v z) (mfderiv Ib I v z (1,0))

/-- The same geometric continuation density on an arbitrary local map. -/
def localContinuationDensity (D : ContinuationData form) (v : R2 → M) (z : R2) : ℝ :=
  form.eval₂ (v z) (mfderiv Ib I v z (1,0))
    (mfderiv Ib I v z (0,1) -
      form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z,x)) (v z))

omit [FiniteDimensional ℝ E] in
theorem localContinuationDensity_nonneg {D : ContinuationData form} {v : R2 → M} {z : R2}
    (hEq : LocalContinuationEquation D v z) : 0 ≤ localContinuationDensity D v z := by
  rw [localContinuationDensity, hEq]
  by_cases h : mfderiv Ib I v z (1,0) = 0
  · rw [h]; simp
  · exact (D.tame z (v z) _ h).le

theorem local_physical_graph_equation (hf : form.IsNondegenerate)
    {D : ContinuationData form} {v : R2 → M} {z : R2}
    (hv : MDifferentiableAt Ib I v z) (hEq : LocalContinuationEquation D v z) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((continuationPhysicalGraphACS hf D).almostComplexStructureAt (z,v z))
      (mfderiv Ib Ig (fun q ↦ (q,v q)) z).toLinearMap := by
  have hg (a : R2) :
      (mfderiv Ib Ig (fun q ↦ (q,v q)) z a : R2 × E) = (a,mfderiv Ib I v z a) := by
    change (mfderiv Ib Ig (fun q ↦ (id q,v q)) z a : R2 × E) = _
    rw [mfderiv_prodMk mdifferentiableAt_id hv, mfderiv_id]
    rfl
  rw [isComplexLinearMap_stdComplexLine_iff]
  simp only [ContinuousLinearMap.coe_coe, stdComplexLineReal_eq, stdComplexLineImag_eq,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  let B := (continuationPhysicalGraphACS hf D).toEndomorphism (z,v z)
  refine (hg (0,1)).trans (?_ : _ = B _)
  refine Eq.trans ?_ (congrArg B (hg (1,0)).symm)
  change _ = physicalGraphEndomorphism ((AlmostComplexStructure.product ℝ).constSmooth)
    D.complexStructure _ (z,v z) _
  rw [physicalGraphEndomorphism_apply]
  simp only [AlmostComplexStructure.constSmooth_apply, AlmostComplexStructure.product_apply,
    neg_zero, zero_smul, sub_zero, one_smul]
  refine Prod.ext rfl ?_
  rw [← sub_eq_iff_eq_add]
  exact hEq

theorem local_gauged_graph_equation
    (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M)) (hf : form.IsNondegenerate)
    {D : ContinuationData form} {v : R2 → M} {z : R2}
    (hv : MDifferentiableAt Ib I v z) (hEq : LocalContinuationEquation D v z) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)).almostComplexStructureAt
        (G.symm (z,v z)))
      (mfderiv Ib Ig (fun q ↦ G.symm (q,v q)) z).toLinearMap := by
  let g : R2 → R2 × M := fun q ↦ (q,v q)
  let w := G.symm ∘ g
  let Jp := continuationPhysicalGraphACS hf D
  let Jg := SmoothAlmostComplexStructure.pullback G Jp
  have hw : MDifferentiableAt Ib Ig w z :=
    (G.symm.contMDiff.mdifferentiableAt (by simp)).comp z (mdifferentiableAt_id.prodMk hv)
  have hc := mfderiv_comp z (G.contMDiff.mdifferentiableAt (by simp)) hw
  have he : G ∘ w = g := funext fun _ ↦ G.apply_symm_apply _
  rw [he] at hc
  have hp := local_physical_graph_equation hf hv hEq
  rw [isComplexLinearMap_stdComplexLine_iff] at hp ⊢
  simp only [ContinuousLinearMap.coe_coe, SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    stdComplexLineReal_eq, stdComplexLineImag_eq] at hp ⊢
  have hinj : Injective (mfderiv Ig Ig G (w z)) := by
    rw [← G.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (G.mfderivToContinuousLinearEquiv (by simp) (w z)).injective
  change mfderiv Ib Ig w z (0,1) = Jg (w z) (mfderiv Ib Ig w z (1,0))
  apply hinj
  have hpull := SmoothAlmostComplexStructure.mfderiv_pullback_apply G Jp
    (w z) (mfderiv Ib Ig w z (1,0))
  rw [show Jg = SmoothAlmostComplexStructure.pullback G Jp from rfl, hpull,
    show G (w z) = (z,v z) from congrFun he z]
  exact (DFunLike.congr_fun hc (0,1)).symm.trans
    (hp.trans (congrArg (Jp (z,v z)) (DFunLike.congr_fun hc (1,0))))

/-- Finite native energy locally bounds the actual gauged graph area
locally. The additive one is the area of its literal source projection. -/
theorem exists_local_gauged_graph_area_le
    (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M)) (hf : form.IsNondegenerate)
    (D : ContinuationData form) (Ω : SmoothTwoForm Ig (R2 × M))
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K) :
    ∃ C > 0, ∀ {v : R2 → M} {z : R2},
      MDifferentiableAt Ib I v z → LocalContinuationEquation D v z → z ∈ A → v z ∈ K →
      Ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun q ↦ G.symm (q,v q)) z ≤ C * (1 + localContinuationDensity D v z) := by
  let Ωp : SmoothTwoForm Ig (R2 × M) := SmoothForm.mpullback G.symm G.symm.contMDiff Ω
  let Jp := continuationPhysicalGraphACS hf D
  obtain ⟨C,hC,hm⟩ := exists_uniform_graph_pairing_of_physical D Ωp Jp (hA.prod hK)
  refine ⟨C,hC,?_⟩
  intro v z hv hEq hz hzK
  let g : R2 → R2 × M := fun q ↦ (q,v q)
  let w := G.symm ∘ g
  have hg : MDifferentiableAt Ib Ig g z := mdifferentiableAt_id.prodMk hv
  have hd : mfderiv Ib Ig w z = (mfderiv Ig Ig G.symm (g z)).comp (mfderiv Ib Ig g z) :=
    mfderiv_comp z (G.symm.contMDiff.mdifferentiableAt (by simp)) hg
  have hdp (a : R2) : (mfderiv Ib Ig g z a) = (a,mfderiv Ib I v z a) := by
    change (mfderiv Ib Ig (fun q ↦ (id q,v q)) z a) = _
    erw [mfderiv_prodMk mdifferentiableAt_id hv, mfderiv_id]
    rfl
  have hp := local_physical_graph_equation hf hv hEq
  rw [isComplexLinearMap_stdComplexLine_iff] at hp
  simp only [ContinuousLinearMap.coe_coe, SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    stdComplexLineReal_eq, stdComplexLineImag_eq] at hp
  have hmb := hm (g z) ⟨hz,hzK⟩ (mfderiv Ib Ig g z (1,0))
  change Ω.floerEnergyDensity _ _ w z ≤ _
  rw [SmoothTwoForm.floerEnergyDensity_zero, stdComplexLineReal_eq, stdComplexLineImag_eq]
  change Ω.eval₂ (G.symm (g z)) (mfderiv Ib Ig w z (1,0)) (mfderiv Ib Ig w z (0,1)) ≤ _
  erw [hd]
  have hre :
      Ω.eval₂ (G.symm (g z))
        (mfderiv Ig Ig G.symm (g z) (mfderiv Ib Ig g z (1,0)))
        (mfderiv Ig Ig G.symm (g z) (mfderiv Ib Ig g z (0,1))) =
      Ωp.eval₂ (g z) (mfderiv Ib Ig g z (1,0)) (mfderiv Ib Ig g z (0,1)) := by
    erw [SmoothForm.eval₂_mpullback]
  change Ω.eval₂ (G.symm (g z))
    (mfderiv Ig Ig G.symm (g z) (mfderiv Ib Ig g z (1,0)))
    (mfderiv Ig Ig G.symm (g z) (mfderiv Ib Ig g z (0,1))) ≤ _
  erw [hre, hp]
  refine hmb.trans_eq ?_
  rw [localContinuationDensity, hEq]
  erw [hdp]
  norm_num [g]

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.localContinuationDensity_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.localContinuationDensity_nonneg

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.local_physical_graph_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.local_physical_graph_equation

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.local_gauged_graph_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.local_gauged_graph_equation

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.exists_local_gauged_graph_area_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.exists_local_gauged_graph_area_le
