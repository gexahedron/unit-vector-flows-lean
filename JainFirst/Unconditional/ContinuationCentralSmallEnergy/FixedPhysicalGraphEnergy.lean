module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.PhysicalGraphEnergy

/-! Any fixed physical pair can use the native source graph, even if the
two endpoint structures do not agree along a whole boundary line. -/

@[expose] public noncomputable section

open Function Filter Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I

def fixedPhysicalGraph (u : R2 → M) : R2 → R2 × M := fun q ↦ (q,u q)

theorem physicalGraph_horizontal (hf : form.IsNondegenerate) (D : ContinuationData form)
    (p : R2 × M) (v : TangentSpace Ig p) :
    (continuationPhysicalGraphACS hf D p v).1 = (-v.1.2,v.1.1) := by
  change (physicalGraphEndomorphism ((AlmostComplexStructure.product ℝ).constSmooth)
    D.complexStructure _ p (v.1,v.2)).1 = _
  erw [physicalGraphEndomorphism_apply, AlmostComplexStructure.constSmooth_apply,
    AlmostComplexStructure.product_apply]

theorem physicalGraph_vertical_tame (hf : form.IsNondegenerate) (D : ContinuationData form)
    (p : R2 × M) (v : TangentSpace I p.2) (hv : v ≠ 0) :
    0 < form.eval₂ p.2 v (continuationPhysicalGraphACS hf D p (0,v)).2 := by
  have h := D.tame p.1 p.2 v hv
  change _ < form.eval₂ p.2 v (physicalGraphEndomorphism ((AlmostComplexStructure.product ℝ).constSmooth)
    D.complexStructure _ p (0,v)).2
  erw [physicalGraphEndomorphism_apply]
  have hz1 : (0 : R2).1 = 0 := rfl
  have hz2 : (0 : R2).2 = 0 := rfl
  simp only [AlmostComplexStructure.constSmooth_apply, AlmostComplexStructure.product_apply,
    hz1, hz2, neg_zero, zero_smul, add_zero]
  erw [sub_zero]
  exact h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem fixedPhysicalGraph_mfderiv {u : R2 → M}
    {z : R2} (hu : MDifferentiableAt Ib I u z) (v : R2) :
    mfderiv Ib Ig (fixedPhysicalGraph u) z v = (v,mfderiv Ib I u z v) := by
  change mfderiv Ib Ig (fun q ↦ (id q,u q)) z v = _
  erw [mfderiv_prodMk mdifferentiableAt_id hu, mfderiv_id]
  rfl

theorem exists_fixed_physical_graph_density_le
    (hf : form.IsNondegenerate) (D : ContinuationData form)
    (Ω : SmoothTwoForm Ig (R2 × M)) {A : Set R2} (hA : IsCompact A)
    {K : Set M} (hK : IsCompact K) :
    ∃ C > 0, ∀ {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
      (u : ContinuationStrip D lower upper input output)
      {z : R2} (_ : z ∈ openStrip) (_ : z ∈ A) (_ : stripMap u.map z ∈ K),
      Ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fixedPhysicalGraph (stripMap u.map)) z ≤ C * (1 + continuationDensity D u.map z) := by
  let J := continuationPhysicalGraphACS hf D
  obtain ⟨C,hC,h⟩ := exists_uniform_graph_pairing_of_physical D Ω J (hA.prod hK)
  refine ⟨C,hC,?_⟩
  intro lower upper input output u z hz hzA hzK
  let w := stripMap u.map
  let v := fixedPhysicalGraph w
  have hn : (closedStrip : Set R2) ∈ 𝓝 z :=
    Filter.mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ h ↦ ⟨h.1.le,h.2.le⟩)
  have hW : MDifferentiableAt Ib I w z :=
    ((u.smooth z ⟨hz.1.le,hz.2.le⟩).mdifferentiableWithinAt (by simp)).mdifferentiableAt hn
  have hEq := continuation_physical_graph_equation hf u hz
  rw [isComplexLinearMap_stdComplexLine_iff] at hEq
  simp only [ContinuousLinearMap.coe_coe, SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    stdComplexLineReal_eq, stdComplexLineImag_eq] at hEq
  have hm := h (v z) ⟨hzA,hzK⟩ (mfderiv Ib Ig v z (1,0))
  have hnative :
      continuationDensity D u.map z =
        form.eval₂ (w z) (mfderiv Ib I w z (1,0))
          (D.complexStructure.tangentEndomorphism (v z) (mfderiv Ib I w z (1,0))) := by
    unfold continuationDensity
    erw [u.timeDerivative_eq_complexStructure hz]
    rfl
  rw [SmoothTwoForm.floerEnergyDensity_zero, stdComplexLineReal_eq, stdComplexLineImag_eq]
  change Ω.eval₂ (v z) (mfderiv Ib Ig v z (1,0)) (mfderiv Ib Ig v z (0,1)) ≤ _
  erw [hEq]
  refine hm.trans_eq ?_
  erw [fixedPhysicalGraph_mfderiv hW, ← hnative]
  norm_num

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.exists_fixed_physical_graph_density_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.exists_fixed_physical_graph_density_le
