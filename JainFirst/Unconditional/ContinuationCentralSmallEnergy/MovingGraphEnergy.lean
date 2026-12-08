module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.PhysicalGraphEnergy

/-! The graph energy of the actual moving-cylinder solution is bounded by
one plus the original continuation density, on the retained compact window. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {F : Type} [Fintype F]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I

theorem exists_movingGraph_energy_density_le {form : SmoothTwoForm I M}
    (hf : form.IsNondegenerate) (D : ContinuationData form)
    (Ω : SmoothTwoForm Ig (R2 × M)) {A : Set R2} (hA : IsCompact A)
    {K : Set M} (hK : IsCompact K) :
    ∃ C > 0, ∀ {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
      (u : ContinuationStrip D lower upper input output)
      {z : R2} (_ : z ∈ openStrip) (_ : z ∈ A) (_ : stripMap u.map z ∈ K),
      Ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (straightenedSourceGraph W forward u.map) z ≤ C * (1 + continuationDensity D u.map z) := by
  let G := physicalGraphGauge (F := F) W forward
  let Ωp : SmoothTwoForm Ig (R2 × M) := SmoothForm.mpullback G.symm G.symm.contMDiff Ω
  let Jp := continuationPhysicalGraphACS hf D
  obtain ⟨C,hC,hm⟩ := exists_uniform_graph_pairing_of_physical D Ωp Jp (hA.prod hK)
  refine ⟨C,hC,?_⟩
  intro lower upper input output u z hz hzA hzK
  let v : R2 → R2 × M := fun q ↦ (q,stripMap u.map q)
  let w := straightenedSourceGraph W forward u.map
  have hn : (closedStrip : Set R2) ∈ 𝓝 z :=
    Filter.mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ h ↦ ⟨h.1.le,h.2.le⟩)
  have hs : z ∈ closedStrip := ⟨hz.1.le,hz.2.le⟩
  have hrec : w =ᶠ[𝓝 z] G.symm ∘ v := by
    filter_upwards [hn] with y hy
    exact (G.symm_apply_eq.2 (physicalGraphGauge_recover W forward u.map hy).symm).symm
  have hp : MDifferentiableAt Ib I (stripMap u.map) z :=
    ((u.smooth z hs).mdifferentiableWithinAt (by simp)).mdifferentiableAt hn
  have hv : MDifferentiableAt Ib Ig v z := mdifferentiableAt_id.prodMk hp
  have he : w z = G.symm (v z) := hrec.eq_of_nhds
  have hd : mfderiv Ib Ig w z = (mfderiv Ig Ig G.symm (v z)).comp (mfderiv Ib Ig v z) :=
    hrec.mfderiv_eq.trans (mfderiv_comp z (G.symm.contMDiff.mdifferentiableAt (by simp)) hv)
  have hdp (a : R2) :
      (mfderiv Ib Ig v z a) = (a, mfderiv Ib I (stripMap u.map) z a) := by
    change (mfderiv Ib Ig (fun q ↦ (id q, stripMap u.map q)) z a) = _
    erw [mfderiv_prodMk mdifferentiableAt_id hp, mfderiv_id]
    rfl
  have hEq := continuation_physical_graph_equation hf u hz
  rw [isComplexLinearMap_stdComplexLine_iff] at hEq
  simp only [ContinuousLinearMap.coe_coe, SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    stdComplexLineReal_eq, stdComplexLineImag_eq] at hEq
  have hsx : z ∈ A ∧ stripMap u.map z ∈ K := ⟨hzA,hzK⟩
  have hmb := hm (v z) hsx (mfderiv Ib Ig v z (1,0))
  have hnative :
      continuationDensity D u.map z =
        form.eval₂ (stripMap u.map z) (mfderiv Ib I (stripMap u.map) z (1,0))
          (D.complexStructure.tangentEndomorphism (v z)
            (mfderiv Ib I (stripMap u.map) z (1,0))) := by
    unfold Floer.continuationDensity
    erw [u.timeDerivative_eq_complexStructure hz]
  change Ω.floerEnergyDensity _ _ w z ≤ _
  rw [SmoothTwoForm.floerEnergyDensity_zero, stdComplexLineReal_eq, stdComplexLineImag_eq]
  change Ω.eval₂ (w z) (mfderiv Ib Ig w z (1,0)) (mfderiv Ib Ig w z (0,1)) ≤ _
  erw [he, hd]
  simp only [ContinuousLinearMap.comp_apply]
  have hre :
      Ω.eval₂ (G.symm (v z))
        (mfderiv Ig Ig G.symm (v z) (mfderiv Ib Ig v z (1,0)))
        (mfderiv Ig Ig G.symm (v z) (mfderiv Ib Ig v z (0,1))) =
      Ωp.eval₂ (v z) (mfderiv Ib Ig v z (1,0)) (mfderiv Ib Ig v z (0,1)) := by
    erw [SmoothForm.eval₂_mpullback]
  erw [hre, hEq]
  refine hmb.trans_eq ?_
  erw [hdp, ← hnative]
  norm_num

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.exists_movingGraph_energy_density_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.exists_movingGraph_energy_density_le
