module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentEstimate
public import JainFirst.Unconditional.ContinuationRemovable.InteriorEnergy
public import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Native continuation density pays for the actual physical graph on an
interior annulus, up to its shrinking Euclidean source area. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationCentralSmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM

/-- On a finite actual annulus, its physical source graph has finite area
bounded by its native density and the area of the same source annulus.
The comparison holds for the actual chosen product form, with constants
from the retained compact confinement, not from the neck's modulus. -/
theorem exists_interior_physical_graph_neck_area_bound
    (hf : form.IsNondegenerate) (D : ContinuationData form)
    (Ω : SmoothTwoForm IG (R2 × M)) {A : Set R2} (hA : IsCompact A)
    {K : Set M} (hK : IsCompact K) :
    ∃ C > 0, ∀ {v : R2 → M} {U : Set R2}, IsOpen U → ContMDiffOn IR I 3 v U →
      ∀ {z₀ : ℂ} {a b : ℝ}, MapsTo L (interiorNeckAnnulus z₀ a b) (U ∩ A) →
      (∀ z ∈ interiorNeckAnnulus z₀ a b, v (L z) ∈ K) →
      (∀ z ∈ interiorNeckAnnulus z₀ a b, LocalContinuationEquation D v (L z)) →
      IntegrableOn (localContinuationDensity D v ∘ L) (interiorNeckAnnulus z₀ a b) →
      IntegrableOn (boundaryAreaDensity Ω (fixedPhysicalGraph v ∘ L) univ) (interiorNeckAnnulus z₀ a b) ∧
      (∫ z in interiorNeckAnnulus z₀ a b, boundaryAreaDensity Ω (fixedPhysicalGraph v ∘ L) univ z) ≤
        C * (volume.real (interiorNeckAnnulus z₀ a b) +
          ∫ z in interiorNeckAnnulus z₀ a b, localContinuationDensity D v (L z)) := by
  obtain ⟨C,hC,hBound⟩ := exists_local_gauged_graph_area_le
    (Diffeomorph.refl IG (R2 × M) ∞) hf D Ω hA hK
  refine ⟨C,hC,?_⟩
  intro v U hU hv z₀ a b hMap hvK hEq hInt
  let S := interiorNeckAnnulus z₀ a b
  have hS : IsCompact S := isCompact_setOf_le_norm_sub_le _ _ _
  let W := L ⁻¹' U
  have hW : IsOpen W := hU.preimage Complex.equivRealProdCLM.continuous
  have hSW : S ⊆ W := fun z hz ↦ (hMap hz).1
  let w := fixedPhysicalGraph v ∘ L
  have hL : ContMDiff IC IR ∞ L := Complex.equivRealProdCLM.contDiff.contMDiff
  have hw : ContMDiffOn IC IG 3 w W :=
    (contMDiff_id.contMDiffOn.prodMk hv).comp (hL.of_le (by simp)).contMDiffOn
      (fun z hz ↦ hz)
  have hc : ContinuousOn (boundaryAreaDensity Ω w univ) S := by
    refine ((StableExtraction.continuousOn_boundaryAreaDensity Ω hW.uniqueDiffOn
      (hw.of_le (by norm_num))).mono hSW).congr ?_
    intro z hz
    rw [boundaryAreaDensity,boundaryAreaDensity,mfderivWithin_univ,
      mfderivWithin_of_mem_nhds (hW.mem_nhds (hSW hz))]
  have hIntGraph : IntegrableOn (boundaryAreaDensity Ω w univ) S := hc.integrableOn_compact hS
  have hIntOne : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) S := integrableOn_const hS.measure_ne_top
  refine ⟨hIntGraph,?_⟩
  have hIntSum : IntegrableOn (fun z ↦ C * (1 + localContinuationDensity D v (L z))) S :=
    (hIntOne.add hInt).const_mul C
  have hLe := setIntegral_mono_on hIntGraph hIntSum hS.measurableSet (fun z hz ↦ by
    have hd : MDifferentiableAt IR I v (L z) :=
      (hv.contMDiffAt (hU.mem_nhds (hMap hz).1)).mdifferentiableAt (by norm_num)
    rw [interior_graph_area_complex hd]
    exact hBound hd (hEq _ hz) (hMap hz).2 (hvK _ hz))
  rw [integral_const_mul] at hLe
  change _ ≤ C * ∫ z in S, 1 + (localContinuationDensity D v ∘ L) z at hLe
  rw [integral_add hIntOne hInt,setIntegral_const,smul_eq_mul,mul_one] at hLe
  exact hLe

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_interior_physical_graph_neck_area_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_interior_physical_graph_neck_area_bound
