module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.CompactGraphTame
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GaugedGraphEquation
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.TangentCompactDominance
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Native longitudinal continuation energy is a positive quadratic
quantity on the physical source graph, with a unit horizontal contribution.
Using the pullback of the actual graph form through the exact inverse gauge
allows a single comparison on the compact physical confinement. -/

@[expose] public noncomputable section

open Bundle Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "TG" => TangentBundle Ig (R2 × M)

theorem nativeFamilyVerticalSmooth (D : ContinuationData form) :
    ContMDiff Ig (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : R2 × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 (((D.complexStructure.freezeSmooth p.1).almostComplexStructureAt p.2).toLinearMap.toContinuousLinearMap)) := by
  refine D.complexStructure.contMDiff_tangentEndomorphism.congr ?_
  intro p
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  change (D.complexStructure.freezeSmooth p.1).almostComplexStructureAt p.2 v =
    D.complexStructure.tangentEndomorphism p v
  erw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
  rfl

/-- The product reference structure, without the Hamiltonian horizontal
term; its vertical action is exactly the actual native complex structure. -/
def referencePhysicalGraphACS (D : ContinuationData form) :
    SmoothAlmostComplexStructure Ig (R2 × M) :=
  SmoothAlmostComplexStructure.prodFamily ((AlmostComplexStructure.product ℝ).constSmooth)
    (fun p : R2 × M ↦ (D.complexStructure.freezeSmooth p.1).almostComplexStructureAt p.2)
    (nativeFamilyVerticalSmooth D)

theorem referencePhysicalGraphACS_apply (D : ContinuationData form)
    (p : R2 × M) (v : TangentSpace Ig p) :
    referencePhysicalGraphACS D p v =
      ((-v.1.2,v.1.1), D.complexStructure.tangentEndomorphism p v.2) := by
  erw [referencePhysicalGraphACS, SmoothAlmostComplexStructure.prodFamily_apply,
    Manifold.tangentSpaceProdEquiv_symm_apply, Manifold.tangentSpaceProdEquiv_apply,
    AlmostComplexStructure.constSmooth_apply, AlmostComplexStructure.product_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
  rfl

def nativeReferenceGraphForm (form : SmoothTwoForm I M) : SmoothTwoForm Ig (R2 × M) :=
  (graphPlaneForm 1 one_ne_zero).prod form

theorem nativeReferenceGraphForm_pairing (D : ContinuationData form)
    (p : R2 × M) (v : TangentSpace Ig p) :
    (nativeReferenceGraphForm form).eval₂ p v (referencePhysicalGraphACS D p v) =
      (v.1.1 ^ 2 + v.1.2 ^ 2) + form.eval₂ p.2 v.2 (D.complexStructure.tangentEndomorphism p v.2) := by
  rw [nativeReferenceGraphForm, graphProductForm_eval, referencePhysicalGraphACS_apply]
  ring

theorem nativeReferenceGraphForm_tame (D : ContinuationData form) :
    (nativeReferenceGraphForm form).Tames (referencePhysicalGraphACS D) := by
  rw [SmoothTwoForm.tames_iff]
  intro p v hv
  rw [nativeReferenceGraphForm_pairing]
  by_cases he : v.2 = 0
  · have hne : v.1 ≠ 0 := fun hh ↦ hv (Prod.ext hh he)
    have hne' : v.1.1 ≠ 0 ∨ v.1.2 ≠ 0 := by
      by_contra! hh
      exact hne (Prod.ext hh.1 hh.2)
    have hp : 0 < v.1.1 ^ 2 + v.1.2 ^ 2 := by
      rcases hne' with h|h <;> positivity
    simpa only [he, SmoothBundleForm.eval₂_zero_left, add_zero] using hp
  · exact add_pos_of_nonneg_of_pos (by positivity) (D.tame p.1 p.2 v.2 he)

omit [FiniteDimensional ℝ E] in
theorem graph_form_pairing_homogeneous (Ω : SmoothTwoForm Ig (R2 × M))
    (J : SmoothAlmostComplexStructure Ig (R2 × M)) :
    TangentQuadraticHomogeneous (fun v : TG ↦ Ω.eval₂ v.1 v.2 (J v.1 v.2)) := by
  intro p v a
  change Ω.eval₂ p (a • v) (J p (a • v)) = a ^ 2 * Ω.eval₂ p v (J p v)
  simp only [← SmoothForm.bilinFormAt_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- One graph area bound on every physical point in the retained compact
containment. The comparison is linear in the genuine longitudinal energy. -/
theorem exists_uniform_graph_pairing_of_physical (D : ContinuationData form)
    (Ω : SmoothTwoForm Ig (R2 × M)) (Jₚ : SmoothAlmostComplexStructure Ig (R2 × M))
    {K : Set (R2 × M)} (hK : IsCompact K) :
    ∃ C > 0, ∀ p ∈ K, ∀ v : TangentSpace Ig p,
      Ω.eval₂ p v (Jₚ p v) ≤ C * ((v.1.1 ^ 2 + v.1.2 ^ 2) +
        form.eval₂ p.2 v.2 (D.complexStructure.tangentEndomorphism p v.2)) := by
  let F := nativeReferenceGraphForm form
  let J := referencePhysicalGraphACS D
  obtain ⟨C,hC,h⟩ := exists_uniform_tangent_quadratic_domination
    (continuous_form_pairing_on_tangentBundle F J) (continuous_form_pairing_on_tangentBundle Ω Jₚ)
    (graph_form_pairing_homogeneous F J) (graph_form_pairing_homogeneous Ω Jₚ)
    (SmoothTwoForm.tames_iff.1 (nativeReferenceGraphForm_tame D)) hK
  refine ⟨C,hC,fun p hp v ↦ ?_⟩
  have hv := h p hp v
  change Ω.eval₂ p v (Jₚ p v) ≤ C * (F.eval₂ p v (J p v)) at hv
  rw [nativeReferenceGraphForm_pairing D p v] at hv
  exact hv

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.exists_uniform_graph_pairing_of_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.exists_uniform_graph_pairing_of_physical
