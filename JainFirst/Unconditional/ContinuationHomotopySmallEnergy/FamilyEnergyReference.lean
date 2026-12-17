module

public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.CompactFamilyStructure
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.PhysicalFamily
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.PhysicalGraphEnergy

/-!
# A positive reference quadratic form for the original smooth family

The reference removes the Hamiltonian connection only in the auxiliary
positive quadratic form used for compact domination. The form to be bounded
still uses the actual Hamiltonian graph structure. On a frozen parameter and
the longitudinal source tangent, the reference is exactly one plus the
original continuation energy density.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationHomotopySmallEnergy

open Floer Pairwise.NativeRelativeContinuation ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "If" => ModelWithCorners.prod 𝓘(ℝ, R2) Ig

/-- Only an auxiliary positive quadratic form uses this zero-connection
family. Its target structure is exactly the original parameter family. -/
def referenceSmoothFamily (D : SmoothFamily form) : SmoothFamily form where
  hamiltonian := ⟨fun _ ↦ 0, contMDiff_const⟩
  complexStructure := D.complexStructure
  tame := D.tame
  invariant := D.invariant

variable [FiniteDimensional ℝ E]

theorem referencePhysicalGraphFamily_apply (hf : form.IsNondegenerate)
    (D : SmoothFamily form) (p : R2 × (R2 × M)) (v : TangentSpace Ig p.2) :
    (physicalGraphFamily hf (referenceSmoothFamily D)).tangentEndomorphism p v =
      referencePhysicalGraphACS (D.data p.1.1) p.2 v := by
  rw [physicalGraphFamily_apply, referencePhysicalGraphACS_apply]
  change physicalGraphEndomorphism ((AlmostComplexStructure.product ℝ).constSmooth)
    (D.data p.1.1).complexStructure
    (fun q ↦ form.hamiltonianVectorField (fun _ ↦ 0) q.2) p.2 v = _
  have h := physicalGraphEndomorphism_apply ((AlmostComplexStructure.product ℝ).constSmooth)
    (D.data p.1.1).complexStructure
    (fun q ↦ form.hamiltonianVectorField (fun _ ↦ 0) q.2) p.2 v.1 v.2
  refine Eq.trans (show physicalGraphEndomorphism ((AlmostComplexStructure.product ℝ).constSmooth)
    (D.data p.1.1).complexStructure
    (fun q ↦ form.hamiltonianVectorField (fun _ ↦ 0) q.2) p.2 v = _ from h) ?_
  simp only [AlmostComplexStructure.constSmooth_apply, AlmostComplexStructure.product_apply,
    SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, smul_zero,
    sub_zero, add_zero]

/-- A globally positive reference on parameter, source and physical
directions. Compactness, rather than a quantitative tameness input, will
produce the single comparison coefficient. -/
theorem referenceFrozenFamily_tame (hf : form.IsNondegenerate) (D : SmoothFamily form) :
    ((graphPlaneForm 1 one_ne_zero).prod (nativeReferenceGraphForm form)).Tames
      (frozenFamilyStructure (physicalGraphFamily hf (referenceSmoothFamily D))) := by
  rw [SmoothTwoForm.tames_iff]
  intro p v hv
  have hp := frozenFamilyStructure_tame_at (nativeReferenceGraphForm form)
    (physicalGraphFamily hf (referenceSmoothFamily D)) p (by
      intro k hk
      rw [referencePhysicalGraphFamily_apply]
      exact SmoothTwoForm.tames_iff.1 (nativeReferenceGraphForm_tame (D.data p.1.1))
        p.2 k hk)
  exact hp v hv

/-- Freezing the parameter contributes no auxiliary energy. -/
theorem referenceFrozenFamily_pairing (hf : form.IsNondegenerate) (D : SmoothFamily form)
    (a : R2) (p : R2 × M) (v : TangentSpace Ig p) :
    ((graphPlaneForm 1 one_ne_zero).prod (nativeReferenceGraphForm form)).eval₂
      (a,p) (0,v)
      (frozenFamilyStructure (physicalGraphFamily hf (referenceSmoothFamily D))
        (a,p) (0,v)) =
      (v.1.1 ^ 2 + v.1.2 ^ 2) +
        form.eval₂ p.2 v.2 ((D.data a.1).complexStructure.tangentEndomorphism p v.2) := by
  rw [frozenFamilyStructure_apply, graphProductForm_eval]
  simp only [Prod.fst_zero, Prod.snd_zero, neg_zero, mul_zero, sub_zero, zero_add]
  rw [referencePhysicalGraphFamily_apply, nativeReferenceGraphForm_pairing]

/-- Every smooth quadratic area expression admits a uniform linear bound
by the actual native positive quadratic form on a compact family carrier. -/
theorem exists_uniform_family_quadratic_bound (hf : form.IsNondegenerate)
    (D : SmoothFamily form) (Ω : SmoothTwoForm If (R2 × (R2 × M)))
    (J : SmoothAlmostComplexStructure If (R2 × (R2 × M)))
    {K : Set (R2 × (R2 × M))} (hK : IsCompact K) :
    ∃ C > 0, ∀ p ∈ K, ∀ v : TangentSpace Ig p.2,
      Ω.eval₂ p (0,v) (J p (0,v)) ≤ C * ((v.1.1 ^ 2 + v.1.2 ^ 2) +
        form.eval₂ p.2.2 v.2 ((D.data p.1.1).complexStructure.tangentEndomorphism p.2 v.2)) := by
  let F := (graphPlaneForm 1 one_ne_zero).prod (nativeReferenceGraphForm form)
  let Jr := frozenFamilyStructure (physicalGraphFamily hf (referenceSmoothFamily D))
  obtain ⟨C,hC,h⟩ := exists_uniform_tangent_quadratic_domination
    (continuous_form_pairing_on_tangentBundle F Jr)
    (continuous_form_pairing_on_tangentBundle Ω J)
    (graph_form_pairing_homogeneous F Jr) (graph_form_pairing_homogeneous Ω J)
    (SmoothTwoForm.tames_iff.1 (referenceFrozenFamily_tame hf D)) hK
  refine ⟨C,hC,fun p hp v ↦ ?_⟩
  have hv := h p hp (0,v)
  change Ω.eval₂ p (0,v) (J p (0,v)) ≤ C * (F.eval₂ p (0,v) (Jr p (0,v))) at hv
  rw [referenceFrozenFamily_pairing hf D p.1 p.2 v] at hv
  exact hv

end JainFirst.Unconditional.ContinuationHomotopySmallEnergy
