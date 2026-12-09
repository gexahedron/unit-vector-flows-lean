module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.PhysicalGraphEnergy
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.RestrictGraphTame

/-! Quantitative equivalence between true tame graph area and the original
native quadratic density plus the squared horizontal contribution. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I

private theorem tangent_form_pairing_homogeneous
    {E₁ H₁ X : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace X] [ChartedSpace H₁ X] [IsManifold I₁ ∞ X]
    (Ω : SmoothTwoForm I₁ X) (J : SmoothAlmostComplexStructure I₁ X) :
    TangentQuadraticHomogeneous (fun v : TangentBundle I₁ X ↦ Ω.eval₂ v.1 v.2 (J v.1 v.2)) := by
  intro p v a
  change Ω.eval₂ p (a • v) (J p (a • v)) = a ^ 2 * Ω.eval₂ p v (J p v)
  simp only [← SmoothForm.bilinFormAt_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
/-- The paired form on the actual tame open subtype calculates exactly
the same quadratic expression as on the original tangent bundle. -/
theorem open_graph_pairing_eq
    (Ω : SmoothTwoForm IG (R2 × M)) (J : SmoothAlmostComplexStructure IG (R2 × M))
    (U : Opens (R2 × M)) (x : U) (v : TangentSpace IG x) :
    let ΩU : SmoothTwoForm IG U := SmoothForm.mpullback (Subtype.val : U → R2 × M) contMDiff_subtype_val Ω
    let Jₒ := restrictGraphStructure J U
    let a := Manifold.tangentSpaceOpenEquiv (I := IG) x v
    ΩU.eval₂ x v (Jₒ x v) = Ω.eval₂ (x : R2 × M) a (J (x : R2 × M) a) := by
  dsimp only
  rw [SmoothForm.eval₂_mpullback, Manifold.mfderiv_subtype_val]
  have hJ : restrictGraphStructure J U x v = (Manifold.tangentSpaceOpenEquiv (I := IG) x).symm
      (J (x : R2 × M) (Manifold.tangentSpaceOpenEquiv (I := IG) x v)) := by
    rw [restrictGraphStructure, ContMDiffAlmostComplexStructure.toSmooth_apply,
      ContMDiffAlmostComplexStructure.restrictOpen_apply, SmoothAlmostComplexStructure.toContMDiff_apply]
  let L := Manifold.tangentSpaceOpenEquiv (I := IG) x
  change Ω.eval₂ (x : R2 × M) (L v) (L (restrictGraphStructure J U x v)) =
    Ω.eval₂ (x : R2 × M) (L v) (J (x : R2 × M) (L v))
  exact congrArg (Ω.eval₂ (x : R2 × M) (L v))
    ((congrArg L hJ).trans (L.apply_symm_apply _))

/-- One common pair of positive constants compares actual native
longitudinal energy plus horizontal contribution with the true tame
graph pairing in both directions on all confined target fibres. -/
theorem exists_interior_tame_graph_native_pairing_equiv
    (D : ContinuationData form) (Ω : SmoothTwoForm IG (R2 × M))
    (J : SmoothAlmostComplexStructure IG (R2 × M)) (U : Opens (R2 × M))
    (hU : (U : Set (R2 × M)) ⊆ graphTameLocus Ω J) {K : Set U} (hK : IsCompact K) :
    let ΩU : SmoothTwoForm IG U := SmoothForm.mpullback (Subtype.val : U → R2 × M) contMDiff_subtype_val Ω
    let Jₒ := restrictGraphStructure J U
    ∃ C > 0, ∃ C' > 0, ∀ x ∈ K, ∀ v : TangentSpace IG x,
      let a := Manifold.tangentSpaceOpenEquiv (I := IG) x v
      let P := (a.1.1^2 + a.1.2^2) +
        form.eval₂ (x : R2 × M).2 a.2
          (D.complexStructure.tangentEndomorphism (x : R2 × M) a.2)
      P ≤ C * ΩU.eval₂ x v (Jₒ x v) ∧ ΩU.eval₂ x v (Jₒ x v) ≤ C' * P := by
  let ΩU : SmoothTwoForm IG U := SmoothForm.mpullback (Subtype.val : U → R2 × M) contMDiff_subtype_val Ω
  let Jₒ := restrictGraphStructure J U
  let F := nativeReferenceGraphForm form
  let Jₚ := referencePhysicalGraphACS D
  let FU : SmoothTwoForm IG U := SmoothForm.mpullback (Subtype.val : U → R2 × M) contMDiff_subtype_val F
  let JₚU := restrictGraphStructure Jₚ U
  have hJU : SmoothTwoForm.Tames ΩU Jₒ := restrictGraphStructure_tame U hU
  have hFU : SmoothTwoForm.Tames FU JₚU := restrictGraphStructure_tame U
    (fun p _ ↦ SmoothTwoForm.tames_iff.1 (nativeReferenceGraphForm_tame D) p)
  obtain ⟨C,hC,hCdom⟩ := exists_uniform_tangent_quadratic_domination
    (continuous_form_pairing_on_tangentBundle ΩU Jₒ) (continuous_form_pairing_on_tangentBundle FU JₚU)
    (tangent_form_pairing_homogeneous ΩU Jₒ) (tangent_form_pairing_homogeneous FU JₚU)
    (SmoothTwoForm.tames_iff.1 hJU) hK
  obtain ⟨C',hC',hCdom'⟩ := exists_uniform_tangent_quadratic_domination
    (continuous_form_pairing_on_tangentBundle FU JₚU) (continuous_form_pairing_on_tangentBundle ΩU Jₒ)
    (tangent_form_pairing_homogeneous FU JₚU) (tangent_form_pairing_homogeneous ΩU Jₒ)
    (SmoothTwoForm.tames_iff.1 hFU) hK
  have hEQ (x : U) (v : TangentSpace IG x) :
      let a := Manifold.tangentSpaceOpenEquiv (I := IG) x v
      FU.eval₂ x v (JₚU x v) = (a.1.1^2 + a.1.2^2) +
        form.eval₂ (x : R2 × M).2 a.2
          (D.complexStructure.tangentEndomorphism (x : R2 × M) a.2) := by
    change (let a := Manifold.tangentSpaceOpenEquiv (I := IG) x v; FU.eval₂ x v (JₚU x v) =
      _) 
    exact (open_graph_pairing_eq F Jₚ U x v).trans (nativeReferenceGraphForm_pairing D _ _)
  refine ⟨C,hC,C',hC',?_⟩
  intro x hx v
  have h := hCdom x hx v
  have h' := hCdom' x hx v
  change FU.eval₂ x v (JₚU x v) ≤ C * ΩU.eval₂ x v (Jₒ x v) at h
  change ΩU.eval₂ x v (Jₒ x v) ≤ C' * FU.eval₂ x v (JₚU x v) at h'
  rw [hEQ] at h h'
  exact ⟨h,h'⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_interior_tame_graph_native_pairing_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_interior_tame_graph_native_pairing_equiv
