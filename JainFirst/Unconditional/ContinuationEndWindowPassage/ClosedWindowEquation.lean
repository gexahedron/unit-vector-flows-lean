module

public import JainFirst.HomogeneousStripClosedLimit
import JainFirst.Unconditional.Extraction.LevelChartConvergence
import all JainFirst.StripCompactnessRescaling
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! The exact equation holds to the two edges of an open endpoint window
by continuity, without requiring the same equation outside that window. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationEndWindowPassage

open Floer StripCompactness HigherConvergence

set_option autoImplicit false

local notation "Iℂ" => 𝓘(ℝ, ℂ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form}

private theorem local_closed_tangent {Ω : Set ℂ} (hΩ : IsOpen Ω) {v : ℂ → M}
    (hv : ContMDiffOn Iℂ I ∞ v (complexStrip ∩ Ω)) (a : ℂ) :
    ContMDiffOn Iℂ I.tangent 0
      (fun z ↦ (⟨v z, mfderivWithin Iℂ I v (complexStrip ∩ Ω) z a⟩ :
        TangentBundle I M)) (complexStrip ∩ Ω) := by
  let lift (z : ℂ) := (tangentBundleModelSpaceHomeomorph Iℂ).symm (z, a)
  have hl : Continuous lift := (tangentBundleModelSpaceHomeomorph Iℂ).symm.continuous.comp
    (continuous_id.prodMk continuous_const)
  exact contMDiffOn_zero_iff.2
    (((hv.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).continuousOn_tangentMapWithin
      le_rfl (Extraction.uniqueDiffOn_complexStrip.inter hΩ).uniqueMDiffOn).comp hl.continuousOn (fun _ hz ↦ hz))

/-- Smoothness on the closed punctured source and the exact equation on its
interior give the exact within derivative equation at both actual edges. -/
theorem closed_window_equation_of_interior
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {v : ℂ → M}
    (hv : ContMDiffOn Iℂ I ∞ v (complexStrip ∩ Ω))
    (hCR : ∀ z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ Ω,
      mfderiv Iℂ I v z Complex.I = D.complexStructure.freezeSmooth z.im (v z)
        (mfderiv Iℂ I v z (1 : ℂ))) :
    ∀ z ∈ complexStrip ∩ Ω,
      mfderivWithin Iℂ I v (complexStrip ∩ Ω) z Complex.I =
        D.complexStructure.freezeSmooth z.im (v z)
          (mfderivWithin Iℂ I v (complexStrip ∩ Ω) z (1 : ℂ)) := by
  let S := complexStrip ∩ Ω
  let U : Set ℂ := {z | z.im ∈ Ioo (0 : ℝ) 1}
  let Q : Set ℂ := U ∩ Ω
  have hQ : IsOpen Q := (isOpen_Ioo.preimage continuous_im).inter hΩ
  have hQS : Q ⊆ S := fun _ hz ↦ ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
  let d := mfderivWithin Iℂ I v S
  let f (z : ℂ) := (⟨v z, d z Complex.I⟩ : TangentBundle I M)
  let g (z : ℂ) := (⟨v z, D.complexStructure.tangentEndomorphism (z.im, v z)
    (d z (1 : ℂ))⟩ : TangentBundle I M)
  have hf : ContinuousOn f S := (local_closed_tangent hΩ hv Complex.I).continuousOn
  have hp : ContMDiffOn Iℂ (𝓘(ℝ).prod I) 0 (fun z ↦ (z.im, v z)) S :=
    Complex.imCLM.contDiff.contMDiff.contMDiffOn.prodMk (hv.of_le (by simp))
  have hfield := D.complexStructure.contMDiff_tangentEndomorphism.of_le
    (show (0 : ℕ∞ω) ≤ ∞ by simp)
  have hg : ContinuousOn g S :=
    ((hfield.comp_contMDiffOn hp).clm_bundle_apply (local_closed_tangent hΩ hv 1)).continuousOn
  have hEq : EqOn f g Q := by
    intro z hz
    have hd : d z = mfderiv Iℂ I v z :=
      mfderivWithin_of_mem_nhds (mem_of_superset (hQ.mem_nhds hz) hQS)
    have hc := hCR z hz
    change _ = (D.complexStructure.freezeSmooth z.im).toEndomorphism _ _ at hc
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply] at hc
    change (⟨v z, d z Complex.I⟩ : TangentBundle I M) =
      ⟨v z, D.complexStructure.tangentEndomorphism _ (d z (1 : ℂ))⟩
    rw [hd, hc]
    rfl
  have hStrip : closure U = complexStrip := by
    rw [show U = Complex.im ⁻¹' Ioo (0 : ℝ) 1 from rfl,
      Complex.closure_preimage_im, closure_Ioo zero_ne_one]
    rfl
  have hclosure : S ⊆ closure Q := by
    change complexStrip ∩ Ω ⊆ closure (U ∩ Ω)
    rw [← hStrip]
    exact hΩ.closure_inter
  have heq := hEq.of_subset_closure hf hg hQS hclosure
  intro z hz
  have h := congrArg (fun q : TangentBundle I M ↦ (q.2 : E)) (heq hz)
  change _ = (D.complexStructure.freezeSmooth z.im).toEndomorphism _ _
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
  exact h

/-- A holomorphic half-plane reading transfers the exact local equation
to both sides of the actual boundary, with the original time coefficient. -/
theorem closed_window_comp_equation {Ω : Set ℂ} (hΩ : IsOpen Ω) {v : ℂ → M}
    (hv : ContMDiffOn Iℂ I ∞ v (complexStrip ∩ Ω))
    (hCR : ∀ z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ Ω,
      mfderiv Iℂ I v z Complex.I = D.complexStructure.freezeSmooth z.im (v z)
        (mfderiv Iℂ I v z (1 : ℂ)))
    {g : ℂ → ℂ} {S : Set ℂ} {z : ℂ} (hz : z ∈ S)
    (hS : UniqueDiffWithinAt ℝ S z)
    (hm : MapsTo g S (complexStrip ∩ Ω)) (hg : DifferentiableAt ℂ g z) :
    mfderivWithin Iℂ I (v ∘ g) S z Complex.I =
      (D.complexStructure.freezeSmooth (g z).im) ((v ∘ g) z)
        (mfderivWithin Iℂ I (v ∘ g) S z (1 : ℂ)) := by
  apply StableExtraction.cauchyRiemann_comp_complex hS hm hg
    (hv.mdifferentiableOn (by simp) _ (hm hz))
  have h := closed_window_equation_of_interior hΩ hv hCR (g z) (hm hz)
  exact h

end JainFirst.Unconditional.ContinuationEndWindowPassage

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.closed_window_equation_of_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.closed_window_equation_of_interior

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.closed_window_comp_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.closed_window_comp_equation
