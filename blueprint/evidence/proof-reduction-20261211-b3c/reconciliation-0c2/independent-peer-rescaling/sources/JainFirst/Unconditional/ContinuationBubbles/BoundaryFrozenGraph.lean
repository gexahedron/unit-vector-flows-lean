module

public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingGraphCore
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Exact physical readback of a vertical continuation graph limit. Once
the first projection is the original attaching point, the Hamiltonian
horizontal terms are identically zero on its derivative. The physical
limit is holomorphic for the original native structure at that point. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ic" => 𝓘(ℝ, ℂ)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I

omit [FiniteDimensional ℝ E] in
theorem continuation_frozen_tame (D : ContinuationData form) (p : R2) :
    form.Tames (D.complexStructure.freezeSmooth p) := by
  rw [SmoothTwoForm.tames_iff]
  intro x a ha
  change 0 < form.eval₂ x a ((D.complexStructure.freezeSmooth p).toEndomorphism x a)
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
  exact D.tame p x a ha

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The exact physical derivative of a homogeneous graph in a constant
source fibre is vertical. Applies to both whole-plane and closed
half-plane limits, preserving the actual chart derivatives within their
source. -/
theorem frozen_graph_mfderivWithin_push
    (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M)) {Γ : ℂ → R2 × M} {S : Set ℂ}
    (hS : UniqueMDiffOn Ic S) (hΓ : ContMDiffOn Ic Ig ∞ Γ S)
    {p : R2} (hSource : ∀ z ∈ S, (G (Γ z)).1 = p)
    {z : ℂ} (hz : z ∈ S) (a : ℂ) :
    mfderiv Ig Ig G (Γ z) (mfderivWithin Ic Ig Γ S z a) =
      (0,mfderivWithin Ic I (fun q ↦ (G (Γ q)).2) S z a) := by
  let v := fun q ↦ (G (Γ q)).2
  have hv : ContMDiffOn Ic I ∞ v S :=
    contMDiff_snd.comp_contMDiffOn (G.contMDiff.comp_contMDiffOn hΓ)
  have hG := G.contMDiff.mdifferentiableAt (by simp) (x := Γ z)
  have hΓ' := (hΓ.mdifferentiableOn (by simp)) z hz
  have hh := DFunLike.congr_fun (mfderiv_comp_mfderivWithin z hG hΓ' (hS z hz)) a
  have hEq : ∀ q ∈ S, (G ∘ Γ) q = (p,v q) :=
    fun q hq ↦ Prod.ext (hSource q hq) rfl
  have hde := mfderivWithin_congr_of_mem (I := Ic) (I' := Ig) hEq hz
  erw [hde] at hh
  erw [mfderivWithin_prodMk mdifferentiableWithinAt_const
      ((hv.mdifferentiableOn (by simp)) z hz) (hS z hz), mfderivWithin_const] at hh
  exact hh.symm

/-- Physical readback is holomorphic for the literal frozen structure at
the original attaching source point. It does not require a zero-Hamiltonian
continuation datum, or equality of the ACS on the prelimit boundary. -/
theorem frozen_physical_equation_of_graph
    (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M)) (hf : form.IsNondegenerate)
    (D : ContinuationData form) {Γ : ℂ → R2 × M} {S : Set ℂ}
    (hS : UniqueMDiffOn Ic S) (hΓ : ContMDiffOn Ic Ig ∞ Γ S)
    {p : R2} (hSource : ∀ z ∈ S, (G (Γ z)).1 = p)
    (hCR : ∀ z ∈ S,
      mfderivWithin Ic Ig Γ S z Complex.I =
        SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)
          (Γ z) (mfderivWithin Ic Ig Γ S z (1 : ℂ))) :
    let v := fun z ↦ (G (Γ z)).2
    ContMDiffOn Ic I ∞ v S ∧ ∀ z ∈ S,
      mfderivWithin Ic I v S z Complex.I =
        D.complexStructure.freezeSmooth p (v z) (mfderivWithin Ic I v S z (1 : ℂ)) := by
  let v := fun z ↦ (G (Γ z)).2
  refine ⟨contMDiff_snd.comp_contMDiffOn (G.contMDiff.comp_contMDiffOn hΓ),?_⟩
  intro z hz
  have h :=
    (congrArg (mfderiv Ig Ig G (Γ z)) (hCR z hz)).trans
      (SmoothAlmostComplexStructure.mfderiv_pullback_apply G (continuationPhysicalGraphACS hf D)
        (Γ z) (mfderivWithin Ic Ig Γ S z (1 : ℂ)))
  erw [frozen_graph_mfderivWithin_push G hS hΓ hSource hz Complex.I,
    frozen_graph_mfderivWithin_push G hS hΓ hSource hz (1 : ℂ)] at h
  have hh := congrArg Prod.snd h
  change _ = (physicalGraphEndomorphism ((AlmostComplexStructure.product ℝ).constSmooth)
    D.complexStructure _ (G (Γ z)) (0,mfderivWithin Ic I v S z (1 : ℂ))).2 at hh
  erw [physicalGraphEndomorphism_apply] at hh
  have h0 : (0 : R2).1 = 0 := rfl
  have h1 : (0 : R2).2 = 0 := rfl
  simp only [AlmostComplexStructure.constSmooth_apply, AlmostComplexStructure.product_apply,
    h0,h1,neg_zero,zero_smul,add_zero] at hh
  erw [sub_zero] at hh
  change mfderivWithin Ic I v S z Complex.I =
    (D.complexStructure.freezeSmooth p).toEndomorphism (v z) (mfderivWithin Ic I v S z (1 : ℂ))
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
  have hh' : G (Γ z) = (p,v z) := Prod.ext (hSource z hz) rfl
  rw [← hh']
  exact hh

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.frozen_graph_mfderivWithin_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.frozen_graph_mfderivWithin_push

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.frozen_physical_equation_of_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.frozen_physical_equation_of_graph
