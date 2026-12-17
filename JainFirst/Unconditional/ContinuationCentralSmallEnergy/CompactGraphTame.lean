module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.PointwiseGraphTame
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.OpenTameRegion
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphBoundaryLabels
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.AffineCharts

/-! One tame product form near the actual compact confined graph; no
uniformity is asserted on the whole noncompact cylindrical target. -/

@[expose] public noncomputable section

open Function Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I

theorem graphPlaneForm_eval (C : ℝ) (hC : C ≠ 0) (z v w : R2) :
    (graphPlaneForm C hC).eval₂ z v w = C * (v.1 * w.2 - v.2 * w.1) := by
  rw [graphPlaneForm, SymplecticForm.constSmooth_apply,
    SymplecticForm.rescale_apply, stdSymplecticForm_apply]
  simp only [Real.inner_apply]

omit [FiniteDimensional ℝ E] in
theorem graphProductForm_eval (form : SmoothTwoForm I M) (C : ℝ) (hC : C ≠ 0)
    (p : R2 × M) (v w : TangentSpace Ig p) :
    ((graphPlaneForm C hC).prod form).eval₂ p v w =
      C * (v.1.1 * w.1.2 - v.1.2 * w.1.1) + form.eval₂ p.2 v.2 w.2 := by
  rw [SmoothTwoForm.eval₂_prod, Manifold.tangentSpaceProdEquiv_apply,
    Manifold.tangentSpaceProdEquiv_apply]
  rw [graphPlaneForm_eval]

theorem exists_tame_open_neighborhood_of_confined_graph
    (form : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure Ig (R2 × M))
    (hH : ∀ p (v : TangentSpace Ig p), (J p v).1 = (-v.1.2,v.1.1))
    (hV : ∀ (p : R2 × M) (v : TangentSpace I p.2), v ≠ 0 → 0 < form.eval₂ p.2 v (J p (0,v)).2)
    {K : Set (R2 × M)} (hK : IsCompact K) :
    ∃ (C : ℝ) (hC : 0 < C) (U : TopologicalSpace.Opens (R2 × M)), K ⊆ U ∧
      ∀ p ∈ U, ∀ v : TangentSpace Ig p, v ≠ 0 →
        0 < ((graphPlaneForm C hC.ne').prod form).eval₂ p v (J p v) := by
  classical
  have hx (p : R2 × M) :
      ∃ (C : ℝ) (hC : 0 < C), p ∈ graphTameLocus ((graphPlaneForm C hC.ne').prod form) J := by
    let A : R2 × E →L[ℝ] R2 × E := J.toEndomorphism p
    let B : E →L[ℝ] E →L[ℝ] ℝ := (form.bilinFormAt p.2).toContinuousBilinearMap
    have hv : ∀ v : E, v ≠ 0 → 0 < B v (A (0,v)).2 := by
      intro v hv
      exact (SmoothForm.bilinFormAt_apply form p.2 v (J p (0,v)).2).symm ▸ hV p v hv
    obtain ⟨C, hC, hp⟩ := exists_base_area_tames_triangular A B (hH p) hv
    refine ⟨C,hC,?_⟩
    intro v hv
    rw [graphProductForm_eval]
    exact (SmoothForm.bilinFormAt_apply form p.2 v.2 (J p v).2) ▸ hp v hv
  choose C hC hpt using hx
  let O := fun p ↦ graphTameLocus ((graphPlaneForm (C p) (hC p).ne').prod form) J
  have hOo (p : R2 × M) : IsOpen (O p) := graphTameLocus_isOpen _ _
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover O hOo (fun p _ ↦ mem_iUnion.2 ⟨p,hpt p⟩)
  obtain ⟨L, hL, hbound⟩ := exists_nonneg_ge_of_finset T C
  have hL1 : 0 < L + 1 := by linarith
  refine ⟨L+1,hL1,⟨_,graphTameLocus_isOpen ((graphPlaneForm (L+1) hL1.ne').prod form) J⟩,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,hpq⟩ := mem_iUnion₂.1 (hT hp)
    intro v hv
    have hpv := hpq v hv
    rw [graphProductForm_eval, hH] at hpv ⊢
    have hplane : 0 ≤ v.1.1 * v.1.1 - v.1.2 * -v.1.2 := by nlinarith [sq_nonneg v.1.1, sq_nonneg v.1.2]
    have hcoef : C q ≤ L + 1 := (hbound q hq).trans (by linarith)
    exact hpv.trans_le (add_le_add (mul_le_mul_of_nonneg_right hcoef hplane) le_rfl)
  · exact fun _ hp v hv ↦ hp v hv

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.exists_tame_open_neighborhood_of_confined_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.exists_tame_open_neighborhood_of_confined_graph
