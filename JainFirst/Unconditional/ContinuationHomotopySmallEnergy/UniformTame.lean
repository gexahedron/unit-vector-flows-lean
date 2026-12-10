module

public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.CompactFamilyStructure

/-!
# One graph area coefficient for a compact parameter family

The original vertical form and the original family of graph structures are
retained. Pointwise positivity of the vertical block, compactness of the
parameter and target carrier, and openness of tameness give one positive
horizontal area coefficient. No uniform taming estimate is a hypothesis.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationHomotopySmallEnergy

open ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I

/-- Positivity of the frozen product structure is equivalent to positivity
of its original physical block. The auxiliary coordinate adds no premise. -/
theorem frozenFamilyStructure_tame_iff (form : SmoothTwoForm I M)
    (J : ContMDiffAlmostComplexStructureFamily I M Ib R2 ⊤) (p : R2 × M) :
    p ∈ graphTameLocus ((graphPlaneForm 1 one_ne_zero).prod form)
      (frozenFamilyStructure J) ↔
      ∀ v : TangentSpace I p.2, v ≠ 0 →
        0 < form.eval₂ p.2 v (J.tangentEndomorphism p v) := by
  constructor
  · intro hp v hv
    have hn : ((0 : R2), v) ≠ 0 := fun h ↦ hv (congrArg Prod.snd h)
    have h := hp (0, v) hn
    rw [frozenFamilyStructure_apply, graphProductForm_eval] at h
    simpa only [Prod.fst_zero, Prod.snd_zero, neg_zero,
      sub_zero, mul_zero, zero_add] using h
  · exact frozenFamilyStructure_tame_at form J p

/-- A compact family of triangular graph structures admits one base area
coefficient. The parameter carrier may include the short-neck family or
the compact affine segment of either translated comparison. -/
theorem exists_uniform_graph_taming
    (form : SmoothTwoForm I M)
    (J : ContMDiffAlmostComplexStructureFamily Ig (R2 × M) Ib R2 ⊤)
    (hH : ∀ p : R2 × (R2 × M), ∀ v : TangentSpace Ig p.2,
      (J.tangentEndomorphism p v).1 = (-v.1.2, v.1.1))
    {K : Set (R2 × (R2 × M))} (hK : IsCompact K)
    (hV : ∀ p ∈ K, ∀ v : TangentSpace I p.2.2, v ≠ 0 →
      0 < form.eval₂ p.2.2 v (J.tangentEndomorphism p (0, v)).2) :
    ∃ (C : ℝ) (hC : 0 < C), ∀ p ∈ K,
      ∀ v : TangentSpace Ig p.2, v ≠ 0 →
        0 < ((graphPlaneForm C hC.ne').prod form).eval₂ p.2 v
          (J.tangentEndomorphism p v) := by
  classical
  have hx (p : K) : ∃ (C : ℝ) (hC : 0 < C),
      (p : R2 × (R2 × M)) ∈
        graphTameLocus ((graphPlaneForm 1 one_ne_zero).prod
          ((graphPlaneForm C hC.ne').prod form)) (frozenFamilyStructure J) := by
    let A : (R2 × E) →L[ℝ] (R2 × E) := J.tangentEndomorphism p
    let B : E →L[ℝ] E →L[ℝ] ℝ :=
      (form.bilinFormAt p.val.2.2).toContinuousBilinearMap
    have hv : ∀ v : E, v ≠ 0 → 0 < B v (A (0, v)).2 := by
      intro v hv
      exact (SmoothForm.bilinFormAt_apply form p.val.2.2 v (A (0, v)).2).symm ▸
        hV p p.property v hv
    obtain ⟨C, hC, hp⟩ := exists_base_area_tames_triangular A B (hH p) hv
    refine ⟨C, hC, frozenFamilyStructure_tame_at _ J p ?_⟩
    intro v hv
    rw [graphProductForm_eval]
    exact (SmoothForm.bilinFormAt_apply form p.val.2.2 v.2 (A v).2) ▸ hp v hv
  choose C hC hpt using hx
  let O : K → Set (R2 × (R2 × M)) := fun p ↦
    graphTameLocus ((graphPlaneForm 1 one_ne_zero).prod
      ((graphPlaneForm (C p) (hC p).ne').prod form)) (frozenFamilyStructure J)
  have hOo (p : K) : IsOpen (O p) := graphTameLocus_isOpen _ _
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover O hOo
    (fun p hp ↦ mem_iUnion.2 ⟨⟨p, hp⟩, hpt ⟨p, hp⟩⟩)
  obtain ⟨L, hL, hbound⟩ := Extraction.SmallEnergy.exists_nonneg_ge_of_finset T C
  have hL1 : 0 < L + 1 := by linarith
  refine ⟨L + 1, hL1, ?_⟩
  intro p hp v hv
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hT hp)
  have hpos := (frozenFamilyStructure_tame_iff
    ((graphPlaneForm (C q) (hC q).ne').prod form) J p).1 hpq v hv
  rw [graphProductForm_eval, hH] at hpos ⊢
  have hplane : 0 ≤ v.1.1 * v.1.1 - v.1.2 * -v.1.2 := by
    nlinarith [sq_nonneg v.1.1, sq_nonneg v.1.2]
  have hcoef : C q ≤ L + 1 := (hbound q hq).trans (by linarith)
  exact hpos.trans_le
    (add_le_add (mul_le_mul_of_nonneg_right hcoef hplane) le_rfl)

end JainFirst.Unconditional.ContinuationHomotopySmallEnergy
