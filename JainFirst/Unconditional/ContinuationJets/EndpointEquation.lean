module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.FixedPhysicalGraphEnergy
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ShiftedConcentration
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Coordinates
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# The original endpoint equations on translated compact windows

The map remains the literal translated continuation map. Only a fixed compact
window is placed in the exact autonomous end; no global autonomous strip is
constructed. Both signs and both actual boundary tracks are retained.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationJets

open Floer ContinuationCentralSmallEnergy ContinuationCentralEquationPassage
  ContinuationEndWindowPassage ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form} {P : StripData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "Ig" => ModelWithCorners.prod Ib I

/-- Horizontal translation preserves smoothness up to both original
boundary lines; the graph retains the unshifted source coordinate. -/
theorem shifted_endpoint_graph_smooth
    (u : ContinuationStrip D lower upper input output) (a : ℝ) :
    ContMDiffOn Ib Ig ∞
      (fixedPhysicalGraph (stripMap (compactStripShift a u.map))) closedStrip :=
  contMDiff_id.contMDiffOn.prodMk (u.compactStripShift_smooth a)

variable [FiniteDimensional ℝ E]

/-- On the exact endpoint locus the translated physical graph solves
the graph equation of the same original autonomous endpoint datum. -/
theorem shifted_endpoint_graph_equation (hf : form.IsNondegenerate)
    (u : ContinuationStrip D lower upper input output)
    {A : Set ℝ} (hD : D.ExactOnStripData P A) (a : ℝ)
    {z : R2} (hz : z ∈ openStrip) (hza : z.1 + a ∈ A) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((continuationPhysicalGraphACS hf (ContinuationData.ofStripData P)).almostComplexStructureAt
        (fixedPhysicalGraph (stripMap (compactStripShift a u.map)) z))
      (mfderiv Ib Ig (fixedPhysicalGraph (stripMap (compactStripShift a u.map))) z).toLinearMap := by
  let m := compactStripShift a u.map
  have hO : IsOpen (openStrip : Set R2) := isOpen_Ioo.preimage continuous_snd
  have hsub : (openStrip : Set R2) ⊆ closedStrip := fun _ h ↦ ⟨h.1.le, h.2.le⟩
  have hu : MDifferentiableAt Ib I (stripMap m) z :=
    ((u.compactStripShift_smooth a) z (hsub hz)).mdifferentiableWithinAt
      (by simp) |>.mdifferentiableAt
        (Filter.mem_of_superset (hO.mem_nhds hz) hsub)
  have hg (v : R2) :
      (mfderiv Ib Ig (fixedPhysicalGraph (stripMap m)) z v : R2 × E) =
        (v, (mfderiv Ib I (stripMap m) z v : E)) :=
    fixedPhysicalGraph_mfderiv hu v
  have heq : stripTimeDerivative P m z =
      P.complexStructure.tangentEndomorphism (z.2, stripMap m z)
        (mfderiv Ib I (stripMap m) z (1, 0)) := by
    have h := eq_neg_of_add_eq_zero_left (u.compactStripShift_equation_onEnd hD a z hz hza)
    rw [h, map_neg, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply, neg_neg]
  rw [isComplexLinearMap_stdComplexLine_iff]
  simp only [ContinuousLinearMap.coe_coe, stdComplexLineReal_eq, stdComplexLineImag_eq,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  let B := (continuationPhysicalGraphACS hf (ContinuationData.ofStripData P)).toEndomorphism
    (z, stripMap m z)
  refine (hg (0, 1)).trans (?_ : _ = B _)
  refine Eq.trans ?_ (congrArg B (hg (1, 0)).symm)
  change _ = physicalGraphEndomorphism ((AlmostComplexStructure.product ℝ).constSmooth)
    (ContinuationData.ofStripData P).complexStructure _ (z, stripMap m z) _
  rw [physicalGraphEndomorphism_apply]
  simp only [AlmostComplexStructure.constSmooth_apply, AlmostComplexStructure.product_apply,
    neg_zero, zero_smul, sub_zero, one_smul]
  refine Prod.ext rfl ?_
  rw [← sub_eq_iff_eq_add]
  simpa only [ContinuationData.ofStripData,
    ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
    ContMDiffAlmostComplexStructureFamily.comp,
    ContMDiffAlmostComplexStructureFamily.ofContMDiff,
    ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk, stripTimeDerivative] using heq

/-- The exact endpoint-window hypothesis gives the graph equation and
both original fixed-brane traces on every compact closed-strip window. -/
theorem shifted_endpoint_graph_local_equation (hf : form.IsNondegenerate)
    {L₀ L₁ : Set M}
    (u : ℕ → ContinuationStrip D lower upper input output) (a : ℕ → ℝ)
    (hExact : ∀ Q : Set R2, IsCompact Q → Q ⊆ closedStrip → ∀ᶠ n in atTop,
      ∀ z ∈ Q, z.1 + a n ∈ exactEndpointLocus D P lower upper L₀ L₁) :
    ∀ A : Set R2, IsCompact A → ∀ᶠ n in atTop,
      (∀ z ∈ openStrip ∩ A, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((continuationPhysicalGraphACS hf (ContinuationData.ofStripData P)).almostComplexStructureAt
          (fixedPhysicalGraph (stripMap (compactStripShift (a n) (u n).map)) z))
        (mfderiv Ib Ig
          (fixedPhysicalGraph (stripMap (compactStripShift (a n) (u n).map))) z).toLinearMap) ∧
      (∀ z ∈ closedStrip ∩ A, z.2 = 0 →
        fixedPhysicalGraph (stripMap (compactStripShift (a n) (u n).map)) z ∈
          {q : R2 | q.2 = 0} ×ˢ L₀) ∧
      (∀ z ∈ closedStrip ∩ A, z.2 = 1 →
        fixedPhysicalGraph (stripMap (compactStripShift (a n) (u n).map)) z ∈
          {q : R2 | q.2 = 1} ×ˢ L₁) := by
  intro A hA
  have hQ : IsCompact (closedStrip ∩ A) :=
    hA.inter_left (isClosed_Icc.preimage continuous_snd)
  filter_upwards [hExact (closedStrip ∩ A) hQ inter_subset_left] with n hn
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact shifted_endpoint_graph_equation hf (u n)
      (exactEndpointLocus_coefficients D P lower upper L₀ L₁) (a n) hz.1
      (hn z ⟨Ioo_subset_Icc_self hz.1, hz.2⟩)
  · intro z hz h0
    refine ⟨h0, ?_⟩
    exact shifted_at_lower (u n) (A := exactEndpointLocus D P lower upper L₀ L₁)
      (fun _ hs ↦ hs.2.2.1) (a n) h0 (hn z hz)
  · intro z hz h1
    refine ⟨h1, ?_⟩
    exact shifted_at_upper (u n) (A := exactEndpointLocus D P lower upper L₀ L₁)
      (fun _ hs ↦ hs.2.2.2) (a n) h1 (hn z hz)

omit [FiniteDimensional ℝ E] in
/-- The original negative collar carries both exact coefficients and
both endpoint labels. -/
theorem negative_exact_endpoint_ray {L₀ L₁ : Set M}
    (hcol : NegativeExactCollar D lower upper P L₀ L₁) :
    Iic (0 : ℝ) ⊆ exactEndpointLocus D P lower upper L₀ L₁ := by
  intro s hs
  exact ⟨hcol.coefficients.hamiltonian s hs, hcol.coefficients.complexStructure s hs,
    hcol.lower_eq _ (Or.inr ⟨s, hs, rfl⟩), hcol.upper_eq _ (Or.inr ⟨s, hs, rfl⟩)⟩

omit [FiniteDimensional ℝ E] in
/-- The original positive collar carries both exact coefficients and
both endpoint labels. -/
theorem positive_exact_endpoint_ray {L₀ L₁ : Set M}
    (hcol : PositiveExactCollar D lower upper P L₀ L₁) :
    Ici (1 : ℝ) ⊆ exactEndpointLocus D P lower upper L₀ L₁ := by
  intro s hs
  exact ⟨hcol.coefficients.hamiltonian s hs, hcol.coefficients.complexStructure s hs,
    hcol.lower_eq _ (Or.inr ⟨s, hs, rfl⟩), hcol.upper_eq _ (Or.inr ⟨s, hs, rfl⟩)⟩

omit [FiniteDimensional ℝ E] in
/-- Negative breaking reads the end component at the original shift `−R`. -/
theorem negative_exact_endpoint_windows {L₀ L₁ : Set M}
    (hcol : NegativeExactCollar D lower upper P L₀ L₁)
    (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop) :
    ∀ Q : Set R2, IsCompact Q → Q ⊆ closedStrip → ∀ᶠ n in atTop,
      ∀ z ∈ Q, z.1 + -length n ∈ exactEndpointLocus D P lower upper L₀ L₁ :=
  eventually_exact_endpoint_windows_of_escape false (negative_exact_endpoint_ray hcol)
    (tendsto_neg_atTop_atBot.comp hLength)

omit [FiniteDimensional ℝ E] in
/-- Positive breaking reads the end component at the original shift `+R`. -/
theorem positive_exact_endpoint_windows {L₀ L₁ : Set M}
    (hcol : PositiveExactCollar D lower upper P L₀ L₁)
    (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop) :
    ∀ Q : Set R2, IsCompact Q → Q ⊆ closedStrip → ∀ᶠ n in atTop,
      ∀ z ∈ Q, z.1 + length n ∈ exactEndpointLocus D P lower upper L₀ L₁ :=
  eventually_exact_endpoint_windows_of_escape true (positive_exact_endpoint_ray hcol) hLength

end JainFirst.Unconditional.ContinuationJets
