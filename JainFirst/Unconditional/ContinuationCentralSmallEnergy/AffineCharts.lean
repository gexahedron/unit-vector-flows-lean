module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.LocalReading
public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryOneSided
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Quantitative local chart choices for the actual nonautonomous
coefficients on a compact source window. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold OnePoint

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open Extraction.SmallEnergy Floer

set_option autoImplicit false

variable {E H M Y F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' (⊤ : ℕ∞) N]
  {form : SmoothTwoForm I M} {D : ContinuationData form}

local notation "R2" => (ℝ × ℝ)
local notation "Idom" => 𝓘(ℝ, R2)

/-- The usual translation or half-turn, as a smooth map on the full source. -/
def readingAffine (c : R2) (ε : ℝ) : ContMDiffMap Idom Idom R2 R2 ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  ⟨fun q ↦ c + ε • q, by
    have h : ContDiff ℝ (⊤ : ℕ∞) (fun q : R2 ↦ c + ε • q) := by fun_prop
    exact h.contMDiff⟩

/-- The actual continuation structure in the fixed affine reading. -/
def readingStructure (D : ContinuationData form) (c : R2) (ε : ℝ)
    (q : R2) (x : M) : AlmostComplexStructure (TangentSpace I x) :=
  (D.complexStructure.freezeSmooth (c + ε • q)).almostComplexStructureAt x

/-- Only the signed time coefficient is changed by the chosen reading. -/
def readingKt (D : ContinuationData form) (c : R2) (ε : ℝ) (q : R2) (x : M) : ℝ :=
  ε * D.hamiltonian (c + ε • q, x)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem readingStructure_eq_family (D : ContinuationData form) (c : R2) (ε : ℝ) :
    readingStructure D c ε =
      fun q x ↦ (D.complexStructure.comp (readingAffine c ε)).almostComplexStructureAt (q, x) := by
  funext q x
  apply AlmostComplexStructure.toLinearMap_injective
  rw [ContMDiffAlmostComplexStructureFamily.almostComplexStructureAt_toLinearMap,
    ContMDiffAlmostComplexStructureFamily.comp_toEndomorphism_apply]
  ext v
  simp only [readingStructure, SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
  rfl

omit [I.Boundaryless] in
theorem readingHalfChartData (hform : form.IsNondegenerate) (D : ContinuationData form)
    (c : R2) (ε : ℝ) (U : Set R2) :
    HalfChartDataConvergeWithin form (fun _ ↦ readingStructure D c ε) stripZero
      (fun _ ↦ readingKt D c ε) U := by
  apply halfChartDataConvergeWithin_const U ?_ (contDiffOn_stripZero hform (∞ : OnePoint ℕ)) ?_
  · intro α
    rw [readingStructure_eq_family]
    exact (contDiffOn_almostComplexInChartAt_family _ α).of_le (by simp)
  · intro α
    refine contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiff form hform (n := 3) (by simp) ?_ α
    have h : ContMDiff ((Idom).prod I) ((Idom).prod I) ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun q : R2 × M ↦ (readingAffine c ε q.1, q.2)) :=
      (((readingAffine c ε).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
    exact (contMDiff_const.mul (D.hamiltonian.contMDiff.comp h)).of_le (by simp)

/-- One compact affine continuation source window. Requires the actual
s-dependent structure to be constant on this side only, not throughout
the window or along the other side. -/
theorem exists_affine_confined_gradient (hform : form.IsNondegenerate)
    {i : M → Y} (hi : ContMDiff I 𝓘(ℝ, Y) 1 i) (hiE : IsEmbedding i)
    {j : N → M} (hj : hform.IsLagrangianEmbedding I' j) (hjClosed : IsClosed (range j))
    {K : Set M} (hK : IsCompact K)
    {c : R2} {ε : ℝ} (hcε : (ε = 1 ∧ c.2 = 0) ∨ (ε = -1 ∧ c.2 = 1))
    {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : form.Tames J₀)
    (hEdge : ∀ q : R2, q.2 = 0 → ∀ x : M,
      readingStructure D c ε q x = J₀.almostComplexStructureAt x)
    {R : Set R2} (hR : IsCompact R) (hRH : R ⊆ upperHalf) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
      (u : ContinuationStrip D lower upper input output)
      {z' : R2} {r : ℝ}, 0 ≤ z'.2 → z'.2 ≤ 1 / 2 → 0 < r → r ≤ 1 / 4 →
      ball z' r ∩ upperHalf ⊆ R →
      (∀ q ∈ ball z' r, q.2 = 0 → stripMap u.map (c + ε • q) ∈ range j) →
      MapsTo (stripMap u.map) (ball (c + ε • z') r ∩ closedStrip) K →
      r ^ 2 + ∫ q in ball (c + ε • z') r ∩ closedStrip, continuationDensity D u.map q < δ →
      r ^ 2 * ‖fderivWithin ℝ (i ∘ stripMap u.map) closedStrip (c + ε • z')‖ ^ 2 ≤
        C * (r ^ 2 + ∫ q in ball (c + ε • z') r ∩ closedStrip, continuationDensity D u.map q) := by
  let U : Set R2 := univ
  have hU : IsOpen U := isOpen_univ
  have hRU : R ⊆ reflectDomain U := fun q hq ↦
    inter_upperHalf_subset_reflectDomain U ⟨mem_univ _, hRH hq⟩
  obtain ⟨δ, hδ, C, hC, hev⟩ := ContinuationEndWindowPassage.confined_half_reading_gradient
    hform hi hiE hJ₀ hj hjClosed hK (isOpen_reflectDomain hU) hR hRU hRH
    (halfChartDataConverge_reflectDomain hU (readingHalfChartData hform D c ε U))
    (fun _ q _ x ↦ by
      intro v hv
      simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, readingStructure,
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
        ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
        ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply,
        ContMDiffAlmostComplexStructureFamily.tangentEndomorphism] using D.tame (c + ε • q) x v hv)
    (fun _ q _ hq x ↦ hEdge q hq x) (fun _ _ _ _ _ ↦ rfl)
  obtain ⟨p, hp⟩ := hev.exists
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro lower upper input output u z' r hz'0 hz'2 hr hr4 hB hL hConf hE
  exact continuation_strip_reading hi u hcε (fun _ ↦ rfl) rfl hp hz'0 hz'2 hr hr4 hB hL hConf hE

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.exists_affine_confined_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.exists_affine_confined_gradient
