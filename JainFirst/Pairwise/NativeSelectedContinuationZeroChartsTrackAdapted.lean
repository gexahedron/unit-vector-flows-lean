module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionGauge
public import JainFirst.Floer.V4.PairExistence.SpatialStripBoundarySource
public import TauCeti.Geometry.Manifold.Complex.TotallyReal.AdaptedChart
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! The exact moving side, lifted to the original source graph, admits a
single ordinary adapted chart on a neighborhood of each attaching point.
The domain-dependent target structure is made autonomous by retaining the
source coordinate, not by freezing it along the edge. -/

@[expose] public noncomputable section

open Complex Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationZeroCharts

open Floer Floer.V4 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "Ic" => 𝓘(ℝ, ℂ)
local notation "Ir" => 𝓘(ℝ)

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M}

local notation "IG" => (ModelWithCorners.prod Ic I)

def complexI : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ Complex.I

theorem complexI_square (v : ℂ) : complexI (complexI v) = -v := by
  change Complex.I * (Complex.I * v) = -v
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

def graphDomainComplex : ContMDiffAlmostComplexStructure Ic ⊤ ℂ :=
  ContMDiffAlmostComplexStructure.const ⊤ complexI complexI_square

def trackVerticalComplex (D : ContinuationData form) (side : Bool) (q : ℂ × M) :
    AlmostComplexStructure (TangentSpace I q.2) :=
  (D.complexStructure.freeze (stripBoundaryPoint side q.1)).almostComplexStructureAt q.2

theorem trackVerticalComplex_toContinuousLinearMap
    (D : ContinuationData form) (side : Bool) (q : ℂ × M) :
    (trackVerticalComplex D side q).toLinearMap.toContinuousLinearMap =
      D.complexStructure.tangentEndomorphism (stripBoundaryPoint side q.1, q.2) := by
  ext v
  exact ((D.complexStructure.freeze (stripBoundaryPoint side q.1)).almostComplexStructureAt_apply
    q.2 v).trans (D.complexStructure.freeze_apply (stripBoundaryPoint side q.1) q.2 v)

/-- The graph target has the ordinary complex source structure in the
first factor and the actual unfrozen continuation structure in the second. -/
def boundaryTrackComplex (D : ContinuationData form) (side : Bool) :
    ContMDiffAlmostComplexStructure IG ⊤ (ℂ × M) :=
  ContMDiffAlmostComplexStructure.prodFamily graphDomainComplex (trackVerticalComplex D side) (by
    simp only [trackVerticalComplex_toContinuousLinearMap]
    exact D.complexStructure.contMDiff_tangentEndomorphism.comp
      (((contDiff_stripBoundaryPoint side).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))

theorem boundaryTrackComplex_apply (D : ContinuationData form) (side : Bool)
    (q : ℂ × M) (v : TangentSpace IG q) :
    boundaryTrackComplex D side q v =
      (Complex.I * v.1, D.complexStructure.tangentEndomorphism (stripBoundaryPoint side q.1, q.2) v.2) := by
  change (boundaryTrackComplex D side).toEndomorphism q v = _
  rw [boundaryTrackComplex, ContMDiffAlmostComplexStructure.prodFamily_toEndomorphism_apply,
    trackVerticalComplex_toContinuousLinearMap, graphDomainComplex,
    ContMDiffAlmostComplexStructure.const_toEndomorphism_apply]; rfl

variable {F HN N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ F HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]

/-- The actual trace is its graph over the real source axis. -/
def boundaryTrackGraph (g : ℝ × N → M) (q : ℝ × N) : ℂ × M := ((q.1 : ℂ), g q)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ F] [IsManifold IN ∞ N] in
private theorem boundaryTrackGraph_first
    {g : ℝ × N → M} (hg : ContMDiff (ModelWithCorners.prod Ir IN) I ∞ g) (q : ℝ × N)
    (v : TangentSpace (ModelWithCorners.prod Ir IN) q) :
    (mfderiv (ModelWithCorners.prod Ir IN) IG (boundaryTrackGraph g) q v).1 = (v.1 : ℂ) := by
  have hReal : MDifferentiableAt Ir Ic Complex.ofRealCLM q.1 :=
    Complex.ofRealCLM.mdifferentiableAt
  have hFirst : MDifferentiableAt (ModelWithCorners.prod Ir IN) Ic (fun p : ℝ × N ↦ (p.1 : ℂ)) q :=
    hReal.comp q mdifferentiableAt_fst
  have hGraph : MDifferentiableAt (ModelWithCorners.prod Ir IN) IG (boundaryTrackGraph g) q :=
    hFirst.prodMk (hg.mdifferentiableAt (by simp))
  rw [← hGraph.mfderiv_fst_apply v]
  change mfderiv (ModelWithCorners.prod Ir IN) Ic (Complex.ofRealCLM ∘ Prod.fst) q v = (v.1 : ℂ)
  rw [mfderiv_comp_apply q hReal mdifferentiableAt_fst, Complex.ofRealCLM.mfderiv_eq,
    mfderiv_fst]; rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ F] [IsManifold IN ∞ N] in
private theorem boundaryTrackGraph_vertical
    {g : ℝ × N → M} (hg : ContMDiff (ModelWithCorners.prod Ir IN) I ∞ g) (q : ℝ × N)
    (v : F) :
    (mfderiv (ModelWithCorners.prod Ir IN) IG (boundaryTrackGraph g) q ((0 : ℝ), v)).2 =
      mfderiv IN I (fun n ↦ g (q.1, n)) q.2 v := by
  have hGraph : ContMDiff (ModelWithCorners.prod Ir IN) IG ∞ (boundaryTrackGraph g) :=
    (Complex.ofRealCLM.contDiff.contMDiff.comp contMDiff_fst).prodMk hg
  rw [← (hGraph.mdifferentiableAt (by simp)).mfderiv_snd_apply]
  let incl : N → ℝ × N := fun n ↦ (q.1, n)
  have hIncl : MDifferentiableAt IN (ModelWithCorners.prod Ir IN) incl q.2 :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hD (a : F) : mfderiv IN (ModelWithCorners.prod Ir IN) incl q.2 a = (0, a) := by
    change mfderiv IN (ModelWithCorners.prod Ir IN) (fun n : N ↦ (q.1,n)) q.2 a = (0, a)
    rw [mfderiv_prod_right]
    rfl
  change mfderiv (ModelWithCorners.prod Ir IN) I g q (0, v) = mfderiv IN I (g ∘ incl) q.2 v
  have he := mfderiv_comp_apply q.2
    (hg.mdifferentiableAt (x := incl q.2) (by simp)) hIncl v
  simpa only [hD] using he.symm

omit [IsManifold IN ∞ N] in
/-- Vertical Lagrangian geometry controls the actual moving real trace in
the autonomous graph target, including the term caused by the track's
horizontal speed. The proof does not require the entire lifted trace to
be Lagrangian for a product symplectic form. -/
theorem boundaryTrackGraph_isTotallyReal
    (D : ContinuationData form) (side : Bool) (hω : form.IsNondegenerate)
    (g : ℝ × N → M) (hg : ContMDiff (ModelWithCorners.prod Ir IN) I ∞ g)
    (hEmb : Manifold.IsSmoothEmbedding (ModelWithCorners.prod Ir IN) IG ∞ (boundaryTrackGraph g))
    (hLag : ∀ s, hω.IsLagrangianEmbedding IN (fun n ↦ g (s, n)))
    (hdim : 2 * Module.finrank ℝ F = Module.finrank ℝ E) :
    IsTotallyRealEmbedding (ModelWithCorners.prod Ir IN) IG ∞
      (boundaryTrackComplex D side).almostComplexStructureAt (boundaryTrackGraph g) := by
  have hdim' : 2 * Module.finrank ℝ (ℝ × F) = Module.finrank ℝ (ℂ × E) := by
    simp only [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
    omega
  refine ⟨hEmb, hdim', isMaximalTotallyRealMap_iff.mpr ?_⟩
  intro q
  let A := (boundaryTrackComplex D side).almostComplexStructureAt (boundaryTrackGraph g q)
  let L := mfderiv (ModelWithCorners.prod Ir IN) IG (boundaryTrackGraph g) q
  let B := mfderiv IN I (fun n ↦ g (q.1,n)) q.2
  have hB (a b : F) :
      D.complexStructure.tangentEndomorphism (stripBoundaryPoint side (q.1 : ℂ), g q)
        (B a) = B b → B b = 0 := by
    intro he
    have hzero : form.eval₂ (g q) (B a) (B b) = 0 :=
      SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.1
        (hLag q.1).isLagrangianMap.isIsotropicMap q.2 a b
    have ha : B a = 0 := by
      by_contra hn
      have hh := D.tame (stripBoundaryPoint side (q.1 : ℂ)) (g q) (B a) hn
      rw [he, hzero] at hh
      exact (lt_irrefl _ hh)
    rw [← he, ha, map_zero]
  have hReal : IsTotallyReal A.toLinearMap (LinearMap.range L.toLinearMap) := by
    rw [isTotallyReal_iff, Submodule.disjoint_def]
    intro x hx hy
    obtain ⟨b, rfl⟩ := hx
    obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp hy
    obtain ⟨a, rfl⟩ := hy
    change A (L a) = L b at he
    have he' : boundaryTrackComplex D side (boundaryTrackGraph g q) (L a) = L b :=
      ((boundaryTrackComplex D side).almostComplexStructureAt_apply
        (boundaryTrackGraph g q) (L a)).symm.trans he
    rw [boundaryTrackComplex_apply] at he'
    have hFirst := congrArg Prod.fst he'
    change Complex.I * (L a).1 = (L b).1 at hFirst
    rw [boundaryTrackGraph_first hg q a, boundaryTrackGraph_first hg q b] at hFirst
    have ha : a.1 = 0 := by simpa [Complex.mul_im] using congrArg Complex.im hFirst
    have hb : b.1 = 0 := by simpa [Complex.mul_re] using (congrArg Complex.re hFirst).symm
    have ha' : a = (0, a.2) := Prod.ext ha rfl
    have hb' : b = (0, b.2) := Prod.ext hb rfl
    have hSecond := congrArg Prod.snd he'
    change D.complexStructure.tangentEndomorphism (stripBoundaryPoint side (q.1 : ℂ), g q)
      (L a).2 = (L b).2 at hSecond
    have haV : (L a).2 = B a.2 :=
      (congrArg (fun v : ℝ × F ↦ (L v).2) ha').trans (boundaryTrackGraph_vertical hg q a.2)
    have hbV : (L b).2 = B b.2 :=
      (congrArg (fun v : ℝ × F ↦ (L v).2) hb').trans (boundaryTrackGraph_vertical hg q b.2)
    rw [haV, hbV] at hSecond
    apply Prod.ext
    · change (L b).1 = 0
      rw [boundaryTrackGraph_first hg q b, hb, Complex.ofReal_zero]
    · exact hbV.trans (hB _ _ hSecond)
  refine hReal.isMaximalTotallyReal (A.injective.comp (LinearMap.range L.toLinearMap).subtype_injective) ?_
  have hL : Injective L := hEmb.isImmersion.mfderiv_injective (by simp) q
  simpa only [LinearMap.finrank_range_of_inj hL, finrank_tangentSpace] using hdim'

variable [I.Boundaryless] [IN.Boundaryless]

/-- The resulting chart flattens the true moving trace and intertwines the
actual source-dependent coefficients on its real locus. -/
theorem exists_boundaryTrack_adaptedChart
    (D : ContinuationData form) (side : Bool) (hω : form.IsNondegenerate)
    (g : ℝ × N → M) (hg : ContMDiff (ModelWithCorners.prod Ir IN) I ∞ g)
    (hEmb : Manifold.IsSmoothEmbedding (ModelWithCorners.prod Ir IN) IG ∞ (boundaryTrackGraph g))
    (hLag : ∀ s, hω.IsLagrangianEmbedding IN (fun n ↦ g (s, n)))
    (hdim : 2 * Module.finrank ℝ F = Module.finrank ℝ E)
    (y : ℂ × M) (hy : y ∈ range (boundaryTrackGraph g)) :
    ∃ ψ : PartialDiffeomorph IG 𝓘(ℝ, (ℝ × F) × (ℝ × F))
        (ℂ × M) ((ℝ × F) × (ℝ × F)) ∞,
      y ∈ ψ.source ∧ IsAdaptedChart (boundaryTrackComplex D side)
        (range (boundaryTrackGraph g)) ψ.toOpenPartialHomeomorph := by
  obtain ⟨x, hx⟩ := hy
  obtain ⟨ψ, _, _, _, _, hmem, _, had⟩ :=
    (boundaryTrackGraph_isTotallyReal D side hω g hg hEmb hLag hdim).exists_adaptedChart
      (by simp) (by simp) x
  let chart : PartialDiffeomorph IG 𝓘(ℝ, (ℝ × F) × (ℝ × F))
      (ℂ × M) ((ℝ × F) × (ℝ × F)) ∞ :=
    { ψ with contMDiffOn_toFun := had.contMDiffOn, contMDiffOn_invFun := had.contMDiffOn_symm }
  exact ⟨chart, hx ▸ hmem, had⟩

end JainFirst.Pairwise.NativeSelectedContinuationZeroCharts
