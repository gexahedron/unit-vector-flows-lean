module

public import JainFirst.LagrangianBoundaryChart
public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryChartData
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Small energy, boundary: adapted coordinates at a point of the Lagrangian

Adapted charts (McDuff–Salamon, *J-holomorphic curves*, 2nd ed., Exercise B.4.10; TauCeti's
`TauCeti.exists_adaptedChart`) for the fixed boundary structure `J₀` along a compact embedded
Lagrangian `i : N → M`, read as a *Euclidean* transition `S` from the model
`BoundaryCoordinates n` (an inner product space with the real plane `boundaryPlane n`) to the
extended chart coordinates at `i n₀` (`exists_adaptedTransition`):

* `S` and `S⁻¹` are smooth;
* near `i n₀` (on an open `O`), the points of the Lagrangian go to the real plane under
  `S⁻¹ ∘ extChartAt`;
* the structure `J₀`, read in the chart and pulled back by `S`, is the standard structure on the
  real plane, so it sends the real plane into its orthogonal complement
  (`JainFirst.inner_boundaryStandardComplex`).

This is the coordinate form of the Frauenfelder metric of McDuff–Salamon Lemma 4.3.4 used in the
proof of Lemma 4.3.1 (ii): the Lagrangian is linear (totally geodesic) and `J₀ T L ⟂ T L`.
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter Function Metric Module Set Topology TauCeti
open scoped ContDiff Manifold InnerProductSpace

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' (⊤ : ℕ∞) N]

/-- The linear identification of `F × F` with the Euclidean boundary model. -/
def boundaryModelEquiv (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] : (F × F) ≃L[ℝ] BoundaryCoordinates (finrank ℝ F) :=
  ((ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_euclideanSpace])).prodCongr
    (ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_euclideanSpace]))).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm


theorem boundaryModelEquiv_mem_boundaryPlane_iff (v : F × F) :
    boundaryModelEquiv F v ∈ boundaryPlane (finrank ℝ F) ↔ v.2 = 0 := by
  rw [mem_boundaryPlane]
  simp [boundaryModelEquiv]

theorem boundaryModelEquiv_standard (v : F × F) :
    boundaryModelEquiv F (-v.2, v.1) =
      boundaryStandardComplex (finrank ℝ F) (boundaryModelEquiv F v) := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (finrank ℝ F)))
    (EuclideanSpace ℝ (Fin (finrank ℝ F)))).injective
  simp [boundaryModelEquiv, boundaryStandardComplex_ofLp]

/-- **Adapted coordinates at a point of the Lagrangian, as a Euclidean transition.** For a tame
smooth structure `J₀` and a smooth Lagrangian embedding `i`, at every `n₀` there are a smooth open
partial homeomorphism `S : BoundaryCoordinates n ⇀ E` with smooth inverse and target inside the
extended chart target at `i n₀`, and an open neighbourhood `O` of `i n₀` inside the chart source
with chart image in the target of `S`, such that `S⁻¹ ∘ extChartAt` sends the points of the
Lagrangian in `O` to the real plane and `J₀`, read in the chart and pulled back by `S`, is the
standard structure on the real plane. -/
theorem exists_adaptedTransition {form : SmoothTwoForm I M} (hω : form.IsNondegenerate)
    {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : form.Tames J₀) {i : N → M}
    (hL : hω.IsLagrangianEmbedding I' i) (n₀ : N) :
    ∃ (S : OpenPartialHomeomorph (BoundaryCoordinates (finrank ℝ F)) E) (O : Set M),
      ContDiffOn ℝ (⊤ : ℕ∞) S S.source ∧ ContDiffOn ℝ (⊤ : ℕ∞) S.symm S.target ∧
      S.target ⊆ (extChartAt I (i n₀)).target ∧
      IsOpen O ∧ i n₀ ∈ O ∧ O ⊆ (extChartAt I (i n₀)).source ∧
      MapsTo (extChartAt I (i n₀)) O S.target ∧
      (∀ x ∈ O, x ∈ range i →
        S.symm (extChartAt I (i n₀) x) ∈ boundaryPlane (finrank ℝ F)) ∧
      (∀ v ∈ S.source, v ∈ boundaryPlane (finrank ℝ F) →
        S.pullbackEnd (J₀.inChart (i n₀)) v = boundaryStandardComplex (finrank ℝ F)) := by
  classical
  let : Nonempty N := ⟨n₀⟩
  have hTR : IsTotallyRealEmbedding I' I ∞ (J₀.toContMDiff ⊤).almostComplexStructureAt i :=
    hL.isTotallyRealEmbedding_of_tames fun x v hv ↦ by
      simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
        ContMDiffAlmostComplexStructure.almostComplexStructureAt_apply,
        SmoothAlmostComplexStructure.toContMDiff_apply] using
        (SmoothTwoForm.tames_iff.mp hJ₀) (i x) v hv
  set χ := extChartAt I (i n₀) with hχ_def
  set φ := extChartAt I' n₀ with hφ_def
  set γ := writtenInExtChartAt I' I n₀ i with hγ_def
  have hι : ContMDiff I' I ∞ i := hTR.isSmoothEmbedding.contMDiff
  obtain ⟨hU, hx₀U, hγ, hγΩ⟩ := isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt hι n₀
  have hιd : MDifferentiableAt I' I i n₀ := (hι n₀).mdifferentiableAt (by simp)
  have hJχ : ContDiffOn ℝ ∞ (J₀.inChart (i n₀)) χ.target := J₀.contDiffOn_inChart (i n₀)
  obtain ⟨e, he, he₀, heU, heΩ, hec, hesc⟩ := TauCeti.exists_adaptedChart (ℓ := ∞) hU
    (isOpen_extChartAt_target (i n₀)) hx₀U (by simp) (hγ.of_le (by simp)) hJχ hγΩ
    (J₀.inChart_inChart (i n₀) (hγΩ hx₀U))
    (hTR.isMaximalTotallyRealMap.fderiv_writtenInExtChartAt_injective hTR.two_mul_finrank hιd)
    (by simpa only [SmoothAlmostComplexStructure.toContMDiff_inChart] using
      hTR.isMaximalTotallyRealMap.isMaximalTotallyReal_range_fderiv_writtenInExtChartAt hιd)
  obtain ⟨O₀, hO₀, hn₀O₀, hO₀e⟩ :=
    hTR.isSmoothEmbedding.isEmbedding.isInducing.exists_isOpen_extChartAt_zero_mem e.open_source he₀
  set A := boundaryModelEquiv F with hA_def
  set S : OpenPartialHomeomorph (BoundaryCoordinates (finrank ℝ F)) E :=
    A.symm.toHomeomorph.toOpenPartialHomeomorph.trans e with hS_def
  have hScoe : ⇑S = e ∘ A.symm := rfl
  have hSscoe : ⇑S.symm = A ∘ e.symm := rfl
  have hSsrc : S.source = A.symm ⁻¹' e.source := by
    simp [hS_def]
  have hStgt : S.target = e.target := by
    simp [hS_def]
  set O := O₀ ∩ χ.source ∩ χ ⁻¹' e.target with hO_def
  have hO : IsOpen O := by
    have h := (continuousOn_extChartAt (I := I) (i n₀)).isOpen_inter_preimage
      (isOpen_extChartAt_source (i n₀)) e.open_target
    rw [hO_def, inter_assoc]
    exact hO₀.inter h
  have hγz : ∀ z, z ∈ φ.source → χ (i z) = γ (φ z) := fun z hz ↦ by
    simp only [hγ_def, writtenInExtChartAt, Function.comp_apply, hχ_def]
    rw [φ.left_inv hz]
  have he0 : ∀ q, e (q, 0) = γ q := fun q ↦ by rw [he, adaptedNormalExtension_zero]
  have hn₀ : i n₀ ∈ O := ⟨⟨hn₀O₀, mem_extChartAt_source _⟩, by
    rw [mem_preimage, hγz n₀ (mem_extChartAt_source n₀), ← he0]; exact e.map_source he₀⟩
  have hflat : ∀ x ∈ O, x ∈ range i → S.symm (χ x) ∈ boundaryPlane (finrank ℝ F) := by
    rintro x ⟨⟨hxO₀, -⟩, -⟩ ⟨z, rfl⟩
    obtain ⟨hzφ, hze⟩ := hO₀e z hxO₀
    rw [hSscoe, Function.comp_apply, hγz z hzφ, ← he0, e.left_inv hze,
      boundaryModelEquiv_mem_boundaryPlane_iff]
  have hstd : ∀ v ∈ S.source, v ∈ boundaryPlane (finrank ℝ F) →
      S.pullbackEnd (J₀.inChart (i n₀)) v = boundaryStandardComplex (finrank ℝ F) := by
    intro v hv hvL
    have hv' : A.symm v ∈ e.source := by rwa [hSsrc] at hv
    have hp'2 : (A.symm v).2 = 0 :=
      (boundaryModelEquiv_mem_boundaryPlane_iff (A.symm v)).1 (by
        rw [← hA_def, A.apply_symm_apply]; exact hvL)
    have hp'eq : A.symm v = ((A.symm v).1, 0) := Prod.ext rfl hp'2
    have hp'U : (A.symm v).1 ∈ _ := (heU hv').1
    have hγ1 : ContDiffAt ℝ 1 γ (A.symm v).1 :=
      (hγ.contDiffAt (hU.mem_nhds hp'U)).of_le (by simp)
    have hJc : ContinuousAt (J₀.inChart (i n₀)) (γ (A.symm v).1) :=
      hJχ.continuousOn.continuousAt ((isOpen_extChartAt_target _).mem_nhds (hγΩ hp'U))
    have hsq := J₀.inChart_inChart (i n₀) (hγΩ hp'U)
    have hγt : γ (A.symm v).1 ∈ e.target := by
      rw [← he0, ← hp'eq]; exact e.map_source hv'
    have hes : DifferentiableAt ℝ e.symm (γ (A.symm v).1) :=
      (hesc.contDiffAt (e.open_target.mem_nhds hγt)).differentiableAt (by simp)
    have hpb := e.pullbackEnd_of_coe_eq_adaptedNormalExtension he (hp'eq ▸ hv') hγ1 hJc hsq hes
    rw [← hp'eq] at hpb
    ext1 w
    rw [OpenPartialHomeomorph.pullbackEnd_apply, hSscoe, hScoe, A.comp_fderiv,
      A.symm.comp_right_fderiv]
    have h := DFunLike.congr_fun hpb (A.symm w)
    rw [OpenPartialHomeomorph.pullbackEnd_apply] at h
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe] at h ⊢
    rw [h]
    have hs := boundaryModelEquiv_standard (A.symm w)
    rw [← hA_def, A.apply_symm_apply] at hs
    simpa using hs
  refine ⟨S, O, ?_, ?_, ?_, hO, hn₀, fun x hx ↦ hx.1.2, fun x hx ↦ by rw [hStgt]; exact hx.2,
    hflat, hstd⟩
  · rw [hScoe, hSsrc]
    exact hec.comp A.symm.contDiff.contDiffOn fun v hv ↦ hv
  · rw [hSscoe, hStgt]
    exact A.contDiff.comp_contDiffOn hesc
  · rw [hStgt]; exact heΩ

end JainFirst.Unconditional.Extraction.SmallEnergy
