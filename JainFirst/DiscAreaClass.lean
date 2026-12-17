module

public import JainFirst.DiscAreaClassIntegral
public import JainFirst.RelativePrimitive
import all JainFirst.DiscAreaClassSource
import all JainFirst.RelativeArea
import all JainFirst.StripRelativeClassSmooth
import all TauCeti.Topology.Category.TopPair
import all TauCeti.AlgebraicTopology.Disk

/-!
# The area of a smooth disc is its relative symplectic area

For a smooth disc whose boundary lies on an embedded smooth submanifold on which a closed
two-form vanishes, its source integral equals the relative de Rham pairing with its integral
relative singular homology class. The proof uses the collared polar representative and the
smooth-to-singular comparison defining `relativeArea`. Neither holomorphicity nor compactness
is needed beyond the hypotheses required to define that comparison.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Filter HomologicalComplex Manifold MeasureTheory Metric Set
open TauCeti
open scoped ContDiff Manifold Simplicial

namespace JainFirst.DiscAreaComparison

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "Cₘ" K:max X:max => SSet.chainComplex (smoothSingularSubcomplex K X : SSet) Zₘ

variable {E H F H' M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {L : Set M} [ChartedSpace H' L] [SigmaCompactSpace L] [IsManifold I' ∞ L]

private def constantTriangle (p : M) : SmoothSimplex I M 2 :=
  SmoothSimplex.ofContMDiffOn (U := univ) (g := fun _ ↦ p) contMDiffOn_const univ_mem

private def constantChain (p : M) : (Cₘ I M).X 2 :=
  ((smoothSingularSubcomplex I M : SSet).ιChainComplex (R := Zₘ)
    (constantTriangle p)).hom 1

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M] in
private theorem inclusion_constantChain (p : M) :
    (PolygonClass.smoothChainInclusion (N := M) I).f 2 (constantChain p) =
      squareSimplexChain (ContinuousMap.const _ p) := by
  rw [constantChain, inclusion_ιChainComplex]
  congr 1
  ext z
  have h := SmoothSimplex.toContinuousMap_apply (constantTriangle (I := I) p)
    ((fullSimplexEquivStdSimplex 2).symm z)
  rw [Homeomorph.apply_symm_apply] at h
  rw [← h, constantTriangle, SmoothSimplex.toContinuousMap_ofContMDiffOn_apply]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private theorem integration_constantChain (form : SmoothTwoForm I M) (p : M) :
    integrationIntCochain form.val (constantChain p) = 0 := by
  rw [constantChain, integrationIntCochain_ιChainComplex, one_smul,
    constantTriangle, SmoothSimplex.integral_ofContMDiffOn]
  have hz (x : EuclideanSpace ℝ (Fin 2)) :
      mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (fun _ ↦ p) form.val x
        (fun i ↦ EuclideanSpace.single i 1) = 0 := by
    rw [mpullback_apply, mfderiv_const]
    exact (form.val p).map_zero
  simp only [hz, integral_zero]

private def discChain (u : Floer.Disc I L) : (Cₘ I M).X 2 :=
  squareSmoothChain isOpen_univ (subset_univ _) (contMDiff_disc_polar u).contMDiffOn +
    constantChain (u 0)

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
  [SigmaCompactSpace L] in
private theorem inclusion_discChain (u : Floer.Disc I L) :
    (PolygonClass.smoothChainInclusion (N := M) I).f 2 (discChain u) =
      (SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst u.pairMap)) Zₘ).f 2
        sourceChain := by
  let g : C(unitInterval × unitInterval, M) :=
    (TopPair.Hom.fst u.pairMap).hom.comp polarSource
  have hg (p : unitInterval × unitInterval) : g p = (u ∘ polarParam) (p.1, p.2) := by
    change u (diskComplexParameter (polarSource p)) = _
    rw [diskComplexParameter_polarSource]
    rfl
  erw [discChain, map_add,
    smoothChainInclusion_squareSmoothChain (I := I) (M := M) _ _ _ g hg,
    inclusion_constantChain, sourceChain, map_add, map_sub,
    chainComplexMap_squareSimplexChain, chainComplexMap_squareSimplexChain,
    chainComplexMap_squareSimplexChain]
  congr 1
  congr 1
  ext z
  change u 0 = u (diskComplexParameter sourceCentre)
  rw [sourceCentre, diskComplexParameter_diskPoint]

private def boundaryCurve (u : Floer.Disc I L) (t : ℝ) : L :=
  ⟨u (circleMap 0 1 (2 * Real.pi * t)), u.boundary (by simp)⟩

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ F] [SigmaCompactSpace L] [IsManifold I' ∞ L] in
private theorem contMDiff_boundaryCurve
    (hL : Manifold.IsSmoothEmbedding I' I ∞ (Subtype.val : L → M)) (u : Floer.Disc I L) :
    ContMDiff 𝓘(ℝ, ℝ) I' ∞ (boundaryCurve u) := by
  have hp : ContDiff ℝ ∞ (fun t : ℝ ↦ circleMap 0 1 (2 * Real.pi * t)) :=
    (contDiff_circleMap 0 1).comp (by fun_prop)
  have hm (t : ℝ) : circleMap 0 1 (2 * Real.pi * t) ∈ Floer.closedDisc := by simp
  have hu := u.smooth.comp_contMDiff hp.contMDiff hm
  exact (ContMDiff.iff_comp_isImmersion hL.isImmersion).mpr
    ⟨hu.continuous.subtype_mk _, hu⟩

private theorem discChain_boundary
    (hL : Manifold.IsSmoothEmbedding I' I ∞ (Subtype.val : L → M)) (u : Floer.Disc I L) :
    ∃ l : (Cₘ I' L).X 1,
      (Cₘ I M).d 2 1 (discChain u) =
        (SSet.chainComplexMap
          (smoothSingularSubcomplexMap (Subtype.val : L → M) hL.contMDiff) Zₘ).f 1 l := by
  let l : (Cₘ I' L).X 1 :=
    ((smoothSingularSubcomplex I' L : SSet).ιChainComplex (R := Zₘ)
      (intervalEdge isOpen_univ (subset_univ _)
        (contMDiff_boundaryCurve hL u).contMDiffOn)).hom 1
  refine ⟨l, ?_⟩
  apply (ModuleCat.mono_iff_injective
    ((PolygonClass.smoothChainInclusion (N := M) I).f 1)).mp inferInstance
  erw [← Hom.comm_apply, inclusion_discChain, Hom.comm_apply, d_sourceChain]
  have hn := smoothSingularChainHomotopyEquiv_hom_naturality Zₘ hL.contMDiff
  rw [smoothSingularChainHomotopyEquiv_hom,
    smoothSingularChainHomotopyEquiv_hom] at hn
  have hn' := ConcreteCategory.congr_hom (congrArg (fun f ↦ f.f 1) hn) l
  simp only [comp_f, ModuleCat.comp_apply] at hn'
  rw [← hn']
  rw [show (PolygonClass.smoothChainInclusion (N := L) I').f 1 l =
      squareSimplexChain
        ((TopPair.Hom.snd u.pairMap).hom.comp
          (sourceBoundaryLoop.toContinuousMap.comp (simplexWeight 1))) from
    smoothChainInclusion_intervalEdge _ _ _ _ (by
      intro z
      apply Subtype.ext
      change u (diskComplexParameter
        (TopCat.diskBoundaryInclusion 2 (sourceBoundaryLoop (simplexWeight 1 z)))) = _
      rw [diskComplexParameter_boundary_eq_circle]
      simp [sourceBoundaryLoop, Circle.expLoop_apply, circleMap, Circle.coe_exp, boundaryCurve,
        coe_simplexWeight])]
  erw [boundary_pathChain, chainComplexMap_squareSimplexChain,
    chainComplexMap_squareSimplexChain, chainComplexMap_squareSimplexChain]
  congr 1

/-- The source integral of a smooth disc equals its relative de Rham pairing whenever the
closed two-form vanishes on the embedded boundary submanifold. -/
theorem area_eq_relativeArea
    (hL : Manifold.IsSmoothEmbedding I' I ∞ (Subtype.val : L → M))
    (form : SmoothTwoForm I M) (hclosed : mextDeriv form.val = 0)
    (hvanish : mpullback I' I (Subtype.val : L → M) form.val = 0) (u : Floer.Disc I L) :
    u.area form = relativeArea hL.contMDiff Topology.IsEmbedding.subtypeVal
      form hclosed hvanish u.relClass := by
  let Q := smoothRelativePair hL.contMDiff Topology.IsEmbedding.subtypeVal
  let q := Q.chainComplexπ Zₘ
  obtain ⟨l, hl⟩ := discChain_boundary hL u
  have hq : (Q.chainComplex Zₘ).d 2 1 (q.f 2 (discChain u)) = 0 := by
    erw [Hom.comm_apply, hl]
    change (q.f 1) (((SSet.chainComplexMap Q.hom Zₘ).f 1) l) = 0
    erw [← ModuleCat.comp_apply, SSetPair.chainComplex_condition_f]
    rfl
  let w := (Q.chainComplex Zₘ).moduleCatCyclesMk (q.f 2 (discChain u)) 1 (by simp) hq
  have hw : (Q.chainComplex Zₘ).iCycles 2 w = q.f 2 (discChain u) :=
    iCycles_moduleCatCyclesMk ..
  obtain ⟨z, hz, hzclass⟩ := sourceChain_represents
  have hclass : (smoothRelativeHomologyIso hL.contMDiff
      Topology.IsEmbedding.subtypeVal).hom ((Q.chainComplex Zₘ).homologyπ 2 w) =
      u.relClass := by
    change homologyMap
      (SSetPair.chainComplexMap
        (smoothRelativeForgetful hL.contMDiff Topology.IsEmbedding.subtypeVal) Zₘ) 2
        ((Q.chainComplex Zₘ).homologyπ 2 w) = _
    rw [Floer.Disc.relClass, ← hzclass]
    change _ = homologyMap (TopPair.singularChainComplexMap u.pairMap Zₘ) 2
      (((diskBoundaryPair.{0} 2).singularChainComplex Zₘ).homologyπ 2 z)
    rw [moduleCat_homologyMap_homologyπ, moduleCat_homologyMap_homologyπ]
    congr 1
    apply moduleCat_iCycles_injective
    rw [moduleCat_iCycles_cyclesMap_apply, moduleCat_iCycles_cyclesMap_apply, hw, hz]
    have h₁ := SSetPair.chainComplexπ_naturality Zₘ
      (smoothRelativeForgetful hL.contMDiff Topology.IsEmbedding.subtypeVal)
    have h₂ := TopPair.singularChainComplexπ_pair_naturality u.pairMap Zₘ
    rw [← ModuleCat.comp_apply, ← comp_f, ← h₁, comp_f, ModuleCat.comp_apply]
    have hright : (smoothRelativeForgetful hL.contMDiff
        Topology.IsEmbedding.subtypeVal).right = (smoothSingularSubcomplex I M).ι := rfl
    rw [hright]
    erw [inclusion_discChain]
    exact ConcreteCategory.congr_hom (congrArg (fun f ↦ f.f 2) h₂) sourceChain
  rw [← hclass, relativeArea_apply_of_smooth_lift hL.contMDiff
    Topology.IsEmbedding.subtypeVal form hclosed hvanish w _ hw]
  rw [discChain, map_add, integrationIntCochain_squareSmoothChain,
    integration_constantChain, add_zero, integral_planeAreaDensity_disc_polar]

/-- A smooth disc with boundary on an embedded Lagrangian has area equal to the relative
symplectic pairing of its integral relative class. -/
theorem area_eq_relativeArea_of_isLagrangianEmbedding
    (form : SmoothTwoForm I M) (hω : form.IsSymplectic)
    (hL : hω.isNondegenerate.IsLagrangianEmbedding I' (Subtype.val : L → M))
    (u : Floer.Disc I L) :
    u.area form = relativeArea hL.isSmoothEmbedding.contMDiff
      Topology.IsEmbedding.subtypeVal form ((SmoothForm.isClosed_def _).mp hω.isClosed)
      (mpullback_eq_zero_of_isLagrangianEmbedding hω.isNondegenerate hL) u.relClass :=
  area_eq_relativeArea hL.isSmoothEmbedding form
    ((SmoothForm.isClosed_def _).mp hω.isClosed)
    (mpullback_eq_zero_of_isLagrangianEmbedding hω.isNondegenerate hL) u

end JainFirst.DiscAreaComparison
