module

public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructureFamily
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructureFamily
public import JainFirst.Floer.Strip
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CayleyPath
import all TauCeti.Geometry.Manifold.VectorBundle.Hom
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# A jointly smooth native relative family from compatible Cayley fields

The literal native Hamiltonian is shared across parameters. Reference
complex structures are restored wherever the coefficient vanishes.
-/

public noncomputable section

open Bundle Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.Floer JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (σ : SmoothTwoForm I M) (hσ : σ.IsNondegenerate) (J : SmoothAlmostComplexStructure I M)
  (hJ : ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x))

@[instance_reducible]
private def cayleyTangentNorm (x : M) : NormedAddCommGroup (TangentSpace I x) := by
  let N : NormedAddCommGroup E := inferInstance
  exact { toNorm := N.toNorm
          toAddCommGroup := inferInstanceAs (AddCommGroup (TangentSpace I x))
          toMetricSpace := N.toMetricSpace.replaceTopology (by rfl)
          dist_eq := N.dist_eq }

local notation "EndAt" x:max => (TangentSpace I x →L[ℝ] TangentSpace I x)
local notation "End" => (E →L[ℝ] E)
local notation "FormAt" x:max => (hσ.symplecticFormAt x)
local notation "JAt" x:max => (J.almostComplexStructureAt x)

private def nativeCayleyPoint (x : M) (C : EndAt x)
    (hC : C.toLinearMap ∈ (FormAt x).compatibleCayleyBall (JAt x)) :
    {K : AlmostComplexStructure (TangentSpace I x) // (FormAt x).Compatible K} :=
  (hJ x).compatibleCayleyEquiv.symm ⟨C.toLinearMap, hC⟩

private theorem nativeCayleyPoint_toContinuousLinearMap (x : M) (C : EndAt x)
    (hC : C.toLinearMap ∈ (FormAt x).compatibleCayleyBall (JAt x)) :
    LinearMap.toContinuousLinearMap (nativeCayleyPoint σ hσ J hJ x C hC).val.toLinearMap =
      (J.toEndomorphism x) * (1 + C) * Ring.inverse (1 - C) := by
  let _ : NormedAddCommGroup (TangentSpace I x) := cayleyTangentNorm x
  let _ : NormedSpace ℝ (TangentSpace I x) := inferInstanceAs (NormedSpace ℝ E)
  let _ : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have he : LinearMap.toContinuousLinearMap (JAt x).toLinearMap = J.toEndomorphism x := by
    rw [LinearMap.toContinuousLinearMap_eq_iff_eq_toLinearMap,
      SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
  rw [nativeCayleyPoint, (hJ x).compatibleCayleyEquiv_symm_apply_toContinuousLinearMap C hC, he]

section Along

variable {K HK N : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [TopologicalSpace HK] {IN : ModelWithCorners ℝ K HK}
  [TopologicalSpace N] [ChartedSpace HK N]

private theorem contMDiff_nativeCayleyPoint_along
    {x : N → M} (hx : ContMDiff IN I ∞ x)
    (C : ∀ q : N, TangentSpace I (x q) →L[ℝ] TangentSpace I (x q))
    (hC : ∀ q : N, (C q).toLinearMap ∈
      (hσ.symplecticFormAt (x q)).compatibleCayleyBall (J.almostComplexStructureAt (x q)))
    (hCs : ContMDiff IN (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : N ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) (x q) (C q))) :
    ContMDiff IN (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : N ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) (x q)
        (LinearMap.toContinuousLinearMap (nativeCayleyPoint σ hσ J hJ (x q) (C q) (hC q)).val.toLinearMap)) := by
  intro q₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨hx.contMDiffAt, ?_⟩
  let e := trivializationAt E (TangentSpace I) (x q₀)
  let coord (q : N) (A : EndAt (x q)) : End :=
    ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
      (x q₀) (x q) (x q₀) (x q) A
  have hEq (q : N) (hq : x q ∈ e.baseSet) (A : EndAt (x q)) :
      coord q A = (e.continuousLinearEquivAt ℝ (x q) hq).conjContinuousAlgEquiv A :=
    ContinuousLinearMap.inCoordinates_eq_conjContinuousAlgEquiv hq A
  have hJc : ContMDiffAt IN 𝓘(ℝ, End) ∞ (fun q ↦ coord q (J.toEndomorphism (x q))) q₀ :=
    ((contMDiffAt_hom_bundle _).1 ((J.toEndomorphism.contMDiff.comp hx) q₀)).2
  have hCc : ContMDiffAt IN 𝓘(ℝ, End) ∞ (fun q ↦ coord q (C q)) q₀ :=
    ((contMDiffAt_hom_bundle _).1 (hCs q₀)).2
  have hBase : x q₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) (x q₀)
  have hU (q : N) : IsUnit (1 - C q) := by
    let _ : NormedAddCommGroup (TangentSpace I (x q)) := cayleyTangentNorm (x q)
    let _ : NormedSpace ℝ (TangentSpace I (x q)) := inferInstanceAs (NormedSpace ℝ E)
    let _ : FiniteDimensional ℝ (TangentSpace I (x q)) := inferInstanceAs (FiniteDimensional ℝ E)
    exact SymplecticForm.isUnit_one_sub_of_toLinearMap_mem_cayleyBall
      (SymplecticForm.compatibleCayleyBall_subset_cayleyBall (hC q))
  have hU₀ : IsUnit (1 - coord q₀ (C q₀)) := by
    let R := (e.continuousLinearEquivAt ℝ (x q₀) hBase).conjContinuousAlgEquiv
    rw [hEq q₀ hBase]
    change IsUnit (1 - R (C q₀))
    rw [← map_one R, ← map_sub]
    exact (hU q₀).map R
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine (SymplecticForm.contMDiffAt_mul_one_add_ringInverse hJc hCc hU₀).congr_of_eventuallyEq ?_
  filter_upwards [hx.continuous.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hBase)] with q hq
  change coord q (LinearMap.toContinuousLinearMap
    (nativeCayleyPoint σ hσ J hJ (x q) (C q) (hC q)).val.toLinearMap) = _
  rw [nativeCayleyPoint_toContinuousLinearMap, hEq q hq, map_mul, map_mul, map_add, map_one,
    map_ringInverse, map_sub, map_one, ← hEq q hq, ← hEq q hq]

end Along

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]


include hJ in
/-- Exact compatible realization in the native strip data type, with
joint smoothness and literal recovery of all frozen target-time values. -/
theorem exists_nativeCompatibleCayleyStripFamily
    (base : StripData (I := I) (M := M) σ)
    (C : ∀ q : Λ × (ℝ × M), EndAt q.2.2)
    (hC : ∀ q : Λ × (ℝ × M), (C q).toLinearMap ∈ (FormAt q.2.2).compatibleCayleyBall (JAt q.2.2))
    (hSmooth : ContMDiff (ModelWithCorners.prod 𝓘(ℝ, Λ) (ModelWithCorners.prod (𝓘(ℝ)) I))
      (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) q.2.2 (C q))) :
    ∃ pair : Λ → StripData (I := I) (M := M) σ,
      (∀ param, (pair param).hamiltonian = base.hamiltonian) ∧
      JointStripComplexSmooth (fun param ↦ (pair param).complexStructure) ∧
      (∀ q : Λ × (ℝ × M), (pair q.1).complexStructure.tangentEndomorphism q.2 =
        J.toEndomorphism q.2.2 * (1 + C q) * Ring.inverse (1 - C q)) ∧
      ∀ q : Λ × (ℝ × M), C q = 0 →
        (pair q.1).complexStructure.tangentEndomorphism q.2 = J.toEndomorphism q.2.2 := by
  let F (q : Λ × (ℝ × M)) : EndAt q.2.2 :=
    LinearMap.toContinuousLinearMap (nativeCayleyPoint σ hσ J hJ q.2.2 (C q) (hC q)).val.toLinearMap
  have hF : ContMDiff (ModelWithCorners.prod 𝓘(ℝ, Λ) (ModelWithCorners.prod (𝓘(ℝ)) I))
      (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) q.2.2 (F q)) :=
    contMDiff_nativeCayleyPoint_along σ hσ J hJ (contMDiff_snd.comp contMDiff_snd) C hC hSmooth
  let structureAt (param : Λ) : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ) ℝ ⊤ :=
    ContMDiffAlmostComplexStructureFamily.ofContMDiff (fun q : ℝ × M ↦ F (param, q))
      (hF.comp (contMDiff_const.prodMk contMDiff_id))
      (fun q v ↦ (nativeCayleyPoint σ hσ J hJ q.2 (C (param, q)) (hC (param, q))).val.apply_apply v)
  let pair (param : Λ) : StripData (I := I) (M := M) σ :=
    { hamiltonian := base.hamiltonian
      complexStructure := structureAt param
      tame := by
        intro t x v hv
        have h := (nativeCayleyPoint σ hσ J hJ x (C (param, t, x)) (hC (param, t, x))).property.tames v hv
        simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, structureAt,
          ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
          ContMDiffAlmostComplexStructureFamily.ofContMDiff_toEndomorphism_apply, F,
          LinearMap.coe_toContinuousLinearMap'] using h
      invariant := by
        intro t x v w
        have h := (nativeCayleyPoint σ hσ J hJ x (C (param, t, x)) (hC (param, t, x))).property.invariant_apply v w
        simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, structureAt,
          ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
          ContMDiffAlmostComplexStructureFamily.ofContMDiff_toEndomorphism_apply, F,
          LinearMap.coe_toContinuousLinearMap'] using h }
  have hEq (q : Λ × (ℝ × M)) : (pair q.1).complexStructure.tangentEndomorphism q.2 =
      J.toEndomorphism q.2.2 * (1 + C q) * Ring.inverse (1 - C q) :=
    nativeCayleyPoint_toContinuousLinearMap σ hσ J hJ q.2.2 (C q) (hC q)
  exact ⟨pair, fun _ ↦ rfl, by exact hF, hEq, fun q hq ↦ by rw [hEq, hq]; simp⟩

end JainFirst.Native.Slice.Block.F3
