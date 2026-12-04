module

public import JainFirst.Pairwise.CobordismFixedBoundaryCompactCayleyFamily
import all JainFirst.Native.NativeCompatibleCayleyFamily
import all JainFirst.Native.CompatibleCayleyTangentCoordinates
import all TauCeti.Geometry.Manifold.VectorBundle.Hom
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! A time-dependent original native strip datum has its own smooth
Cayley base field relative to the compatible time-zero slice. -/

public noncomputable section

open Bundle Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 140000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)

local notation "Time" => ℝ × M
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I
local notation "End" => E →L[ℝ] E
local notation "EndAt" x:max => TangentSpace I x →L[ℝ] TangentSpace I x

omit [FiniteDimensional ℝ E] in
private theorem fixedBoundary_compatibleAt (A : StripData σ) (q : Time) :
    (hσ.symplecticFormAt q.2).Compatible (A.complexStructure.almostComplexStructureAt q) := by
  let ω₀ : SymplecticForm E := show SymplecticForm E from hσ.symplecticFormAt q.2
  have hω (v w : E) : ω₀ v w = (σ.eval₂ q.2 v w : ℝ) :=
    hσ.symplecticFormAt_apply q.2 v w
  let Jq : AlmostComplexStructure E := show AlmostComplexStructure E from
    A.complexStructure.almostComplexStructureAt q
  have hread (v : E) : Jq v = (A.complexStructure.tangentEndomorphism q v : E) := rfl
  change ω₀.Compatible Jq
  apply SymplecticForm.Compatible.of_tames
  · apply (ω₀.invariant_iff Jq).2
    intro v w
    simpa only [hω, hread] using A.invariant q.1 q.2 v w
  · intro v hv
    simpa only [hω, hread] using A.tame q.1 q.2 v hv

/-- The actual smooth reference is the time-zero slice of the same datum.
At every time and target point the retained coefficient lies in the valid
compatible Cayley chart and reconstructs the original endomorphism. -/
theorem exists_nativeCayleyBaseField_of_stripData (A : StripData σ) :
    let J := A.complexStructure.freezeSmooth 0
    (∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)) ∧
    ∃ C : ∀ q : Time, EndAt q.2,
      (∀ q, (C q).toLinearMap ∈
        (hσ.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2)) ∧
      ContMDiff Iₜ (I.prod 𝓘(ℝ, End)) ∞
        (fun q : Time ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) q.2 (C q)) ∧
      ∀ q : Time, A.complexStructure.tangentEndomorphism q =
        compatibleCayleyFormula (show End from J.toEndomorphism q.2) (C q) := by
  let J := A.complexStructure.freezeSmooth 0
  have hJ (x : M) : (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x) := by
    have he : (show AlmostComplexStructure E from J.almostComplexStructureAt x) =
        (show AlmostComplexStructure E from A.complexStructure.almostComplexStructureAt (0,x)) := by
      apply AlmostComplexStructure.toLinearMap_injective
      rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
        ContMDiffAlmostComplexStructureFamily.almostComplexStructureAt_toLinearMap]
      change ((A.complexStructure.freezeSmooth 0).toEndomorphism x).toLinearMap = _
      rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
        ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    change (show SymplecticForm E from hσ.symplecticFormAt x).Compatible
      (show AlmostComplexStructure E from J.almostComplexStructureAt x)
    rw [he]
    exact fixedBoundary_compatibleAt hσ A (0,x)
  let R (q : Time) : EndAt q.2 := J.toEndomorphism q.2
  let B (q : Time) : EndAt q.2 := A.complexStructure.tangentEndomorphism q
  let C (q : Time) : EndAt q.2 := cayleyFormula (R q) (B q)
  have hR (q : Time) : (R q).toLinearMap = (J.almostComplexStructureAt q.2).toLinearMap :=
    (SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap J q.2).symm
  have hB (q : Time) : (B q).toLinearMap = (A.complexStructure.almostComplexStructureAt q).toLinearMap :=
    (ContMDiffAlmostComplexStructureFamily.almostComplexStructureAt_toLinearMap A.complexStructure q).symm
  let J₀ (q : Time) : AlmostComplexStructure E := J.almostComplexStructureAt q.2
  let J₁ (q : Time) : AlmostComplexStructure E := A.complexStructure.almostComplexStructureAt q
  have hCoeff (q : Time) : (show End from C q) =
      LinearMap.toContinuousLinearMap ((J₀ q).cayley (J₁ q)) :=
    ((J₀ q).toContinuousLinearMap_cayley (J₁ q) (hR q) (hB q)).symm
  have hCoeffLinear (q : Time) :
      (show End from C q).toLinearMap = (J₀ q).cayley (J₁ q) := by
    exact (LinearMap.toContinuousLinearMap_eq_iff_eq_toLinearMap _ _).1 (hCoeff q).symm |>.symm
  have hBall (q : Time) : (C q).toLinearMap ∈
      (hσ.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2) := by
    change (show End from C q).toLinearMap ∈
      (show SymplecticForm E from hσ.symplecticFormAt q.2).compatibleCayleyBall (J₀ q)
    rw [hCoeffLinear]
    have hj₀ : (show SymplecticForm E from hσ.symplecticFormAt q.2).Compatible (J₀ q) := hJ q.2
    have hj₁ : (show SymplecticForm E from hσ.symplecticFormAt q.2).Compatible (J₁ q) :=
      fixedBoundary_compatibleAt hσ A q
    have ht := (hj₀.compatibleCayleyEquiv ⟨J₁ q,hj₁⟩).property
    rw [SymplecticForm.Compatible.compatibleCayleyEquiv_apply_coe] at ht
    exact ht
  have hU (q : Time) : IsUnit (1 - R q * B q) := by
    let _ : NormedAddCommGroup (TangentSpace I q.2) := cayleyTangentNorm q.2
    let _ : NormedSpace ℝ (TangentSpace I q.2) := inferInstanceAs (NormedSpace ℝ E)
    let _ : FiniteDimensional ℝ (TangentSpace I q.2) := inferInstanceAs (FiniteDimensional ℝ E)
    exact (hJ q.2).tames.isUnit_one_sub_mul_of_toLinearMap
      (fixedBoundary_compatibleAt hσ A q).tames (hR q) (hB q)
  refine ⟨hJ,C,hBall,?_,?_⟩
  · intro q₀
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiff_snd.contMDiffAt,?_⟩
    let e := trivializationAt E (TangentSpace I) q₀.2
    let coord (q : Time) (Y : EndAt q.2) : End :=
      ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) q₀.2 q.2 q₀.2 q.2 Y
    have hc (q : Time) (hq : q.2 ∈ e.baseSet) (Y : EndAt q.2) :
        coord q Y = (e.continuousLinearEquivAt ℝ q.2 hq).conjContinuousAlgEquiv Y :=
      ContinuousLinearMap.inCoordinates_eq_conjContinuousAlgEquiv hq Y
    have hRc : ContMDiffAt Iₜ 𝓘(ℝ, End) ∞ (fun q ↦ coord q (R q)) q₀ :=
      ((contMDiffAt_hom_bundle _).1 ((J.toEndomorphism.contMDiff.comp contMDiff_snd) q₀)).2
    have hBc : ContMDiffAt Iₜ 𝓘(ℝ, End) ∞ (fun q ↦ coord q (B q)) q₀ :=
      ((contMDiffAt_hom_bundle _).1 (A.complexStructure.contMDiff_tangentEndomorphism q₀)).2
    have hBase : q₀.2 ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) q₀.2
    have hU₀ : IsUnit (1 - coord q₀ (R q₀) * coord q₀ (B q₀)) := by
      let S := (e.continuousLinearEquivAt ℝ q₀.2 hBase).conjContinuousAlgEquiv
      rw [hc q₀ hBase, hc q₀ hBase]
      change IsUnit (1 - S (R q₀) * S (B q₀))
      rw [← map_mul S, ← map_one S, ← map_sub S]
      exact (hU q₀).map S
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    refine (SymplecticForm.contMDiffAt_cayleyFormula_of_isUnit hRc hBc hU₀).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hBase)] with q hq
    change coord q (C q) = cayleyFormula (coord q (R q)) (coord q (B q))
    simp only [C, hc q hq, cayleyFormula_def, map_neg, map_mul, map_add, map_one,
      map_ringInverse, map_sub]
  · intro q
    let ω₀ : SymplecticForm E := hσ.symplecticFormAt q.2
    have hj₀ : ω₀.Compatible (J₀ q) := hJ q.2
    have hj₁ : ω₀.Compatible (J₁ q) := fixedBoundary_compatibleAt hσ A q
    let e := hj₀.compatibleCayleyEquiv
    have hb : (show End from C q).toLinearMap ∈ ω₀.compatibleCayleyBall (J₀ q) := hBall q
    have he : (⟨(show End from C q).toLinearMap,hb⟩ : ω₀.compatibleCayleyBall (J₀ q)) =
        e ⟨J₁ q,hj₁⟩ := by
      apply Subtype.ext
      change (show End from C q).toLinearMap = (hj₀.compatibleCayleyEquiv ⟨J₁ q,hj₁⟩ : Module.End ℝ E)
      rw [SymplecticForm.Compatible.compatibleCayleyEquiv_apply_coe]
      exact hCoeffLinear q
    have hinv := hj₀.compatibleCayleyEquiv_symm_apply_toContinuousLinearMap
      (show End from C q) hb
    change LinearMap.toContinuousLinearMap (e.symm ⟨(show End from C q).toLinearMap,hb⟩).val.toLinearMap = _ at hinv
    rw [he,e.symm_apply_apply] at hinv
    change LinearMap.toContinuousLinearMap (J₁ q).toLinearMap = _ at hinv
    have H₀ : LinearMap.toContinuousLinearMap (J₀ q).toLinearMap = (show End from R q) := by
      rw [LinearMap.toContinuousLinearMap_eq_iff_eq_toLinearMap]
      exact (hR q).symm
    have H₁ : LinearMap.toContinuousLinearMap (J₁ q).toLinearMap = (show End from B q) := by
      rw [LinearMap.toContinuousLinearMap_eq_iff_eq_toLinearMap]
      exact (hB q).symm
    rw [H₀,H₁] at hinv
    exact hinv

end JainFirst.Native.Slice.Block.F3
