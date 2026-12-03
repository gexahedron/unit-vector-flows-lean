module

public import JainFirst.Floer.RoundTrineDiscNativeResidual
import all JainFirst.Floer.RoundTrineDiscNativeResidual
public import JainFirst.Floer.RoundTrineDiscAmbientSlice
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import all JainFirst.Floer.RoundTrineDiscAmbientSlice
import all JainFirst.Floer.RoundTrineDiscAmbientCoordinates
import all JainFirst.Native.CompactDiscTrineRegularity

/-!
# Fredholm dimensions in the actual Euclidean native completion

Conjugacy of the literal raw Cartesian operator by the original
source and target coordinate transports preserves its precise index,
surjectivity, and the single marked evaluation on the sliced kernel.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev JainFirst.PaperFaithful.Pearl2
open scoped ENNReal NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 115000
set_option maxHeartbeats 3850000

local notation "V" => TrineComplexCoordinates
local notation "T" => RoundTrineAmbientModel
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

theorem roundTrineLpCoordinate_inverse {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : E ≃L[ℝ] F) (u : Lp E q μ) :
    j.symm.toContinuousLinearMap.compLpL q μ (j.toContinuousLinearMap.compLpL q μ u) = u := by
  apply Lp.ext
  filter_upwards [j.toContinuousLinearMap.coeFn_compLpL u,
    j.symm.toContinuousLinearMap.coeFn_compLpL (j.toContinuousLinearMap.compLpL q μ u)]
    with z hf hg
  rw [hg, hf]
  exact j.symm_apply_apply _

/-- The target readout is the actual bounded two-sided Lp coordinate change. -/
def roundTrineAmbientTargetEquiv : Lp V q μ ≃L[ℝ] Lp T q μ := by
  let L := roundTrineAmbientLinear
  let B := L.symm.toContinuousLinearMap.compLpL q μ
  let C := L.toContinuousLinearMap.compLpL q μ
  have hL : LeftInverse C B := by
    intro u
    simpa only [B, C, ContinuousLinearEquiv.symm_symm] using
      roundTrineLpCoordinate_inverse (q := q) L.symm u
  exact ContinuousLinearEquiv.equivOfInverse B C hL (roundTrineLpCoordinate_inverse (q := q) L)

theorem roundTrineAmbientTargetEquiv_apply (v : Lp V q μ) :
    roundTrineAmbientTargetEquiv v = roundTrineAmbientTargetL v := by
  unfold roundTrineAmbientTargetEquiv roundTrineAmbientTargetL
  rfl

/-- The native operator on its original Euclidean model is onto and has
Fredholm index five. -/
theorem roundTrineAmbientResidualL_regular (hq : 2 < q) (i : Fin 3) :
    (roundTrineAmbientResidualL (q := q) i).IsFredholm ∧
    (roundTrineAmbientResidualL (q := q) i).index = 5 ∧
    Surjective (roundTrineAmbientResidualL (q := q) i) := by
  let G := roundTrineDiscAmbientNativeEquiv (q := q) i
  let H : Lp V q μ ≃L[ℝ] Lp T q μ := roundTrineAmbientTargetEquiv
  let D := compactDiscResidualL (p := (q : ℝ≥0∞)) (roundTrineNativePlanes i)
  have he : roundTrineAmbientResidualL (q := q) i =
      H.toContinuousLinearMap.comp (D.comp G.toContinuousLinearMap) :=
    ContinuousLinearMap.ext (roundTrineAmbientResidualL_conjugated i)
  have hD : D.IsFredholm := compactTrineResidual_isFredholm hq (triangleFactorRotation i)
    (roundTrineNativePlanes i) (roundTrineNativePlanes_circle i)
  have hF := hD.comp G.isFredholm
  have hI : D.index = 5 := compactTrineResidual_index hq (triangleFactorRotation i)
    (roundTrineNativePlanes i) (roundTrineNativePlanes_circle i)
  have hG₀ : G.toContinuousLinearMap.index = 0 := by
    change G.toLinearEquiv.toLinearMap.index = 0
    exact LinearEquiv.index_eq_zero
  have hH₀ : H.toContinuousLinearMap.index = 0 := LinearMap.index_of_bijective H.bijective
  rw [he]
  refine ⟨H.isFredholm.comp hF, ?_, ?_⟩
  · calc
      _ = H.toContinuousLinearMap.index + (D.comp G.toContinuousLinearMap).index :=
        H.isFredholm.index_comp hF
      _ = H.toContinuousLinearMap.index + (D.index + G.toContinuousLinearMap.index) :=
        congrArg _ (hD.index_comp G.isFredholm)
      _ = 5 := by norm_num [hH₀, hG₀, hI]
  · exact H.surjective.comp
      ((compactTrineResidual_surjective hq (triangleFactorRotation i) (roundTrineNativePlanes i)
        (roundTrineNativePlanes_circle i)).comp G.surjective)

/-- The marked source slice is transported without changing any field slots. -/
def roundTrineDiscAmbientSliceEquiv (hq : 2 < q) (i : Fin 3) :
    (roundTrineDiscAmbientSlice hq i).ker ≃L[ℝ]
      (compactTrineSlice (triangleFactorRotation i) hq (roundTrineNativePlanes i)
        (roundTrineNativePlanes_circle i)).ker :=
  (roundTrineDiscAmbientNativeEquiv i).ofSubmodule'
    (compactTrineSlice (triangleFactorRotation i) hq (roundTrineNativePlanes i)
      (roundTrineNativePlanes_circle i)).ker

/-- The marked native Cartesian operator, on the actual normalized source. -/
def roundTrineDiscAmbientSlicedResidualL (hq : 2 < q) (i : Fin 3) :
    (roundTrineDiscAmbientSlice hq i).ker →L[ℝ] Lp T q μ :=
  (roundTrineAmbientResidualL i).comp (roundTrineDiscAmbientSlice hq i).ker.subtypeL

/-- The marked trace map, in the same split tangent-plane coordinates,
on the native sliced domain. -/
def roundTrineDiscAmbientSlicedEvaluation (hq : 2 < q) (i : Fin 3) :
    (roundTrineDiscAmbientSlice hq i).ker →L[ℝ] TrineSplitPlane :=
  (compactTrineSlicedEvaluation hq (triangleFactorRotation i) (roundTrineNativePlanes i)
    (roundTrineNativePlanes_circle i)).comp (roundTrineDiscAmbientSliceEquiv hq i).toContinuousLinearMap

private theorem roundTrine_fredholm_conjugated {U E F Y : Type}
    [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [IsTopologicalAddGroup U] [ContinuousSMul ℝ U] [T2Space U]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [T2Space Y]
    (G : U ≃L[ℝ] E) (H : F ≃L[ℝ] Y) (D : E →L[ℝ] F) (hD : D.IsFredholm) :
    (H.toContinuousLinearMap.comp (D.comp G.toContinuousLinearMap)).IsFredholm ∧
    (H.toContinuousLinearMap.comp (D.comp G.toContinuousLinearMap)).index = D.index := by
  refine ⟨H.isFredholm.comp (hD.comp G.isFredholm), ?_⟩
  have hG₀ : G.toContinuousLinearMap.index = 0 := LinearMap.index_of_bijective G.bijective
  have hH₀ : H.toContinuousLinearMap.index = 0 := LinearMap.index_of_bijective H.bijective
  calc
    _ = H.toContinuousLinearMap.index + (D.comp G.toContinuousLinearMap).index :=
      H.isFredholm.index_comp (hD.comp G.isFredholm)
    _ = H.toContinuousLinearMap.index + (D.index + G.toContinuousLinearMap.index) :=
      congrArg _ (hD.index_comp G.isFredholm)
    _ = D.index := by simp [hG₀, hH₀]

/-- The fixed physical marked source slice removes the two source
automorphism directions and retains a surjective marked evaluation
on the kernel of its surjective Cartesian Fredholm operator of index three. -/
theorem roundTrineDiscAmbientSliced_regular (hq : 2 < q) (i : Fin 3) :
    ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := (roundTrineDiscAmbientSlice hq i).ker)
      (F := Lp T q μ) (roundTrineDiscAmbientSlicedResidualL hq i) ∧
    Surjective (roundTrineDiscAmbientSlicedResidualL hq i) ∧
    (∀ a, ∃ x, roundTrineDiscAmbientSlicedResidualL hq i x = 0 ∧
      roundTrineDiscAmbientSlicedEvaluation hq i x = a) ∧
    ContinuousLinearMap.index (𝕜 := ℝ) (E := (roundTrineDiscAmbientSlice hq i).ker)
      (F := Lp T q μ) (roundTrineDiscAmbientSlicedResidualL hq i) = 3 := by
  let p := triangleFactorRotation i
  let Λ := roundTrineNativePlanes i
  let hΛ := roundTrineNativePlanes_circle i
  let X := (roundTrineDiscAmbientSlice hq i).ker
  let X' := (compactTrineSlice p hq Λ hΛ).ker
  let G : X ≃L[ℝ] X' := roundTrineDiscAmbientSliceEquiv hq i
  let H : Lp V q μ ≃L[ℝ] Lp T q μ := roundTrineAmbientTargetEquiv
  let D : X' →L[ℝ] Lp V q μ := compactTrineSlicedResidualL hq p Λ hΛ
  have he : roundTrineDiscAmbientSlicedResidualL hq i =
      H.toContinuousLinearMap.comp (D.comp G.toContinuousLinearMap) :=
    ContinuousLinearMap.ext fun x ↦ roundTrineAmbientResidualL_conjugated i x.val
  obtain ⟨hF, hS, hE⟩ := compactTrineSliced_singleEvaluation hq p Λ hΛ
  have hD := hF
  have hI := compactTrineSlicedResidual_index hq p Λ hΛ
  have Hreg := roundTrine_fredholm_conjugated
    (U := X) (E := X') (F := Lp V q μ) (Y := Lp T q μ) G H D hD
  rw [he]
  refine ⟨Hreg.1, H.surjective.comp (hS.comp G.surjective), ?_, ?_⟩
  · intro a
    obtain ⟨x, hx, ha⟩ := hE a
    refine ⟨G.symm x, ?_, ?_⟩
    · change H (D (G (G.symm x))) = 0
      rw [G.apply_symm_apply, show D x = 0 from hx, H.map_zero]
    · change compactTrineSlicedEvaluation hq p Λ hΛ (G (G.symm x)) = a
      rw [G.apply_symm_apply]
      exact ha
  · exact Hreg.2.trans hI

@[simp] theorem roundTrineAmbientResidualL_orbit_zero (hq : 2 < q) (i : Fin 3) (j : Fin 2) :
    roundTrineAmbientResidualL i (roundTrineDiscAmbientOrbit hq i j) = 0 := by
  let G := roundTrineDiscAmbientNativeEquiv (q := q) i
  rw [roundTrineAmbientResidualL_conjugated]
  change roundTrineAmbientTargetL
    (compactDiscResidualL (roundTrineNativePlanes i) (G (G.symm _))) = 0
  rw [G.apply_symm_apply, compactDiscResidualL_sourceOrbit, map_zero]

end JainFirst.NativeInterface.V2
