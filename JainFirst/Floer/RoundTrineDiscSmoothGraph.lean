module

public import JainFirst.Floer.RoundTrineDiscFiniteTube
public import JainFirst.Floer.MinimalDiscWeakSmoothness
import all JainFirst.DiscSobolevBoundaryChart
import all JainFirst.DiscSobolevTriangleChart
import all JainFirst.DiscLinearizationTrine
import all JainFirst.DiscLinearization
import all JainFirst.DiscSobolev
import TauCeti.Analysis.Normed.Operator.Splitting.Basic

/-!
# The exact round-trine nonlinear Sobolev chart is smooth

Use the specific moment-map flattening, not a chosen Sobolev-chart witness.
Its inverse chart is smooth in the complete weak graph norm. The inverse
identity is retained on the entire source of the chart, so it can be read
through the physical finite fibre inverse pointwise on the closed disc.
-/

public noncomputable section

open Complex Function Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3800000

local notation "V" => TrineComplexCoordinates

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The canonical actual weak graph of the normalized moving trine planes. -/
abbrev RoundTrineDiscWeakGraph (hq : 2 < q) (i : Fin 3) :=
  boundaryModel hq (triangleTangentPlanesOf (triangleFactorRotation i))

/-- The actual smooth Sobolev operator which flattens the trine boundary. -/
def roundTrineDiscFlattenedGraph (hq : 2 < q) (i : Fin 3) (x : DiscW1p V q) : DiscW1p V q :=
  discCompose hq (roundTrineDiscFlattening i) ((contDiff_roundTrineDiscFlattening i).of_le (by simp))
    (x - (triangleBoundaryDisc hq i).val)

theorem contDiff_roundTrineDiscFlattenedGraph (hq : 2 < q) (i : Fin 3) :
    ContDiff ℝ ∞ (roundTrineDiscFlattenedGraph hq i) :=
  (contDiff_discCompose_infty hq _ (contDiff_roundTrineDiscFlattening i)).comp
    (contDiff_id.sub contDiff_const)

theorem representativeL_roundTrineDiscFlattenedGraph (hq : 2 < q) (i : Fin 3)
    (x : DiscW1p V q) (z : closedBall (0 : ℂ) 1) :
    representativeL hq (roundTrineDiscFlattenedGraph hq i x) z =
      roundTrineDiscFlattening i (z, representativeL hq x z - triangleDiscCoordinates i z) := by
  rw [roundTrineDiscFlattenedGraph, representativeL_discCompose, map_sub, ContinuousMap.sub_apply]
  change roundTrineDiscFlattening i (z, representativeL hq x z -
    representativeL hq (triangleDiscSobolev i) z) = _
  rw [representativeL_triangleDiscSobolev]

theorem roundTrineDiscFlattenedGraph_mem_iff (hq : 2 < q) (i : Fin 3) (x : DiscW1p V q) :
    roundTrineDiscFlattenedGraph hq i x ∈ RoundTrineDiscWeakGraph hq i ↔
      x ∈ boundaryMapSet hq (triangleChartLagrangian i) := by
  rw [mem_boundarySubmodule]
  change (∀ w : Circle, representativeL hq (roundTrineDiscFlattenedGraph hq i x) (circleInclusion w) ∈
    triangleTangentPlanesOf (triangleFactorRotation i) w) ↔ _
  apply forall_congr'
  intro w
  rw [representativeL_roundTrineDiscFlattenedGraph, ← triangleChartTangent_boundary]
  change (fderiv ℝ (triangleChartMoment i) (triangleDiscCoordinates i w))
      (roundTrineDiscFlattening i (w, representativeL hq x (circleInclusion w) - triangleDiscCoordinates i w)) = 0 ↔
    triangleChartMoment i (representativeL hq x (circleInclusion w)) = 0
  rw [roundTrineDiscFlattening_boundary, add_sub_cancel]

/-- The actual nonlinear graph chart of the original curved trine boundary,
with its precise smoothness, normalization and flattening identity. -/
theorem exists_roundTrineDiscSmoothBoundaryChart (hq : 2 < q) (i : Fin 3) :
    ∃ (e : OpenPartialHomeomorph (RoundTrineDiscWeakGraph hq i)
      (boundaryMapSet hq (triangleChartLagrangian i))),
      0 ∈ e.source ∧ e 0 = triangleBoundaryDisc hq i ∧
      ContDiffOn ℝ ∞ (fun ξ ↦ (e ξ).val) e.source ∧
      HasFDerivAt (fun ξ ↦ (e ξ).val) (RoundTrineDiscWeakGraph hq i).subtypeL 0 ∧
      ∀ ξ ∈ e.source, roundTrineDiscFlattenedGraph hq i (e ξ).val = ξ.val := by
  let W : Type := DiscW1p V q
  let X := RoundTrineDiscWeakGraph hq i
  let a := triangleBoundaryDisc hq i
  let g := roundTrineDiscFlattening i
  let hg : ContDiff ℝ 2 g := (contDiff_roundTrineDiscFlattening i).of_le (by simp)
  let F : W → W := roundTrineDiscFlattenedGraph hq i
  have hC : ContDiff ℝ ∞ F := contDiff_roundTrineDiscFlattenedGraph hq i
  have hF : F a.val = 0 := by
    change discCompose hq g hg (a.val - a.val) = 0
    rw [sub_self]
    exact discCompose_zero hq g hg (fun z _ ↦ roundTrineDiscFlattening_zero i z)
  have hD : HasFDerivAt F (ContinuousLinearMap.id ℝ W) a.val := by
    have hN : HasFDerivAt (discCompose hq g hg) (ContinuousLinearMap.id ℝ W)
        ((fun u : W ↦ u - a.val) a.val) := by
      simpa only [sub_self] using hasFDerivAt_discCompose_zero hq g hg
        (fun z _ ↦ hasFDerivAt_roundTrineDiscFlattening_vertical_zero i z)
    have hsub : HasFDerivAt (fun u : W ↦ u - a.val) (ContinuousLinearMap.id ℝ W) a.val := by
      simpa only [id_eq] using (hasFDerivAt_id (𝕜 := ℝ) a.val).sub_const a.val
    change HasFDerivAt (fun u : W ↦ discCompose hq g hg (u - a.val)) (ContinuousLinearMap.id ℝ W) a.val
    have h := hN.comp (f := fun u : W ↦ u - a.val) a.val hsub
    change HasFDerivAt (fun u : W ↦ discCompose hq g hg (u - a.val))
      ((ContinuousLinearMap.id ℝ W).comp (ContinuousLinearMap.id ℝ W)) a.val at h
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  let hs := hC.contDiffAt.hasStrictFDerivAt hD (by simp)
  let e₀ := hs.toOpenPartialHomeomorph (f' := ContinuousLinearEquiv.refl ℝ W) F
  have he₀ : (e₀ : W → W) = F := hs.toOpenPartialHomeomorph_coe
  have hSrc : a.val ∈ e₀.source :=
    hs.mem_toOpenPartialHomeomorph_source (f' := ContinuousLinearEquiv.refl ℝ W)
  let U : Set W := {x | (fderiv ℝ F x).IsInvertible}
  have hU : IsOpen U := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (hC.continuous_fderiv (by simp))
  have hU₀ : a.val ∈ U := by
    change (fderiv ℝ F a.val).IsInvertible
    rw [hD.fderiv]
    exact ⟨ContinuousLinearEquiv.refl ℝ W, rfl⟩
  let k := e₀.restrOpen U hU
  have hk : (k : W → W) = F := he₀
  have hk₀ : a.val ∈ k.source := ⟨hSrc, hU₀⟩
  have hT : (0 : W) ∈ k.target := by
    have ht := k.map_source hk₀
    rwa [hk, hF] at ht
  have hkInv : k.symm 0 = a.val := by
    have h := k.left_inv hk₀
    rwa [hk, hF] at h
  have hkSmooth : ContDiffOn ℝ ∞ k.symm k.target := by
    intro x hx
    have hinv : (fderiv ℝ F (k.symm x)).IsInvertible := (k.map_target hx).2
    obtain ⟨D, hDeq⟩ := hinv
    have hK : HasFDerivAt k D.toContinuousLinearMap (k.symm x) := by
      rw [hk, hDeq]
      exact (hC.differentiable (by simp) _).hasFDerivAt
    have hK' : ContDiffAt ℝ ∞ k (k.symm x) := by
      rw [hk]
      exact hC.contDiffAt
    exact (k.contDiffAt_symm (f₀' := D) hx hK hK').contDiffWithinAt
  have hZ : ∀ x ∈ k.symm.source, x ∈ (X : Set W) ↔ k.symm x ∈ boundaryMapSet hq (triangleChartLagrangian i) := by
    intro x hx
    have hEq : F (k.symm x) = x := by
      have hh := k.right_inv hx
      rwa [hk] at hh
    have h := roundTrineDiscFlattenedGraph_mem_iff hq i (k.symm x)
    change F (k.symm x) ∈ (X : Set W) ↔ k.symm x ∈ boundaryMapSet hq (triangleChartLagrangian i) at h
    rwa [hEq] at h
  let e := restrictBoundary k.symm (X : Set W) (boundaryMapSet hq (triangleChartLagrangian i)) 0 a hZ
  have he : ∀ (x : X), x ∈ e.source → (e x).val = k.symm x.val :=
    fun x hx ↦ restrictBoundary_apply _ _ _ _ _ _ x hx
  have e₀mem : (0 : X) ∈ e.source := hT
  have hId : HasFDerivAt e₀.symm (ContinuousLinearMap.id ℝ W) 0 := by
    have h := (hs.to_localInverse (f' := ContinuousLinearEquiv.refl ℝ W)).hasFDerivAt
    change HasFDerivAt e₀.symm (ContinuousLinearMap.id ℝ W) (F a.val) at h
    rwa [hF] at h
  refine ⟨e, e₀mem, Subtype.ext ((he 0 e₀mem).trans hkInv), ?_, ?_, ?_⟩
  · have hs' : ContDiffOn ℝ ∞ (fun x : X ↦ k.symm x.val) e.source :=
      hkSmooth.comp X.subtypeL.contDiff.contDiffOn (fun _ hx ↦ hx)
    exact hs'.congr (fun x hx ↦ he x hx)
  · have hComp : HasFDerivAt (fun x : X ↦ k.symm x.val) X.subtypeL 0 := by
      change HasFDerivAt (fun x : X ↦ e₀.symm x.val) X.subtypeL 0
      have hSub : HasFDerivAt (fun x : X ↦ x.val) X.subtypeL 0 := X.subtypeL.hasFDerivAt
      have h' := hId.comp 0 hSub
      change HasFDerivAt (fun x : X ↦ e₀.symm x.val)
        ((ContinuousLinearMap.id ℝ W).comp X.subtypeL) 0 at h'
      rw [ContinuousLinearMap.id_comp] at h'
      exact h'
    apply hComp.congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds e₀mem] with x hx
    exact he x hx
  · intro x hx
    change F (e x).val = x.val
    rw [he x hx, ← hk]
    exact k.right_inv hx

end JainFirst.PaperFaithful.Pearl2
