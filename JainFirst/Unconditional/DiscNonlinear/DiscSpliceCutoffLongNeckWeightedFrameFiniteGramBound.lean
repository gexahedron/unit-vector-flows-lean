module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckNativeTraceOperator
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Quantitative bound for the *postcomposed fixed finite nodal lift*
on its actual Gram feature window. The two factors are the original
Gram read and native infinitesimal rotation of the fixed axes. This is
not a new smoothness theorem for the whole moving B field or an
interior recovery gauge. -/

@[expose] public noncomputable section

open Function Manifold Module Set TauCeti WithLp
open scoped BigOperators ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage) (side : Bool)

local notation "D" => Dart E
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Ambient" => D → Vec3
local notation "Feature" => RoundGraphSpatialFeature E
local notation "Axis" => nativeDiscNeckAxisSpace G φ (stage := stage) side
local notation "Dom" => mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u

/-- Restrict the original ambient rotations to the one fixed finite lift
first. The resulting native linear operator depends linearly on the
physical ambient point, with no frame reselection. -/
private theorem exists_fixed_axisLift_ambient_readout
    {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (R : N →L[ℝ] Axis) :
    ∃ L : Ambient →L[ℝ] (N →L[ℝ] Ambient), ∀ (x : Ambient) (n : N),
      L x n = graphAxisAmbientVelocity x (R n).val := by
  let V (x : Ambient) : N →L[ℝ] Ambient :=
    (((graphAxisAmbientVelocity x).comp (Axis).subtype).toContinuousLinearMap).comp R
  have hV (x : Ambient) (n : N) :
      V x n = spatialAmbientHeightField D (fun d ↦ toLp 2 ((R n).val d)) x :=
    graphAxisAmbientVelocity_eq_heightField x (R n).val
  let L : Ambient →ₗ[ℝ] (N →L[ℝ] Ambient) :=
    {toFun := V
     map_add' := by
       intro x y
       apply ContinuousLinearMap.ext
       intro n
       simp only [add_apply,hV,map_add]
     map_smul' := by
       intro c x
       apply ContinuousLinearMap.ext
       intro n
       simp only [RingHom.id_apply,_root_.smul_apply,hV,map_smul]}
  refine ⟨L.toContinuousLinearMap,fun x n ↦ ?_⟩
  change V x n = _
  rfl

/-- Boundedness and an ordinary first-derivative bound for this exact
Gram/velocity lift on a compact subset of the *real* coefficient
domain at zero displacement. No inverse or full bundle comparison
is provided: the source is the already fixed nodal input. -/
theorem exists_markedNativeNodalLift_compact_feature_bounds
    {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (R : N →L[ℝ] Axis) {K : Set Feature} (hK : IsCompact K)
    (hDom : ∀ q ∈ K, (q,(0 : Fibre)) ∈ Dom) :
    let A (q : Feature) := (nativeDiscNeckFeatureTrace G φ axes u side q).comp R
    ∃ C ≥ (0 : ℝ), ∀ q ∈ K,
      DifferentiableAt ℝ A q ∧ ‖A q‖ ≤ C ∧ ‖fderiv ℝ A q‖ ≤ C := by
  let Ω : Set Feature := {q | (q,(0 : Fibre)) ∈ Dom}
  let A (q : Feature) := (nativeDiscNeckFeatureTrace G φ axes u side q).comp R
  let X (q : Feature) := mixedStageCompatibleCoreSpatialAmbient G φ axes u (q,(0 : Fibre))
  let J (q : Feature) := mixedStageCompatibleCoreSpatialRead G φ axes u (q,(0 : Fibre))
  have hIndex : ContDiff ℝ ∞ (fun q : Feature ↦ (q,(0 : Fibre))) :=
    contDiff_id.prodMk contDiff_const
  have hOpen : IsOpen Ω :=
    (isOpen_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u).preimage hIndex.continuous
  have hJ : ContDiffOn ℝ ∞ J Ω :=
    (contDiffOn_mixedStageCompatibleCoreSpatialRead G φ axes u).comp hIndex.contDiffOn (fun _ h ↦ h)
  have hX : ContDiff ℝ ∞ X :=
    (contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes u).comp hIndex
  obtain ⟨L,hL⟩ := exists_fixed_axisLift_ambient_readout G φ side R
  have hXL : ContDiff ℝ ∞ (fun q : Feature ↦ L (X q)) := L.contDiff.comp hX
  have hAs : ContDiffOn ℝ ∞ A Ω := by
    apply (hJ.clm_comp hXL.contDiffOn).congr
    intro q _
    apply ContinuousLinearMap.ext
    intro n
    change A q n = J q (L (X q) n)
    rw [hL]
    rfl
  have hAK : ContinuousOn A K := hAs.continuousOn.mono hDom
  have hDAK : ContinuousOn (fderiv ℝ A) K :=
    (hAs.continuousOn_fderiv_of_isOpen hOpen (by simp)).mono hDom
  -- Work in the actual fixed finite primary-feature basis. Evaluation at
  -- each vector lands in the (single) native fibre-map space, avoiding any
  -- need to identify two inherited topologies on the nested operator norm.
  classical
  let I := Fin (Module.finrank ℝ Feature)
  let basis : Module.Basis I ℝ Feature := Module.finBasis ℝ Feature
  have hCoord (i : I) : ∃ c : ℝ, ∀ q ∈ K, ‖fderiv ℝ A q (basis i)‖ ≤ c := by
    have hEvalOp : Continuous (fun Df : Feature →L[ℝ] (N →L[ℝ] Fibre) ↦ Df (basis i)) :=
      (ContinuousLinearMap.apply ℝ (N →L[ℝ] Fibre) (basis i)).continuous
    have hEval : ContinuousOn (fun q : Feature ↦ fderiv ℝ A q (basis i)) K :=
      hEvalOp.comp_continuousOn hDAK
    exact hK.exists_bound_of_continuousOn hEval
  choose c hc using hCoord
  let t : ℝ := ∑ i : I, max 0 (c i)
  have ht : 0 ≤ t := Finset.sum_nonneg (fun i _ ↦ le_max_left 0 (c i))
  have hct (i : I) : c i ≤ t :=
    (le_max_right 0 (c i)).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_left 0 (c j)) (Finset.mem_univ i))
  obtain ⟨Cbas,_,hBasis⟩ := basis.exists_opNorm_le (F := N →L[ℝ] Fibre)
  have hDerivative (q : Feature) (hq : q ∈ K) : ‖fderiv ℝ A q‖ ≤ Cbas * t :=
    hBasis ht (fun i ↦ (hc i q hq).trans (hct i))
  obtain ⟨C₀,h₀⟩ := hK.exists_bound_of_continuousOn hAK
  let C := max 0 (max C₀ (Cbas * t))
  refine ⟨C,le_max_left _ _,fun q hq ↦ ?_⟩
  have hDiff : DifferentiableAt ℝ A q :=
    (hAs.differentiableOn (by simp) q (hDom q hq)).differentiableAt
      (hOpen.mem_nhds (hDom q hq))
  exact ⟨hDiff,(h₀ q hq).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hDerivative q hq).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_markedNativeNodalLift_compact_feature_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_markedNativeNodalLift_compact_feature_bounds
