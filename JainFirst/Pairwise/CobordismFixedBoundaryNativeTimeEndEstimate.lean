module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTimeEnd
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndL2
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeEndL2
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndSlice

/-!
# Nonautonomous estimates for the actual native end coefficient

These estimates use the same coefficient and the very same tangent
pullbacks as the native nonlinear section, not an operator selected
up to a reparametrization or an assumed round model.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer
open Floer.V4 (stripTransportMidpoint)
open NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
set_option quotPrecheck false in
local notation "S" => ((univ : Set ℝ) ×ˢ Width)
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint
local notation "ds" => stdComplexLineReal
local notation "dt" => stdComplexLineImag
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u}
  {form : SmoothTwoForm I M} {A : StripData form}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- The true native completed-section end principal has the full
compact-test L² estimate on the actual transverse tangent pair. -/
theorem exists_cobordismFixedBoundary_actualEndPrincipal_L2
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (hσ : form.IsNondegenerate) (positive : Bool)
    (hu : ∀ τ, u (side positive, τ) = u (side positive, mid))
    (hF : ∀ τ, F.matrix (side positive, τ) = F.matrix (side positive, mid))
    (hL₀ : hσ.IsLagrangianEmbedding I₀ j₀) (hL₁ : hσ.IsLagrangianEmbedding I₁ j₁)
    {p : N₀} {q : N₁}
    (hp : j₀ p = u (side positive, mid)) (hq : j₁ q = u (side positive, mid))
    (htrans : Disjoint (mfderiv I₀ I j₀ p).range (mfderiv I₁ I j₁ q).range) :
    let e := (F.frame (side positive, mid)).symm.toLinearEquiv.toLinearMap
    let L₀ := (mfderiv I₀ I j₀ p).range.map e
    let L₁ := (mfderiv I₁ I j₁ q).range.map e
    let P (t : ℝ) := C.principal (cobordismFixedBoundary_limitBackground i u F positive t, 0)
    ∃ B > (0 : ℝ), ∀ v : Point → E, ContDiff ℝ 2 v → HasCompactSupport v →
      (∀ s, v (s, 0) ∈ L₀) → (∀ s, v (s, 1) ∈ L₁) →
      (∫ z in S, ‖v z‖ ^ 2 + cobordismFixedBoundary_timeEndDerivativeEnergy v z) ≤
        B * (∫ z in S, ‖fderiv ℝ v z ds + P z.2 (fderiv ℝ v z dt)‖ ^ 2) := by
  let e := (F.frame (side positive, mid)).symm.toLinearEquiv.toLinearMap
  let L₀ := (mfderiv I₀ I j₀ p).range.map e
  let L₁ := (mfderiv I₁ I j₁ q).range.map e
  let P (t : ℝ) := C.principal (cobordismFixedBoundary_limitBackground i u F positive t, 0)
  let σ := cobordismFixedBoundary_timeEndForm hσ F positive
  let J := cobordismFixedBoundary_timeEndComplex A F positive
  have hj : ∀ t, σ.Compatible (J t) :=
    cobordismFixedBoundary_timeEndComplex_compatible hσ A F positive
  have hJc : ContinuousOn (fun t ↦ (J t).toLinearMap.toContinuousLinearMap) Width :=
    (contDiffOn_cobordismFixedBoundary_timeEndComplex C positive hu hF).continuousOn
  have hJs : ContinuousOn (fun z : PUnit × ℝ ↦ (J z.2).toLinearMap.toContinuousLinearMap)
      ((univ : Set PUnit) ×ˢ Width) :=
    hJc.comp continuous_snd.continuousOn (fun _ hz ↦ hz.2)
  obtain ⟨h₀, h₁, ht⟩ := cobordismFixedBoundary_timeEndPlanes_lagrangian_disjoint hσ F positive
    hL₀ hL₁ hp hq htrans
  obtain ⟨B, hB, h⟩ := exists_cobordismFixedBoundary_uniform_timeEnd_L2
    (isCompact_univ (X := PUnit)) σ (fun (_ : PUnit) ↦ J)
    (fun _ _ t _ ↦ hj t) hJs h₀.isIsotropic h₁.isIsotropic ht
  change ∃ B > (0 : ℝ), ∀ v : Point → E, ContDiff ℝ 2 v → HasCompactSupport v →
    (∀ s, v (s, 0) ∈ L₀) → (∀ s, v (s, 1) ∈ L₁) →
    (∫ z in S, ‖v z‖ ^ 2 + cobordismFixedBoundary_timeEndDerivativeEnergy v z) ≤
      B * (∫ z in S, ‖fderiv ℝ v z ds + P z.2 (fderiv ℝ v z dt)‖ ^ 2)
  refine ⟨B, hB, fun v hv hvc hLower hUpper ↦ (h PUnit.unit (mem_univ _) v hv hvc hLower hUpper).trans_eq ?_⟩
  congr 1
  apply setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc)
  intro z hz
  change ‖fderiv ℝ v z ds + (J z.2).toLinearMap.toContinuousLinearMap (fderiv ℝ v z dt)‖ ^ 2 =
    ‖fderiv ℝ v z ds + P z.2 (fderiv ℝ v z dt)‖ ^ 2
  rw [cobordismFixedBoundary_timeEndComplex_eq_limitPrincipal C positive hu hF z.2 hz.2]

end JainFirst.Pairwise
