module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTimeEnd
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndInverse

/-!
# Invertibility of the actual native fixed-boundary time end

The homogeneous symbol is the literal limiting principal of the actual
spatial nonlinear-section derivative, in its actual centre frame. The
two transverse planes are the actual pulled-back endpoint tangent planes.
No round, autonomous or Fredholm assertion about the actual end is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer
open Floer.V4 (stripTransportMidpoint)
open NativeInterface.V2
open Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint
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

local notation "Jet" => (E × E × E)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)


/-- The actual native fixed-zero-H limiting coefficient, in the same
physical section frame, is invertible at sufficiently small weights of
either sign on its true transverse end tangent pair. -/
theorem exists_cobordismFixedBoundary_actualEndPrincipal_invertible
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
    let P (b : Bool) (_ : ℝ) := if b = true then L₁ else L₀
    let J (t : ℝ) := C.principal (cobordismFixedBoundary_limitBackground i u F positive t, 0)
    ∃ M : Lp (Jet →L[ℝ] E) ∞ ν,
      (∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 + J z.2 q.2.2) ∧
      ∃ ε > (0 : ℝ), ∀ η : ℝ, |η| < ε → (stripJetOperator η P 4 M).IsInvertible := by
  let e := (F.frame (side positive, mid)).symm.toLinearEquiv.toLinearMap
  let L₀ := (mfderiv I₀ I j₀ p).range.map e
  let L₁ := (mfderiv I₁ I j₁ q).range.map e
  let σ := cobordismFixedBoundary_timeEndForm hσ F positive
  let J := cobordismFixedBoundary_timeEndComplex A F positive
  have hJ : ∀ t, σ.Compatible (J t) :=
    cobordismFixedBoundary_timeEndComplex_compatible hσ A F positive
  have hJc : ContinuousOn (fun t ↦ (J t).toLinearMap.toContinuousLinearMap) Width :=
    (contDiffOn_cobordismFixedBoundary_timeEndComplex C positive hu hF).continuousOn
  obtain ⟨h₀, h₁, ht⟩ := cobordismFixedBoundary_timeEndPlanes_lagrangian_disjoint hσ F positive
    hL₀ hL₁ hp hq htrans
  obtain ⟨M, hM, hInv⟩ := exists_cobordismFixedBoundary_timeEndInvertible σ J
    (fun t _ ↦ hJ t) hJc h₀ h₁ ht
  refine ⟨M, ?_, hInv⟩
  filter_upwards [hM, Floer.openStrip_ae] with z hMz hz
  intro v
  have hEq := cobordismFixedBoundary_timeEndComplex_eq_limitPrincipal C positive hu hF z.2 (Ioo_subset_Icc_self hz)
  exact (hMz v).trans (by rw [hEq])

end JainFirst.Pairwise
