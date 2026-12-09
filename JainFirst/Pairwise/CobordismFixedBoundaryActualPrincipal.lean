module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionCoefficientOps
public import JainFirst.Pairwise.CobordismFixedBoundaryFrameMatrixProfile
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!
# Exact actual principal at finite points and compact end points

The principal coefficient is the original time-dependent tangent
complex structure in the chart's genuine centre frame. This equality
also holds on the whole compactified end face, not only along a
sequence or when the time dependence is frozen.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer
open Floer.V4 (stripTransportMidpoint fiberDerivative spatialAmbientStructure_apply_inclusion)
open NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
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

local notation "Feature" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)

variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u}
  {form : SmoothTwoForm I M} {A : StripData form}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

variable (C : CobordismFixedBoundarySpatialSectionData A T δ planes)

/-- The literal native coefficient at a compact point, including both
compactified ends, is actual conjugation by the true tangent frame. The
auxiliary first-jet feature has no effect on the principal coefficient. -/
theorem cobordismFixedBoundary_principal_of_compactFeature
    (q : Square) (d : Point →L[ℝ] Feature) (v : E) :
    C.principal ((cobordismFixedBoundaryFeature i u F.matrix q, d), 0) v =
      (F.frame q).symm (A.complexStructure.tangentEndomorphism (q.2.val, u q) (F.frame q v)) := by
  let Λ := T.smoothReadout
  let χ := cobordismFixedBoundaryFeature i u F.matrix q
  have he : Λ (χ, 0) = i (u q) := by
    have H := (T.exact_readout q 0 (Metric.mem_ball_self T.radius_pos)).symm
    rwa [T.center_eq] at H
  have hInv : LeftInverse (cobordismFixedBoundary_globalReadout Λ (χ, 0)) (F.matrix q) := by
    have H := cobordismFixedBoundary_globalReadout_left (F := Λ) (p := (χ, 0))
      (T.readout_deriv_injective q 0 (Metric.mem_ball_self T.radius_pos))
    rwa [T.center_deriv q] at H
  have hJ (v : E) :
      C.J (q.2.val, i (u q)) (F.matrix q v) =
        F.matrix q ((F.frame q).symm (A.complexStructure.tangentEndomorphism (q.2.val, u q) (F.frame q v))) := by
    rw [F.matrix_eq q v, F.matrix_eq q _, ContinuousLinearEquiv.apply_symm_apply]
    have hj := spatialAmbientStructure_apply_inclusion i C.normalize A.complexStructure C.O_open i.contMDiff
      C.normalize_smooth (fun x _ ↦ C.ambientInclusion (mem_range_self x)) C.normalize_left q.2.val (u q)
      (F.frame q v)
    exact hj
  rw [C.principal_eq]
  change cobordismFixedBoundary_globalReadout Λ (χ, 0)
    (C.J (q.2.val, Λ (χ, 0)) (fiberDerivative Λ (χ, 0) v)) = _
  rw [he, T.center_deriv q, hJ]
  exact hInv _

/-- At every closed-strip point the actual computed principal is the
original almost complex structure conjugated by the same centre frame. -/
theorem cobordismFixedBoundary_actualPrincipal_eq (z : Point) (hz : z ∈ closedStrip) (v : E) :
    let q := (stripParameter z.1, chordParameter z.2)
    C.principal (C.background z, 0) v =
      (F.frame q).symm (A.complexStructure.tangentEndomorphism (z.2, stripMap u z) (F.frame q v)) := by
  let q := (stripParameter z.1, chordParameter z.2)
  rw [C.background_exact _ hz]
  have h := cobordismFixedBoundary_principal_of_compactFeature C q
    (fderivWithin ℝ (cobordismFixedBoundary_physicalFeatures i u F.matrix) closedStrip z) v
  have ht : q.2.val = z.2 := congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  rw [ht] at h
  exact h

/-- The jet to which the actual background converges while physical
time still traverses the full end face. Its derivative is the true
time derivative, not zero. -/
def cobordismFixedBoundary_limitBackground
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (u : C(Square, M))
    (F : CobordismFixedBoundaryAmbientFrame i u) (positive : Bool) (t : ℝ) : Jets :=
  ((t, i (u (side positive, mid)), F.matrix (side positive, mid)),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : Point →L[ℝ] W × (E →L[ℝ] W)))

/-- The actual limiting principal is the full original time path at
the constant chord point. No autonomy on either tail is assumed. -/
theorem cobordismFixedBoundary_limitPrincipal_eq
    (positive : Bool) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : ∀ τ, u (side positive, τ) = u (side positive, mid))
    (hF : ∀ τ, F.matrix (side positive, τ) = F.matrix (side positive, mid))
    (v : E) :
    let q := (side positive, chordParameter t)
    C.principal (cobordismFixedBoundary_limitBackground i u F positive t, 0) v =
      (F.frame q).symm (A.complexStructure.tangentEndomorphism (t, u q) (F.frame q v)) := by
  let q := (side positive, chordParameter t)
  let d := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : Point →L[ℝ] W × (E →L[ℝ] W))
  have h := cobordismFixedBoundary_principal_of_compactFeature C q d v
  have ht' : q.2.val = t := congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  have hq : cobordismFixedBoundaryFeature i u F.matrix q =
      (t, i (u (side positive, mid)), F.matrix (side positive, mid)) :=
    Prod.ext ht' (Prod.ext (congrArg i (hu q.2)) (hF q.2))
  rw [hq, ht'] at h
  exact h

end JainFirst.Pairwise
