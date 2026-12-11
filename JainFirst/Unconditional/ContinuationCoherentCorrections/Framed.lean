module

public import JainFirst.Unconditional.ContinuationCoherentCorrections.Newton
public import JainFirst.Unconditional.ContinuationBreakingNonlinear.Core
public import JainFirst.Unconditional.ContinuationPreglueResidual.Consumer

/-!
# Newton corrections of the literal retained continuation equations

The source is the original weighted `StripW1p`, the target is `StripLp 4`,
and the derivative is the centre derivative of the same `FramedSectionAt`.
The nonlinear estimate is discharged from its fixed coefficient data.
The residual is the original preglue-error conclusion.  The only inverse
input is the preceding sliced-inverse action, on its supplied phase.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationCoherentCorrections

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingNonlinear
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {input output : C(ChordInterval, M)} {preglue : ℝ → C(Square, M)}

variable
  (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue)

/-- The source of the supplied retained family at its original neck. -/
abbrev framedSource (R : Ici T.start) := StripW1p δ (T.frames R.val R.property).planes 4

/-- The preceding sliced-inverse action, read at one original breaking.
This input contains no correction and no continuity assumption. -/
structure FramedSliceInverse
    (phase : ∀ R : Ici T.start, framedSource T R →L[ℝ] ℝ) where
  bound : ℝ
  bound_pos : 0 < bound
  neck : ℝ
  start_le : T.start ≤ neck
  inverse : ∀ R : Ici neck,
    StripLp (E := X) 4 →L[ℝ] framedSource T ⟨R.val, start_le.trans R.property⟩
  right_inverse : ∀ R : Ici neck,
    (fderiv ℝ (T.frames R.val (start_le.trans R.property)).sectionMap 0).comp
      (inverse R) = ContinuousLinearMap.id ℝ (StripLp (E := X) 4)
  range_eq : ∀ R : Ici neck,
    (inverse R).range = (phase ⟨R.val, start_le.trans R.property⟩).ker
  norm_le : ∀ R : Ici neck, ‖inverse R‖ ≤ bound

/-- The actual-region, physical-slice and uniqueness clauses for one
retained breaking, with its original inverse and one chosen state family. -/
def FramedZeroConclusion
    (phase : ∀ R : Ici T.start, framedSource T R →L[ℝ] ℝ)
    (A : FramedSliceInverse T phase) : Prop :=
    ∃ κ > (0 : ℝ), ∃ C₀ ≥ (0 : ℝ), ∃ r > (0 : ℝ),
      ∃ N : ℝ, A.neck ≤ N ∧
        ∃ x : ∀ R : Ici A.neck, N ≤ R.val →
          framedSource T ⟨R.val, A.start_le.trans R.property⟩,
          ∀ (R : Ici A.neck) (hR : N ≤ R.val),
            closedBall (0 : framedSource T ⟨R.val, A.start_le.trans R.property⟩) r ⊆
              (T.frames R.val (A.start_le.trans R.property)).tube.region ∧
            x R hR ∈ closedBall (0 : framedSource T ⟨R.val, A.start_le.trans R.property⟩) r ∧
            x R hR ∈ (T.frames R.val (A.start_le.trans R.property)).tube.region ∧
            phase ⟨R.val, A.start_le.trans R.property⟩ (x R hR) = 0 ∧
            (T.frames R.val (A.start_le.trans R.property)).sectionMap (x R hR) = 0 ∧
            ‖x R hR‖ ≤ C₀ * Real.exp (-(κ * R.val)) ∧ ‖x R hR‖ < r / 2 ∧
            (∀ y ∈ closedBall (0 : framedSource T ⟨R.val, A.start_le.trans R.property⟩) r,
              phase ⟨R.val, A.start_le.trans R.property⟩ y = 0 →
              (T.frames R.val (A.start_le.trans R.property)).sectionMap y = 0 →
              y = x R hR)

/-- The actual weighted equations have one uniformly exponentially small
family of zeros in the supplied one-phase slices.  The original inverse
is retained literally; the original radius is only restricted and the
neck threshold is only increased. -/
theorem exists_framed_slice_zeros
    (hδ : 0 ≤ δ)
    (phase : ∀ R : Ici T.start, framedSource T R →L[ℝ] ℝ)
    (A : FramedSliceInverse T phase) (hResidual : ResidualDecay T) :
    FramedZeroConclusion T phase A := by
  let B := familyRemainderBound T hδ
  obtain ⟨κ, hκ, C₀, hC₀, N₀, _, hErr⟩ := hResidual.centreEstimate
  let Src (R : Ici A.neck) : Type := framedSource T ⟨R.val, A.start_le.trans R.property⟩
  let f (R : Ici A.neck) := (T.frames R.val (A.start_le.trans R.property)).sectionMap
  let D (R : Ici A.neck) := fderiv ℝ (f R) 0
  let region (R : Ici A.neck) := (T.frames R.val (A.start_le.trans R.property)).tube.region
  let : ∀ R : Ici A.neck, CompleteSpace (Src R) := fun R ↦
    Submodule.topologicalClosure.completeSpace _
  have hregion (R : Ici A.neck) : closedBall (0 : Src R) B.radius ⊆ region R :=
    (B.estimate R.val (A.start_le.trans R.property)).1
  have hquad (R : Ici A.neck) := (B.estimate R.val (A.start_le.trans R.property)).2
  have hres (R : Ici A.neck) (hR : max A.neck N₀ ≤ R.val) :
      ‖f R 0‖ ≤ C₀ * Real.exp (-(κ * R.val)) :=
    hErr R.val ((le_max_right _ _).trans hR) (A.start_le.trans R.property)
  obtain ⟨r, hr, _, _, N, hN, x, hx⟩ :=
    exists_uniform_exponential_slice_zeros (P := Ici A.neck)
      (E := Src) (F := fun _ ↦ StripLp (E := X) 4) (start := max A.neck N₀)
      (fun R : Ici A.neck ↦ R.val) f D A.inverse region
      B.radius_pos A.bound_pos B.constant_nonneg hκ hC₀
      hregion A.right_inverse A.norm_le hquad hres
  refine ⟨κ, hκ, 2 * A.bound * C₀,
    mul_nonneg (mul_nonneg (by norm_num) A.bound_pos.le) hC₀, r, hr, N,
    (le_max_left _ _).trans hN, x, fun R hR ↦ ?_⟩
  obtain ⟨hball, hmem, hreg, hslice, hzero, hbound, hinterior, huniq⟩ := hx R hR
  refine ⟨hball, hmem, hreg, (A.range_eq R).le hslice, hzero, hbound, hinterior, ?_⟩
  intro y hy hphase hfy
  exact huniq y hy ((A.range_eq R).symm.le hphase) hfy

end JainFirst.Unconditional.ContinuationCoherentCorrections
