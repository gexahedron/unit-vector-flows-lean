module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReversePhase
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTraceSplice

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! The exact same retained forward probes annihilate the actual native
scalar observations, by the literal exterior formulas on their two compact
translated supports. This supplies, rather than assumes, the probe moment
condition of the forward phase injectivity theorem. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices PhaseObservations

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000

local instance forwardPhaseMomentFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u v : C(Square,M)}
  {FL : CobordismFixedBoundaryAmbientFrame i u} {FR : CobordismFixedBoundaryAmbientFrame i v}
  (TL : CobordismFixedBoundaryCompactTube i j₀ j₁ u FL.matrix)
  (TR : CobordismFixedBoundaryCompactTube i j₀ j₁ v FR.matrix)
  {δ : ℝ} {PL PR : Bool → ℝ → Submodule ℝ E}
  (SL : SpatialStripTube I (M := M) δ PL) (SR : SpatialStripTube I (M := M) δ PR)
  (hSL : SL.compactTube = TL.tube) (hSR : SR.compactTube = TR.tube)
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
  (eL eR : E ≃L[ℝ] E) (B : Bool → Submodule ℝ E)

local notation "Planes" ℓ:max => (DirectSplice.tracePlanes ψ SL SR eL eR B ℓ)

include hSL hSR in
/-- On the original δ-space a zero of the exact selected phase is a zero
of each physical scalar moment on its own forward window. The arbitrary
global radius of a chosen inverse is not used: only the original compact
support and actual small chart displacement enter the comparison. -/
theorem cylindrical_forward_moments_zero_of_same_phase
    (KL KR : InteriorPhaseTest E) (kL kR : Point × W → ℝ)
    {σL σR : ℝ}
    (hOffL : ∀ z y, z ∉ tsupport KL.cutoff → kL (z,y) = 0)
    (hOffR : ∀ z y, z ∉ tsupport KR.cutoff → kR (z,y) = 0)
    (hReadL : ∀ z y, y ∈ ball (0:E) σL →
      kL (z,i (TL.tube ((stripParameter z.1,chordParameter z.2),y))) = KL.cutoff z * KL.covector y)
    (hReadR : ∀ z y, y ∈ ball (0:E) σR →
      kR (z,i (TR.tube ((stripParameter z.1,chordParameter z.2),y))) = KR.cutoff z * KR.covector y)
    (hδ : 0 ≤ δ) {ℓ R : ℝ} (hLength : R+1 ≤ ℓ)
    (hSuppL : ∀ z ∈ tsupport KL.cutoff, |z.1| ≤ R)
    (hSuppR : ∀ z ∈ tsupport KR.cutoff, |z.1| ≤ R)
    (U : SpatialStripTube I (M := M) δ (Planes ℓ)) (x : StripW1p δ (Planes ℓ) 4)
    (hx : x ∈ U.region) (hTube : U.tube = DirectSplice.tube ψ SL SR eL eR ℓ)
    (hsL : ‖U.fullBoundedValue x‖ < σL/(‖eL.toContinuousLinearMap‖+1))
    (hsR : ‖U.fullBoundedValue x‖ < σR/(‖eR.toContinuousLinearMap‖+1))
    (hw : cylindricalPhysicalPhase KL KR hδ ℓ eL eR x = 0)
    (g : C(Square,M)) (hg : g = U.map x) :
    reverseProbePhase (i := i) kL 0 (reverseProbeWindow (-ℓ) g) = 0 ∧
      reverseProbePhase (i := i) kR 0 (reverseProbeWindow ℓ g) = 0 := by
  have hPlateauL (z : Point) (hz : z ∈ tsupport KL.cutoff) (y : E) (_hy : y ∈ ball (0:E) U.radius) :
      U.tube (z-(ℓ,0),y) = TL.tube ((stripParameter z.1,chordParameter z.2),eL y) := by
    have hz' : (z-(ℓ,0)).1 ≤ -1 := by
      change z.1-ℓ ≤ -1
      linarith [(abs_le.mp (hSuppL z hz)).2]
    rw [hTube,DirectSplice.tube_left ψ SL SR eL eR ℓ y hz',sub_add_cancel,← SL.compactTube_pullback,hSL]
  have hPlateauR (z : Point) (hz : z ∈ tsupport KR.cutoff) (y : E) (_hy : y ∈ ball (0:E) U.radius) :
      U.tube (z-(-ℓ,0),y) = TR.tube ((stripParameter z.1,chordParameter z.2),eR y) := by
    have hz' : 1 ≤ (z-(-ℓ,0)).1 := by
      change 1 ≤ z.1 - -ℓ
      linarith [(abs_le.mp (hSuppR z hz)).1]
    have hZ : z-(-ℓ,0)-(ℓ,0) = z := by ext <;> simp
    rw [hTube,DirectSplice.tube_right ψ SL SR eL eR ℓ y hz',hZ,← SR.compactTube_pullback,hSR]
  have hSmall (e : E ≃L[ℝ] E) (σ : ℝ)
      (hs : ‖U.fullBoundedValue x‖ < σ/(‖e.toContinuousLinearMap‖+1))
      (z : Point) : e (U.fullBoundedValue x z) ∈ ball (0:E) σ := by
    have he : 0 < ‖e.toContinuousLinearMap‖+1 := by positivity
    apply mem_ball_zero_iff.mpr
    calc
      _ ≤ ‖e.toContinuousLinearMap‖*‖U.fullBoundedValue x z‖ :=
        e.toContinuousLinearMap.le_opNorm _
      _ ≤ (‖e.toContinuousLinearMap‖+1)*‖U.fullBoundedValue x‖ :=
        mul_le_mul (by linarith) ((U.fullBoundedValue x).norm_coe_le_norm z) (norm_nonneg _) he.le
      _ < σ := by simpa only [mul_comm] using (lt_div_iff₀ he).1 hs
  have heL := congrArg Prod.fst hw
  change Real.exp (δ*|ℓ|) * KL.sourceFunctional hδ ℓ eL x = 0 at heL
  have hL : KL.sourceFunctional hδ ℓ eL x = 0 :=
    (mul_eq_zero.mp heL).resolve_left (Real.exp_pos _).ne'
  have heR := congrArg Prod.snd hw
  change Real.exp (δ*|ℓ|) * KR.sourceFunctional hδ (-ℓ) eR x = 0 at heR
  have hR : KR.sourceFunctional hδ (-ℓ) eR x = 0 :=
    (mul_eq_zero.mp heR).resolve_left (Real.exp_pos _).ne'
  have hl := reverseProbePhase_eq_sourceFunctional_on_plateau (T := TL) KL kL hOffL hReadL hδ U x hx
    ℓ eL hPlateauL (fun z _ ↦ hSmall eL σL hsL (z-(ℓ,0)))
  have hr := reverseProbePhase_eq_sourceFunctional_on_plateau (T := TR) KR kR hOffR hReadR hδ U x hx
    (-ℓ) eR hPlateauR (fun z _ ↦ hSmall eR σR hsR (z-(-ℓ,0)))
  have hCtr : reverseProbeWindow 0 g = ⟨stripMap (U.map x),SpatialStripTube.continuous_stripMap (U.map x)⟩ := by
    rw [hg]
    simp only [reverseProbeWindow,compactStripShift_zero]
  constructor
  · rw [reverseProbePhase_window_add,zero_add,hCtr,hl,hL]
  · rw [reverseProbePhase_window_add,zero_add,hCtr]
    simpa only [neg_neg] using hr.trans hR

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_forward_moments_zero_of_same_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_forward_moments_zero_of_same_phase
