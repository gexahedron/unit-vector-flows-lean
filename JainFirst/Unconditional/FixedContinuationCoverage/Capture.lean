module

public import JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family
public import JainFirst.Unconditional.ContinuationBreakingZeroReadback.Generic
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.Main
public import JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract

/-! The native inverse gives small coordinate values. On the fixed physical slice this suffices for equality with the chosen correction. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.FixedContinuationCoverage

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingValueUniqueness
  JainFirst.Unconditional.ContinuationBreakingZeroReadback
  JainFirst.Unconditional.ContinuationNearbyCoordinates
  JainFirst.Unconditional.ContinuationPhysicalPhase

set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)} {preglue : ℝ → C(ChordInterval × ChordInterval, M)}
  {T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue}
  {P : StripData form} {L₀ L₁ : Set M} {x y : HamiltonianChord P L₀ L₁}
  {u : Strip P x y} {hδ : 0 ≤ δ} {shift : ℝ → ℝ}

local notation "sliceAt" u:max T:max shift:max hδ:max => OriginalPhysicalPhaseSlice u
  (fun R : Ici (BreakingFrameFamily.start T) ↦
    (BreakingFrameFamily.frames T R R.property).tube) shift hδ

/-- Require agreement only after both thresholds, without choosing a new slice. -/
def SameSlice (p : sliceAt u T shift hδ) (S : SuppliedCorrections T) : Prop :=
  ∀ R (hp : p.neck ≤ R) (hS : S.threshold ≤ R),
    S.phase R hS = p.functional ⟨R,hp⟩

def corrected (S : SuppliedCorrections T) (R : ℝ) (hr : S.threshold ≤ R) : C(Square,M) :=
  (T.frames R (S.start_le.trans hr)).tube.map (S.correction R hr)

theorem capture_nearby (p : sliceAt u T shift hδ) (S : SuppliedCorrections T)
    (hs : SameSlice p S) (hc : NearbyCoordinates T) :
    ∃ ε > (0 : ℝ), ∀ᶠ R in atTop, ∃ hr : S.threshold ≤ R,
      ∀ v : ContinuationStrip K lower upper input output,
        dist v.map (preglue R) < ε →
        p.reference.phase (shiftedPhysicalMap (shift R) v.map) = 0 →
        corrected S R hr = v.map := by
  obtain ⟨ν,hν,N,hn,hu⟩ := exists_value_uniqueness S hδ
  obtain ⟨η,hη,C,hC,B,hB,hnear⟩ := hc
  refine ⟨min η (ν / C),lt_min hη (div_pos hν hC),?_⟩
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop N,
    eventually_ge_atTop p.neck] with R hR hN hp
  have hr := hn.trans hN
  refine ⟨hr,?_⟩
  intro v hv hphase
  obtain ⟨z,hz,_,he,hval⟩ := hnear R hR v (lt_min_iff.mp hv).1
  have hker : z ∈ (S.phase R hr).ker := by
    rw [hs R hp hr]
    exact ((p.whole_region_pullback ⟨R,hp⟩ z hz).2.symm.trans (
      (congrArg (fun q ↦ p.reference.phase (shiftedPhysicalMap (shift R) q)) he).trans hphase))
  have hz0 := family_sectionMap_eq_zero_of_native T R (hB.trans hR) hz v he
  have hsmall : C * dist v.map (preglue R) < ν := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp (lt_min_iff.mp hv).2
  have hz' := hu R hr hN z hz hker hz0 (hval.trans hsmall.le)
  unfold corrected
  rw [← hz']
  exact he

end JainFirst.Unconditional.FixedContinuationCoverage
