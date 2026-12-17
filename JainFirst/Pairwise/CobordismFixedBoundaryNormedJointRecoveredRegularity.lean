module

public import JainFirst.Pairwise.CobordismFixedBoundaryActualCoreRecovery
public import JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity


/-! Local regularity stated directly in the ambient weighted topology
of actual native strips, not via a supplied chart coordinate. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "q" => (fun z : Point ↦ (stripParameter (Prod.fst z), chordParameter (Prod.snd z)))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  [I.Boundaryless] [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ}
  {input output : HamiltonianChord A (range j₀) (range j₁)} {u : Strip A input output}
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}

local notation "planes" => cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper

variable {Λ : Type} [NormedAddCommGroup Λ]
  {B : Λ → StripData form} {a₀ : Λ}

local notation "State" => StripW1p δ planes 4

/-- Local generic regularity in a neighborhood stated on the actual native
strip, not on a supplied coordinate witness. Ambient first jets determine
the weighted topology, and the same original realized section is used. -/
theorem exists_cobordismFixedBoundary_actualStripStateRegular_of_coordinateNeighborhood
    (S : SpatialStripTube I (M := M) δ planes) (hTube : S.compactTube = T.tube)
    (U : Set State) (hU : IsOpen U) (hU₀ : (0 : State) ∈ U)
    (lower upper : BraneData I M)
    (hLocal : ∃ V : Set (State × Λ), IsOpen V ∧ ((0 : State), a₀) ∈ V ∧
      ∃ Bad : Set Λ, IsClosed Bad ∧ IsNowhereDense Bad ∧
        ∀ {a : Λ} {left right : HamiltonianChord (B a) (range j₀) (range j₁)}
          (v : Strip (B a) left right) {b : State}, (b,a) ∈ V → a ∉ Bad →
          b ∈ S.core ∩ U → S.map b = v.map → ActualStripStateRegular lower upper δ v)
    {x : Bool → M} {rate B₀' : ℝ} (hδ : δ < rate) (hRate : 0 ≤ rate) (hB : 0 ≤ B₀')
    (huEnd : ∀ out, CobordismFixedBoundaryEndReadoutJets I (stripMap u.map) (x out) out rate)
    (hMatrix : ∀ z ∈ closedStrip, ‖fderivWithin ℝ (stripMap F.matrix) closedStrip z‖ ≤ B₀') :
    ∃ (η εw r : ℝ) (Bad : Set Λ), 0 < η ∧ 0 < εw ∧ 0 < r ∧
      IsClosed Bad ∧ IsNowhereDense Bad ∧
      ∀ {a : Λ} {left right : HamiltonianChord (B a) (range j₀) (range j₁)}
        (v : Strip (B a) left right),
        ‖a - a₀‖ < r → a ∉ Bad →
        (∀ out, CobordismFixedBoundaryEndReadoutJets I (stripMap v.map) (x out) out rate) →
        let b : Point → W := fun z ↦ i (stripMap v.map z) - i (stripMap u.map z)
        (∀ z ∈ closedStrip, ‖b z‖ ≤ η) →
        ∀ hb : MemLp (stripJet δ b) 4 (volume.restrict openStrip),
          ‖hb.toLp (stripJet δ b)‖ < εw → ActualStripStateRegular lower upper δ v := by
  obtain ⟨η, hη, K, hK, H⟩ :=
    exists_cobordismFixedBoundary_actualCoreRecovery u F T S hTube
      hδ hRate hB huEnd hMatrix
  obtain ⟨V, hV, hV₀, Bad, hClosed, hSparse, hReg⟩ := hLocal
  let Y := V ∩ (U ×ˢ (univ : Set Λ))
  have hY : IsOpen Y := hV.inter (hU.prod isOpen_univ)
  have hY₀ : ((0 : State), a₀) ∈ Y := ⟨hV₀, hU₀, mem_univ _⟩
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.1 (hY.mem_nhds hY₀)
  refine ⟨η, r / K, r, Bad, hη, div_pos hr hK, hr, hClosed, hSparse, ?_⟩
  intro a left right v ha hGood hvEnd d hSmall hdMem hdSmall
  obtain ⟨hdMem', b, hbCore, hbMap, hbBound⟩ := H v hvEnd hSmall
  have hb' : ‖b‖ < r :=
    hbBound.trans_lt (by
      have h := (lt_div_iff₀ hK).1 hdSmall
      simpa only [mul_comm] using h)
  have hba : (b,a) ∈ Y := hR (by
    rw [mem_ball_iff_norm]
    change ‖(b - 0, a - a₀)‖ < r
    simp only [Prod.norm_def, sub_zero, max_lt_iff]
    exact ⟨hb', ha⟩)
  exact hReg v hba.1 hGood ⟨hbCore, hba.2.1⟩ hbMap

end JainFirst.Pairwise
