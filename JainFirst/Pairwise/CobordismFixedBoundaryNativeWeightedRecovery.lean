module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTraceRecovery
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeStripReadout
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTube
public import JainFirst.Floer.V4.PairExistence.SpatialStripDecayingState

/-! Exact recovery into the original weighted spatial tube, including its
real boundary planes and its literal two-ended compactified map. -/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false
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
  {center : C(Square, M)} {A : C(Square, E →L[ℝ] W)}

variable [I.Boundaryless]
  [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁]

/-- Every sufficiently close actual smooth map with the same literal side
conditions and ambient first-jet decay faster than the selected weight
has a genuine regional state in the original weighted tube. The neighborhood
is chosen before the perturbed map. -/
theorem CobordismFixedBoundaryCompactTube.exists_nativeWeightedRecovery
    (F : CobordismFixedBoundaryAmbientFrame i center)
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ center F.matrix)
    (h₀ : ∀ s, center (s,chordStart) ∈ range j₀)
    (h₁ : ∀ s, center (s,chordFinish) ∈ range j₁)
    {δ rate A₀ : ℝ} (hrate : δ < rate) (hA₀ : 0 ≤ A₀)
    (hA : ContDiffOn ℝ ∞ (fun w : Point ↦ F.matrix (q w)) closedStrip)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap center) closedStrip)
    (hχ : ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (fun w : Point ↦ cobordismFixedBoundaryFeature i center F.matrix (q w))
        closedStrip z‖ ≤ A₀)
    (S : SpatialStripTube I (M := M) δ (cobordismFixedBoundaryTracePlanes j₀ j₁ center F.frame h₀ h₁))
    (hTube : S.compactTube = T.tube) :
    ∃ η > (0 : ℝ), ∃ K > (0 : ℝ), ∀ (u : C(Square, M)),
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) closedStrip →
      (∀ s : ℝ, u (q (s,0)) ∈ range j₀ ∧ u (q (s,1)) ∈ range j₁) →
      let b : Point → W := fun z ↦ i (u (q z)) - i (center (q z))
      (∀ z ∈ closedStrip, ‖b z‖ ≤ η) →
      (∃ C R : ℝ, ∀ z ∈ closedStrip, R ≤ |z.1| →
        ‖b z‖ + ‖fderivWithin ℝ b closedStrip z‖ ≤ C * Real.exp (-(rate * |z.1|))) →
      ∃ s ∈ S.region, ∃ ξ : Point → E, S.map s = u ∧
        ContDiffOn ℝ ∞ ξ closedStrip ∧
        ((s.val : Point → E × E × E) =ᵐ[volume.restrict openStrip] stripJet δ ξ) ∧
        (∀ z ∈ closedStrip, ξ z ∈ ball (0 : E) (S.radius / 2) ∧
          ‖ξ z‖ + ‖fderivWithin ℝ ξ closedStrip z‖ ≤
            K * (‖b z‖ + ‖fderivWithin ℝ b closedStrip z‖)) := by
  obtain ⟨ε, hε, hL, hR⟩ := T.exists_twoSidedNativeTrace_iff F h₀ h₁
  obtain ⟨ρ, K, Q, hρ, hK, hRead⟩ := T.exists_nativeStripReadout
    (half_pos S.radius_pos) hA₀ hA hu hχ
  let η := min ρ (ε / 2)
  have hη : 0 < η := lt_min hρ (half_pos hε)
  have hηρ : η ≤ ρ := min_le_left _ _
  have hηε : η < ε := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨η, hη, K, hK, ?_⟩
  intro u hus hSide b hSmall hDecay
  let v : Point → E := fun z ↦ Q (cobordismFixedBoundaryFeature i center F.matrix (q z), b z)
  obtain ⟨hv, hrec⟩ := hRead u hus (fun z hz ↦ (hSmall z hz).trans hηρ)
  have htrace : ∀ s : ℝ,
      v (s,0) ∈ cobordismFixedBoundaryTracePlanes j₀ j₁ center F.frame h₀ h₁ false s ∧
        v (s,1) ∈ cobordismFixedBoundaryTracePlanes j₀ j₁ center F.frame h₀ h₁ true s := by
    intro s
    have hq₀ : q (s,0) = (stripParameter s, chordStart) :=
      Prod.ext rfl (projIcc_of_mem zero_le_one chordStart.property)
    have hq₁ : q (s,1) = (stripParameter s, chordFinish) :=
      Prod.ext rfl (projIcc_of_mem zero_le_one chordFinish.property)
    have hz₀ : (s, (0 : ℝ)) ∈ closedStrip := by change (0 : ℝ) ∈ Icc 0 1; simp
    have hz₁ : (s, (1 : ℝ)) ∈ closedStrip := by change (1 : ℝ) ∈ Icc 0 1; simp
    obtain ⟨hv₀, hEq₀, _⟩ := hrec (s,0) hz₀
    obtain ⟨hv₁, hEq₁, _⟩ := hrec (s,1) hz₁
    have hD₀ : i (T.tube ((stripParameter s,chordStart),v (s,0))) -
        i (center (stripParameter s,chordStart)) ∈ ball (0 : W) ε := by
      rw [← hq₀, hEq₀]
      exact mem_ball_zero_iff.mpr ((hSmall (s,0) hz₀).trans_lt hηε)
    have hD₁ : i (T.tube ((stripParameter s,chordFinish),v (s,1))) -
        i (center (stripParameter s,chordFinish)) ∈ ball (0 : W) ε := by
      rw [← hq₁, hEq₁]
      exact mem_ball_zero_iff.mpr ((hSmall (s,1) hz₁).trans_lt hηε)
    have hM₀ : T.tube ((stripParameter s,chordStart),v (s,0)) ∈ range j₀ := by
      rw [← hq₀, hEq₀]
      exact (hSide s).1
    have hM₁ : T.tube ((stripParameter s,chordFinish),v (s,1)) ∈ range j₁ := by
      rw [← hq₁, hEq₁]
      exact (hSide s).2
    exact ⟨(hL _ _ (h₀ _).choose_spec _ (ball_subset_ball (min_le_left _ _) hv₀) hD₀).1 hM₀,
      (hR _ _ (h₁ _).choose_spec _ (ball_subset_ball (min_le_left _ _) hv₁) hD₁).1 hM₁⟩
  obtain ⟨C, R, hD⟩ := hDecay
  have hDec : ∀ z ∈ closedStrip, R ≤ |z.1| →
      ‖(v z, fderivWithin ℝ v closedStrip z (1,0),
        fderivWithin ℝ v closedStrip z (0,1))‖ ≤ (K * C) * Real.exp (-(rate * |z.1|)) := by
    intro z hz hRz
    let D := fderivWithin ℝ v closedStrip z
    have hnorm : ‖(v z, D (1,0), D (0,1))‖ ≤ ‖v z‖ + ‖D‖ := by
      simp only [Prod.norm_def, max_le_iff]
      refine ⟨le_add_of_nonneg_right (by positivity), ?_, ?_⟩
      · exact (D.le_opNorm ((1,0) : Point)).trans (by
          rw [Prod.norm_def]; norm_num)
      · exact (D.le_opNorm ((0,1) : Point)).trans (by
          rw [Prod.norm_def]; norm_num)
    exact (hnorm.trans (hrec z hz).2.2).trans
      ((mul_le_mul_of_nonneg_left (hD z hz hRz) hK.le).trans_eq (mul_assoc _ _ _).symm)
  obtain ⟨state, hReg, hRaw, _⟩ := S.exists_regional_state_of_exp_decay hrate
    (half_pos S.radius_pos).le (by linarith [S.radius_pos]) v hv htrace
    (fun z hz ↦ (mem_ball_zero_iff.mp
      (ball_subset_ball (min_le_right _ _) (hrec z hz).1)).le) hDec
  refine ⟨state, hReg, v, S.map_eq_of_smooth_representative state hReg v hv hRaw u ?_,
    hv, hRaw, fun z hz ↦ ⟨ball_subset_ball (min_le_right _ _) (hrec z hz).1,
      (hrec z hz).2.2⟩⟩
  intro z hz
  rw [← S.compactTube_pullback, hTube]
  exact (hrec z hz).2.1

end JainFirst.Pairwise
