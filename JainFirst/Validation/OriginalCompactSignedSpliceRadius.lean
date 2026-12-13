module

public import JainFirst.Unconditional.CompactCompositionError.RoundTrip
public import JainFirst.Unconditional.ContinuationLevelClass.ContinuousSquareClassSewing
import JainFirst.Unconditional.ContinuationPreglueCloseness.PreglueValues
import JainFirst.Floer.CompactControlledEmbeddedRetracts
import JainFirst.Floer.CompactLengthShiftCore
import all JainFirst.Floer.StripBreakPhysicalCuts
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame
import all JainFirst.Pairwise.ContinuationNativeLabelledClass
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Signed sewing at the two original compact comparison clocks

Cut the physical preglue at s = 0. Clamp each translated clock only on
the half facing the matching chord. The two infinite outer faces are
unchanged. The radius precedes the neck and the compared map.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionCoverage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.NativeInterface.V2 CompactCompositionError ContinuationBreakingFrames
  ContinuationLevelClass ContinuationPreglueCloseness
open JainFirst.Native.BlockG2 (lengthShift lengthShift_stripParameter
  lengthShift_start lengthShift_finish continuous_lengthShift)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4096

variable {E : Type} [Fintype E] {R : RoundTrip E}

local notation "CI" => ChordInterval
local notation "Target" => (Dart E → UnitSphere)
local notation "Square" => (CI × CI)

private theorem clamped_physical_clocks (p : R.Matched) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      ∃ l : Path (0 : CI) (stripParameter 0), ∃ r : Path (stripParameter 0) (1 : CI),
        (∀ s t, dist (p.preglue T (l s, t)) (p.left.map (s, t)) < ε / 2) ∧
        (∀ s t, dist (p.preglue T (r s, t)) (p.right.map (s, t)) < ε / 2) := by
  have hq : 0 < ε / 4 := by linarith only [hε]
  have hl : Tendsto (fun s : ℝ ↦ p.left.map.curry (stripParameter s)) atTop
      (𝓝 p.chord.val) := by
    have he : p.left.map.curry chordFinish = p.chord.val := ContinuousMap.ext p.left.atInput
    simpa only [Function.comp_def, he] using
      (p.left.map.curry.continuous.continuousAt.tendsto.comp stripParameter_tendsto_atTop)
  have hr : Tendsto (fun s : ℝ ↦ p.right.map.curry (stripParameter s)) atBot
      (𝓝 p.chord.val) := by
    have he : p.right.map.curry chordStart = p.chord.val := ContinuousMap.ext p.right.atOutput
    simpa only [Function.comp_def, he] using
      (p.right.map.curry.continuous.continuousAt.tendsto.comp stripParameter_tendsto_atBot)
  obtain ⟨u, hu⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hl _ hq)
  obtain ⟨v, hv⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hr _ hq)
  have hband := eventually_flowedSplice_close_chord p.chart p.left.map p.right.map
    p.left.atInput p.right.atOutput _ hq
  filter_upwards [p.admissible, hband, eventually_ge_atTop (u + 1),
    eventually_ge_atTop (1 - v)] with T hg hb hTu hTv
  have hshift (a : ℝ) : Continuous (fun s : CI ↦ lengthShift a s) :=
    continuous_lengthShift.comp (continuous_const.prodMk continuous_id)
  let l : Path (0 : CI) (stripParameter 0) :=
    ⟨⟨fun s ↦ min (lengthShift (-T) s) (stripParameter 0),
       (hshift (-T)).min continuous_const⟩,
      by change min (lengthShift (-T) chordStart) (stripParameter 0) = chordStart
         rw [lengthShift_start]
         apply min_eq_left
         exact (stripParameter 0).property.1,
      by change min (lengthShift (-T) chordFinish) (stripParameter 0) = stripParameter 0
         rw [lengthShift_finish]
         apply min_eq_right
         exact (stripParameter 0).property.2⟩
  let r : Path (stripParameter 0) (1 : CI) :=
    ⟨⟨fun s ↦ max (lengthShift T s) (stripParameter 0),
       (hshift T).max continuous_const⟩,
      by change max (lengthShift T chordStart) (stripParameter 0) = stripParameter 0
         rw [lengthShift_start]
         apply max_eq_right
         exact (stripParameter 0).property.1,
      by change max (lengthShift T chordFinish) (stripParameter 0) = chordFinish
         rw [lengthShift_finish]
         apply max_eq_left
         exact (stripParameter 0).property.2⟩
  have hread (s : ℝ) (t : CI) :
      p.preglue T (stripParameter s, t) =
        formula p.chart p.left.map p.right.map T (s, t.val) := by
    have he : stripMap (p.preglue T) (s,t.val) = p.preglue T (stripParameter s,t) := by
      simp only [stripMap, projIcc_of_mem zero_le_one t.property]
    exact he.symm.trans (hg.read (s,t.val) t.property)
  have hmid (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) (t : CI) :
      dist (p.preglue T (stripParameter s, t)) (p.chord.val t) < ε / 4 := by
    rw [hread]
    exact hb s hs t
  have hjoin (a b : Target) (t : CI) (ha : dist a (p.chord.val t) < ε / 4)
      (hb' : dist b (p.chord.val t) < ε / 4) : dist a b < ε / 2 := by
    refine (dist_triangle a (p.chord.val t) b).trans_lt ?_
    rw [dist_comm (p.chord.val t)]
    linarith only [ha, hb']
  refine ⟨l, r, ?_, ?_⟩
  · intro s t
    rcases param_cases s with rfl | rfl | ⟨x, rfl⟩
    · rw [l.source]
      change dist (p.preglue T (chordStart, t)) (p.left.map (chordStart, t)) < ε / 2
      rw [(p.outer_chords hg t).1, p.left.atOutput, dist_self]
      exact half_pos hε
    · rw [l.target]
      change dist (p.preglue T (stripParameter 0, t)) (p.left.map (chordFinish, t)) < ε / 2
      rw [p.left.atInput]
      exact (hmid 0 ⟨by norm_num, zero_le_one⟩ t).trans (by linarith only [hε])
    change dist (p.preglue T (min (lengthShift (-T) (stripParameter x)) (stripParameter 0), t)) _ < _
    rw [lengthShift_stripParameter]
    by_cases h : x + -T ≤ -1
    · rw [min_eq_left (stripParameter_strictMono.monotone (h.trans (by norm_num : (-1 : ℝ) ≤ 0))),
        hread, formula_left _ _ _ (show (x + -T, t.val).1 ≤ -1 from h)]
      have he : x + -T + T = x := by simp only [add_assoc, neg_add_cancel, add_zero]
      simp only [stripMap, Prod.fst_add, Prod.snd_add, he, add_zero,
        projIcc_of_mem zero_le_one t.property, dist_self]
      exact half_pos hε
    have hx : u ≤ x := by linarith only [hTu, h]
    have hn := (ContinuousMap.dist_apply_le_dist
      (f := p.left.map.curry (stripParameter x)) (g := p.chord.val) t).trans_lt (hu x hx)
    refine hjoin _ _ t ?_ hn
    by_cases h' : x + -T ≤ 0
    · rw [min_eq_left (stripParameter_strictMono.monotone h')]
      exact hmid _ ⟨(lt_of_not_ge h).le, h'.trans zero_le_one⟩ t
    · rw [min_eq_right (stripParameter_strictMono.monotone (le_of_not_ge h'))]
      exact hmid 0 ⟨by norm_num, zero_le_one⟩ t
  · intro s t
    rcases param_cases s with rfl | rfl | ⟨x, rfl⟩
    · rw [r.source]
      change dist (p.preglue T (stripParameter 0, t)) (p.right.map (chordStart, t)) < ε / 2
      rw [p.right.atOutput]
      exact (hmid 0 ⟨by norm_num, zero_le_one⟩ t).trans (by linarith only [hε])
    · rw [r.target]
      change dist (p.preglue T (chordFinish, t)) (p.right.map (chordFinish, t)) < ε / 2
      rw [(p.outer_chords hg t).2, p.right.atInput, dist_self]
      exact half_pos hε
    change dist (p.preglue T (max (lengthShift T (stripParameter x)) (stripParameter 0), t)) _ < _
    rw [lengthShift_stripParameter]
    by_cases h : 1 ≤ x + T
    · rw [max_eq_left (stripParameter_strictMono.monotone (zero_le_one.trans h)),
        hread, formula_right _ _ _ (show 1 ≤ (x + T, t.val).1 from h)]
      simp only [stripMap, Prod.fst_sub, Prod.snd_sub, add_sub_cancel_right, sub_zero,
        projIcc_of_mem zero_le_one t.property, dist_self]
      exact half_pos hε
    have hx : x ≤ v := by linarith only [hTv, h]
    have hn := (ContinuousMap.dist_apply_le_dist
      (f := p.right.map.curry (stripParameter x)) (g := p.chord.val) t).trans_lt (hv x hx)
    refine hjoin _ _ t ?_ hn
    by_cases h' : 0 ≤ x + T
    · rw [max_eq_left (stripParameter_strictMono.monotone h')]
      exact hmid _ ⟨by linarith only [h'], (lt_of_not_ge h).le⟩ t
    · rw [max_eq_right (stripParameter_strictMono.monotone (le_of_not_ge h'))]
      exact hmid 0 ⟨by norm_num, zero_le_one⟩ t

/-- Same labelled coefficient class for every square in the physical
splice tolerance, without any index, compactness-of-solutions or energy
identity assumption. The order in the horizontal coordinate is output,
middle, input. -/
theorem exists_compact_signed_splice_radius (p : R.Matched)
    (hl : IsClosed R.lower) (hu : IsClosed R.upper) :
    ∃ ρ > (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∀ (w : C(Square, Target))
      (hw₀ : ∀ s, w (s, 0) ∈ R.lower) (hw₁ : ∀ s, w (s, 1) ∈ R.upper),
      (∀ t, w (0, t) = p.output.val t) → (∀ t, w (1, t) = p.input.val t) →
      dist w (p.preglue T) < ρ →
      signedSquareClass (stripLabels R.lower R.upper) false true w hw₀ hw₁ =
        p.left.polygonClass + p.right.polygonClass := by
  let m := R.transverse
  have := m.low_boundaryless
  have := m.high_boundaryless
  have := m.low_manifold
  have := m.high_manifold
  let j₀ := SmoothEmbedding.ofIsSmoothEmbedding m.low.embedding
    m.nondegenerate.1.isSmoothEmbedding
  let j₁ := SmoothEmbedding.ofIsSmoothEmbedding m.high.embedding
    m.nondegenerate.2.1.isSmoothEmbedding
  have h₀ : range j₀ = R.lower := by
    simpa only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support] using m.low_support
  have h₁ : range j₁ = R.upper := by
    simpa only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support] using m.high_support
  have hret : Nonempty (SquareNeighborhoodRetracts Target (Dart E → Vec3) R.lower R.upper) := by
    have hn₀ : R.lower.Nonempty := ⟨_, p.left.atLower 0⟩
    have hn₁ : R.upper.Nonempty := ⟨_, p.left.atUpper 0⟩
    let : Nonempty Target := ⟨p.output.val 0⟩
    let : Nonempty m.low.carrier := range_nonempty_iff_nonempty.mp (h₀.symm ▸ hn₀)
    let : Nonempty m.high.carrier := range_nonempty_iff_nonempty.mp (h₁.symm ▸ hn₁)
    have hr := nonempty_squareNeighborhoodRetracts_of_ambientEmbedding
      (cobordismFixedBoundary_sphereProductInclusion (Dart E)) j₀ j₁
    exact (congrArg₂ (fun A B : Set Target ↦
      Nonempty (SquareNeighborhoodRetracts Target (Dart E → Vec3) A B)) h₀ h₁) ▸ hr
  obtain ⟨ret⟩ := hret
  obtain ⟨ε, hε, hclass⟩ := exists_pos_signedClass_eq_sum_near_reference_sewn_clocks
    ret (show IsCompact (univ : Set Target) from isCompact_univ) hl hu
  refine ⟨ε / 4, by linarith only [hε], ?_⟩
  filter_upwards [clamped_physical_clocks p hε] with T hc
  obtain ⟨l, r, hleft, hright⟩ := hc
  intro w hw₀ hw₁ hout hin hnear
  let levels : Fin 2 → C(Square, Target) := ![p.left.map, p.right.map]
  let paths : Fin 3 → C(CI, Target) := ![p.output.val, p.chord.val, p.input.val]
  let seam : Fin 3 → CI := ![0, stripParameter 0, 1]
  have hlow (i : Fin 2) (s : CI) : levels i (s, 0) ∈ R.lower := by
    fin_cases i
    · exact p.left.atLower s
    · exact p.right.atLower s
  have hhigh (i : Fin 2) (s : CI) : levels i (s, 1) ∈ R.upper := by
    fin_cases i
    · exact p.left.atUpper s
    · exact p.right.atUpper s
  have ho (i : Fin 2) (t : CI) : levels i (0, t) = paths i.castSucc t := by
    fin_cases i
    · exact p.left.atOutput t
    · exact p.right.atOutput t
  have hi (i : Fin 2) (t : CI) : levels i (1, t) = paths i.succ t := by
    fin_cases i
    · exact p.left.atInput t
    · exact p.right.atInput t
  have hpiece (i : Fin 2) : ∃ k : Path (seam i.castSucc) (seam i.succ),
      ∀ s t, dist (p.preglue T (k s, t)) (levels i (s, t)) < ε / 2 := by
    fin_cases i
    · exact ⟨l, hleft⟩
    · exact ⟨r, hright⟩
  choose k hk using hpiece
  have hcompare (i : Fin 2) (s t : CI) : dist (w (k i s, t)) (levels i (s, t)) < ε := by
    refine (dist_triangle _ (p.preglue T (k i s, t)) _).trans_lt ?_
    have h := (ContinuousMap.dist_apply_le_dist
      (f := w) (g := p.preglue T) (k i s, t)).trans_lt hnear
    linarith only [h, hk i s t, hε]
  have he := hclass w hw₀ hw₁ (N := 1) paths hout hin levels
    (fun _ ↦ subset_univ _) hlow hhigh ho hi seam rfl rfl k hcompare
  rw [Fin.sum_univ_two] at he
  rw [continuation_polygonClass_eq_signedSquareClass p.left,
    continuation_polygonClass_eq_signedSquareClass p.right]
  exact he

end JainFirst.Unconditional.CompactCompositionCoverage

/-- info: 'JainFirst.Unconditional.CompactCompositionCoverage.exists_compact_signed_splice_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactCompositionCoverage.exists_compact_signed_splice_radius
