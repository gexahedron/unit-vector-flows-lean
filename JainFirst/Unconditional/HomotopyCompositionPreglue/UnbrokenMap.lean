module

public import JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedLimits
public import JainFirst.Unconditional.ContinuationChordMatching.Paper
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import all Mathlib.Basic.Real.Basic
import all Mathlib.Basic.Complex.Basic
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain

/-!
# Whole-square convergence on one already retained ordered extraction

UNCOMPILED SOURCE PROPOSAL. Complete the central level of the same original
packet P. If its count and concentration set are zero, accepted near-chord
estimates and finite complete-chord separation pin both entire tails to the
original endpoint paths. Individual native endpoint limits provide the
anchors; no uniform endpoint-tail assumption is supplied.

The output keeps exactly P.refinement.subsequence and P.centralMap. It has
no index conclusion. The limit's actual index and the final full-fibre/
composition application remain separate obligations; no blueprint action
or compiler acceptance is claimed here.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.HomotopyCompositionPreglue

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.NativeInterface.V2
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Unconditional.ContinuationChordMatching
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000

section FiniteSeparatedTails

/-- A private assembly lemma: the eventual near-finite-set estimate is
discharged from the original neck theorem in the public application below.
Each individual negative endpoint limit supplies its own anchor. -/
private theorem negative_tail_of_near_finite
    {X : Type} [MetricSpace X]
    (F : Set X) (hF : F.Finite) (x : X) (hx : x ∈ F)
    (f : ℕ → ℝ → X) (hc : ∀ n, Continuous (f n))
    (hEnd : ∀ n, Tendsto (f n) atBot (𝓝 x))
    (hNear : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ,
      s < 0 → R ≤ |s| → ∃ y ∈ F, dist (f n s) y < ε) :
    ∀ ε > 0, ∃ R > 0, ∀ᶠ n in atTop, ∀ s : ℝ,
      s ≤ -R → dist (f n s) x < ε := by
  intro ε hε
  obtain ⟨ρ, hρ, hSep⟩ := exists_pos_separation_of_finite hF
  let η := min ε (ρ / 3)
  have hη : 0 < η := lt_min hε (by positivity)
  have hηε : η ≤ ε := min_le_left _ _
  have hηρ : η ≤ ρ / 3 := min_le_right _ _
  have hSepη : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → 2 * η ≤ dist a b := by
    intro a ha b hb hab
    have h := hSep a ha b hb hab
    linarith
  obtain ⟨R₀, hR₀⟩ := hNear η hη
  refine ⟨max 1 R₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  filter_upwards [hR₀] with n hn
  intro s hs
  have hNegative (r : ℝ) (hr : r ≤ s) : r < 0 := by
    have hOne : (1 : ℝ) ≤ max 1 R₀ := le_max_left _ _
    linarith
  have hFar (r : ℝ) (hr : r ≤ s) : R₀ ≤ |r| := by
    rw [abs_of_neg (hNegative r hr)]
    have hBound : R₀ ≤ max 1 R₀ := le_max_right _ _
    linarith
  obtain ⟨y, hy, hys⟩ := hn s (hNegative s le_rfl) (hFar s le_rfl)
  obtain ⟨A, hA⟩ := eventually_atBot.mp
    (Metric.tendsto_nhds.mp (hEnd n) η hη)
  have hAnchor : dist (f n (min A s)) x < η :=
    hA (min A s) (min_le_left _ _)
  have hxy : x = y := eq_of_continuous_path_near (hc n)
    (min_le_right A s) hSepη
    (fun r hr ↦ hn r (hNegative r hr.2) (hFar r hr.2))
    hx hy hAnchor hys
  rw [← hxy] at hys
  exact hys.trans_le hηε

/-- The positive-tail version uses reflection only inside this elementary
proof; the retained native maps and extraction subsequence do not change. -/
private theorem positive_tail_of_near_finite
    {X : Type} [MetricSpace X]
    (F : Set X) (hF : F.Finite) (x : X) (hx : x ∈ F)
    (f : ℕ → ℝ → X) (hc : ∀ n, Continuous (f n))
    (hEnd : ∀ n, Tendsto (f n) atTop (𝓝 x))
    (hNear : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ,
      0 < s → R ≤ |s| → ∃ y ∈ F, dist (f n s) y < ε) :
    ∀ ε > 0, ∃ R > 0, ∀ᶠ n in atTop, ∀ s : ℝ,
      R ≤ s → dist (f n s) x < ε := by
  have hReflect : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ,
      s < 0 → R ≤ |s| → ∃ y ∈ F, dist (f n (-s)) y < ε := by
    intro ε hε
    obtain ⟨R, hR⟩ := hNear ε hε
    refine ⟨R, hR.mono fun n hn s hs hFar ↦ ?_⟩
    exact hn (-s) (neg_pos.mpr hs) (by simpa only [abs_neg] using hFar)
  have hNegative := negative_tail_of_near_finite F hF x hx
    (fun n s ↦ f n (-s)) (fun n ↦ (hc n).comp continuous_neg)
    (fun n ↦ (hEnd n).comp tendsto_neg_atBot_atTop) hReflect
  intro ε hε
  obtain ⟨R, hR, hTail⟩ := hNegative ε hε
  refine ⟨R, hR, hTail.mono fun n hn s hs ↦ ?_⟩
  simpa only [neg_neg] using hn (-s) (by linarith)

end FiniteSeparatedTails

section WholeSquare

variable {E₀ H M : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E₀ H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- This private topological assembly is applied only after both tails
have been proved from the original near-chord estimate. It also checks
the two actual compactification columns through the native endpoint laws. -/
private theorem maps_uniform_of_local_and_tails
    (w : ℕ → ContinuationStrip D lower upper input output)
    (v : ContinuationStrip D lower upper input output)
    (hLocal : TendstoLocallyUniformlyOn (fun n ↦ stripMap (w n).map)
      (stripMap v.map) atTop JainFirst.Floer.closedStrip)
    (hNeg : ∀ ε > 0, ∃ R > 0, ∀ᶠ n in atTop, ∀ s : ℝ,
      s ≤ -R → dist (slice (w n) s) output < ε)
    (hPos : ∀ ε > 0, ∃ R > 0, ∀ᶠ n in atTop, ∀ s : ℝ,
      R ≤ s → dist (slice (w n) s) input < ε) :
    TendstoUniformly (fun n t ↦ (w n).map t) (fun t ↦ v.map t) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
  have hThird : 0 < ε / 3 := by positivity
  obtain ⟨RN, _hRN, hN⟩ := hNeg (ε / 3) hThird
  obtain ⟨RP, _hRP, hP⟩ := hPos (ε / 3) hThird
  obtain ⟨AN, hAN⟩ := eventually_atBot.mp
    (Metric.tendsto_nhds.mp (tendsto_slice_atBot v) (ε / 3) hThird)
  obtain ⟨AP, hAP⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (tendsto_slice_atTop v) (ε / 3) hThird)
  let R := max RN (max RP (max (-AN) AP))
  have hRN : RN ≤ R := le_max_left _ _
  have hRP : RP ≤ R := (le_max_left RP _).trans (le_max_right RN _)
  have hRAN : -AN ≤ R :=
    (le_max_left (-AN) AP).trans ((le_max_right RP _).trans (le_max_right RN _))
  have hRAP : AP ≤ R :=
    (le_max_right (-AN) AP).trans ((le_max_right RP _).trans (le_max_right RN _))
  let Q : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (0 : ℝ) 1
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQstrip : Q ⊆ JainFirst.Floer.closedStrip := fun _ h ↦ h.2
  have hCentral : TendstoUniformlyOn (fun n ↦ stripMap (w n).map)
      (stripMap v.map) atTop Q :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hQ).mp
      (hLocal.mono hQstrip)
  filter_upwards [hN, hP, Metric.tendstoUniformlyOn_iff.mp hCentral (ε / 3) hThird]
    with n hn hp hc
  rintro ⟨r, t⟩
  rcases JainFirst.Unconditional.ContinuationBreakingPreglue.chordInterval_cases r
    with hr | hr | ⟨s, rfl⟩
  · subst r
    rw [v.atOutput, (w n).atOutput, dist_self]
    exact hε
  · subst r
    rw [v.atInput, (w n).atInput, dist_self]
    exact hε
  · by_cases hLeft : s ≤ -R
    · have hUn : dist ((w n).map (stripParameter s, t)) (output t) < ε / 3 :=
        (ContinuousMap.dist_apply_le_dist (f := slice (w n) s) (g := output) t).trans_lt
          (hn s (by linarith))
      have hVn : dist (v.map (stripParameter s, t)) (output t) < ε / 3 :=
        (ContinuousMap.dist_apply_le_dist (f := slice v s) (g := output) t).trans_lt
          (hAN s (by linarith))
      calc
        dist (v.map (stripParameter s, t)) ((w n).map (stripParameter s, t)) ≤
            dist (v.map (stripParameter s, t)) (output t) +
              dist (output t) ((w n).map (stripParameter s, t)) := dist_triangle _ _ _
        _ < ε / 3 + ε / 3 := add_lt_add hVn (by simpa only [dist_comm] using hUn)
        _ < ε := by linarith
    by_cases hRight : R ≤ s
    · have hUp : dist ((w n).map (stripParameter s, t)) (input t) < ε / 3 :=
        (ContinuousMap.dist_apply_le_dist (f := slice (w n) s) (g := input) t).trans_lt
          (hp s (by linarith))
      have hVp : dist (v.map (stripParameter s, t)) (input t) < ε / 3 :=
        (ContinuousMap.dist_apply_le_dist (f := slice v s) (g := input) t).trans_lt
          (hAP s (by linarith))
      calc
        dist (v.map (stripParameter s, t)) ((w n).map (stripParameter s, t)) ≤
            dist (v.map (stripParameter s, t)) (input t) +
              dist (input t) ((w n).map (stripParameter s, t)) := dist_triangle _ _ _
        _ < ε / 3 + ε / 3 := add_lt_add hVp (by simpa only [dist_comm] using hUp)
        _ < ε := by linarith
    have hIn : (s, (t : ℝ)) ∈ Q :=
      ⟨⟨(not_le.mp hLeft).le, (not_le.mp hRight).le⟩, t.property⟩
    have hMiddle : dist (v.map (stripParameter s, t))
        ((w n).map (stripParameter s, t)) < ε / 3 := by
      simpa only [stripMap, chordParameter_coe] using hc (s, (t : ℝ)) hIn
    exact hMiddle.trans (by linarith)

end WholeSquare

section OriginalSelected

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E)
  (p b : HilbertParameters) (forward : Bool)

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge
local notation "hUp" => JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "A" => retainedData hQ W p s b
local notation "Track" =>
  NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a
local notation "Upper" => JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "Target" => CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)
local notation "BoundedTarget" => cylindricalCompactPerturbationRegion edge WB

private local instance sameExtractionTraceAtlas :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

private local instance sameExtractionTraceManifold :
    IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable
  (K : NativeCylindricalSelectedComparison.Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E)) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (c : HilbertParameters)
  (T : SelectedOrderedThresholds hQ W s p b forward K c)
  {i : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E)) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordFinish)
    (JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s))}
  {o : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E)) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart)
    (JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s))}

local notation "Native" =>
  ContinuationStrip (K.family.data c) (Track forward) (fun _ ↦ Upper) i.val o.val

/-- Complete the same already retained ordered packet and prove convergence
on the entire compactified square along its original strict subsequence.

Every native solution and threshold/packet field is original. The only
additional hypotheses are the literal single-level/count and concentration
equalities for P. No index, convergence, endpoint-tail or finite-native-fibre
premise is supplied. The actual limit index remains a separate obligation. -/
theorem selectedOrderedPacket_uniformlyConverges
    (he : edge ∉ s) (u : ℕ → Native) {B : ℝ}
    (hB : ∀ n, (u n).energy ≤ B)
    (P : SelectedOrderedPacket hQ W s p b forward K c T u B)
    (hCount : P.count = 0) (hConcentration : P.concentration = ∅) :
    ∃ v : Native,
      (∀ z ∈ JainFirst.Floer.closedStrip, stripMap v.map z = P.centralMap z) ∧
      TendstoUniformly (fun n t ↦ (u (P.refinement.subsequence n)).map t)
        (fun t ↦ v.map t) atTop := by
  let : Subsingleton (Fin (P.count + 1)) := by
    rw [hCount]
    exact ⟨fun i j ↦ Fin.ext
      ((Nat.lt_one_iff.mp i.isLt).trans (Nat.lt_one_iff.mp j.isLt).symm)⟩
  have hCentre (j : Fin (P.count + 1)) (n : ℕ) :
      P.refinement.centre j n = 0 := by
    have hj : j = P.refinement.zeroIndex :=
      Subsingleton.elim (α := Fin (P.count + 1)) j P.refinement.zeroIndex
    rw [hj]
    exact P.refinement.literal_zero n
  obtain ⟨C, hMatched⟩ := cylindrical_exists_matchedLevelChain hQ W s p b K c he
    (selectedMoving_levels hQ W s he p b forward K c)
    (selectedMoving_autonomous hQ W s he p b forward K)
    u hB P.refinement P.central P.residual P.budget
  have hZero : (0 : Fin (P.count + 1)) = P.refinement.zeroIndex :=
    Subsingleton.elim (α := Fin (P.count + 1)) (0 : Fin (P.count + 1)) P.refinement.zeroIndex
  have hLast : Fin.last P.count = P.refinement.zeroIndex :=
    Subsingleton.elim (α := Fin (P.count + 1)) (Fin.last P.count) P.refinement.zeroIndex
  have hOutput : C.central.outChord.val = o.val := by
    simpa only [MatchedLevelChain.outPath, dite_eq_left hZero] using hMatched.1
  have hInput : C.central.inChord.val = i.val := by
    simpa only [MatchedLevelChain.inPath, dite_eq_left hLast] using hMatched.2.1
  let v : Native :=
    { map := C.central.strip.map
      atOutput := fun t ↦ (C.central.strip.atOutput t).trans
        (congrArg (fun γ : C(ChordInterval, Target) ↦ γ t) hOutput)
      atInput := fun t ↦ (C.central.strip.atInput t).trans
        (congrArg (fun γ : C(ChordInterval, Target) ↦ γ t) hInput)
      atLower := C.central.strip.atLower
      atUpper := C.central.strip.atUpper
      smooth := C.central.strip.smooth
      equation := C.central.strip.equation
      finiteEnergy := C.central.strip.finiteEnergy }
  have hAgree : ∀ z ∈ JainFirst.Floer.closedStrip, stripMap v.map z = P.centralMap z := by
    intro z hz
    exact C.central.agrees z ⟨hz, by simp [hConcentration, physicalPunctures]⟩
  have hLocal : TendstoLocallyUniformlyOn
      (fun n ↦ stripMap (u (P.refinement.subsequence n)).map)
      (stripMap v.map) atTop JainFirst.Floer.closedStrip := by
    obtain ⟨_, _, _, _, hValues, _⟩ := P.central
    have hValues' : TendstoLocallyUniformlyOn
        (fun n ↦ stripMap (u (P.refinement.subsequence n)).map)
        P.centralMap atTop JainFirst.Floer.closedStrip := by
      simpa [hConcentration, physicalPunctures] using hValues
    exact hValues'.congr_right (fun z hz ↦ (hAgree z hz).symm)
  have hf : (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)).IsNondegenerate :=
    (cylindricalTraceAmbientForm_isSymplectic.prod
      (sphereProductForm_isSymplectic (RemainingDart edge))).isNondegenerate
  have hNear (positive : Bool) :
      ∀ ε > 0, ∃ R₀ : ℝ, ∀ᶠ n in atTop, ∀ r : ℝ,
        (if positive then 0 < r else r < 0) → R₀ ≤ |r| →
        ∃ x : HamiltonianChord A
          (Track forward (if positive then chordFinish else chordStart)) Upper,
          dist (slice (u (P.refinement.subsequence n)) r) x.val < ε := by
    intro ε hε
    obtain ⟨ε₀, hε₀, hEsc⟩ :=
      retained_cylindrical_escaping_limits G φ edge hQ W s p b forward K c positive
    obtain ⟨R₀, hR₀⟩ := eventually_slice_near_chord (r := if positive then 1 else 0) hf
      (selectedMoving_autonomous hQ W s he p b forward K positive)
      (isCompact_cylindricalCompactPerturbationRegion edge WB) positive
      (by
        cases positive with
        | false =>
          simpa using selected_cylindrical_exact_endpoint_ray
            G φ edge hRef Up hUp hR WB s a A forward K c false
        | true =>
          simpa using selected_cylindrical_exact_endpoint_ray
            G φ edge hRef Up hUp hR WB s a A forward K c true)
      hε₀
      (by
        intro w a' ha B' hA
        obtain ⟨σ, Z, limit, hσ, _, _, hMass, hLimit⟩ := hEsc hε₀ le_rfl w a' ha hA
        exact ⟨σ, Z, limit, hσ, hMass, hLimit⟩)
      u hB P.refinement.centre P.refinement.zeroIndex
      P.refinement.literal_zero P.residual ε hε
    refine ⟨R₀, hR₀.mono fun n hn r hr hFar ↦ ?_⟩
    exact hn r hr (fun j ↦ by simpa only [hCentre, sub_zero] using hFar)
  let FN : Set C(ChordInterval, Target) :=
    range (fun x : HamiltonianChord A (Track forward chordStart) Upper ↦ x.val)
  let FP : Set C(ChordInterval, Target) :=
    range (fun x : HamiltonianChord A (Track forward chordFinish) Upper ↦ x.val)
  have hFN : FN.Finite := by
    let : Finite (HamiltonianChord A (Track forward chordStart) Upper) :=
      retained_cylindrical_tail_finite_chords hQ W s p b K he false
    exact Set.finite_range _
  have hFP : FP.Finite := by
    let : Finite (HamiltonianChord A (Track forward chordFinish) Upper) :=
      retained_cylindrical_tail_finite_chords hQ W s p b K he true
    exact Set.finite_range _
  have hNearN : ∀ ε > 0, ∃ R₀ : ℝ, ∀ᶠ n in atTop, ∀ r : ℝ,
      r < 0 → R₀ ≤ |r| →
      ∃ x ∈ FN, dist (slice (u (P.refinement.subsequence n)) r) x < ε := by
    intro ε hε
    obtain ⟨R₀, hR₀⟩ := hNear false ε hε
    refine ⟨R₀, hR₀.mono fun n hn r hr hFar ↦ ?_⟩
    obtain ⟨x, hx⟩ := hn r hr hFar
    exact ⟨x.val, ⟨x, rfl⟩, hx⟩
  have hNearP : ∀ ε > 0, ∃ R₀ : ℝ, ∀ᶠ n in atTop, ∀ r : ℝ,
      0 < r → R₀ ≤ |r| →
      ∃ x ∈ FP, dist (slice (u (P.refinement.subsequence n)) r) x < ε := by
    intro ε hε
    obtain ⟨R₀, hR₀⟩ := hNear true ε hε
    refine ⟨R₀, hR₀.mono fun n hn r hr hFar ↦ ?_⟩
    obtain ⟨x, hx⟩ := hn r hr hFar
    exact ⟨x.val, ⟨x, rfl⟩, hx⟩
  have hNeg := negative_tail_of_near_finite FN hFN o.val ⟨o, rfl⟩
    (fun n ↦ slice (u (P.refinement.subsequence n)))
    (fun n ↦ continuous_slice _) (fun n ↦ tendsto_slice_atBot _) hNearN
  have hPos := positive_tail_of_near_finite FP hFP i.val ⟨i, rfl⟩
    (fun n ↦ slice (u (P.refinement.subsequence n)))
    (fun n ↦ continuous_slice _) (fun n ↦ tendsto_slice_atTop _) hNearP
  exact ⟨v, hAgree, maps_uniform_of_local_and_tails
    (fun n ↦ u (P.refinement.subsequence n)) v hLocal hNeg hPos⟩

/-- Literal selected-packet adoption. The chooser is evaluated only at
the original T, sequence and energy proof; no extraction is recalled.
This theorem still makes no assertion about the limit's index. -/
theorem selectedOrderedPacket_selected_uniformlyConverges
    (he : edge ∉ s) (u : ℕ → Native) {B : ℝ}
    (hB : ∀ n, (u n).energy ≤ B) :
    let P := selectedOrderedPacket hQ W s p b forward K c T u hB
    P.count = 0 → P.concentration = ∅ →
    ∃ v : Native,
      (∀ z ∈ JainFirst.Floer.closedStrip, stripMap v.map z = P.centralMap z) ∧
      TendstoUniformly (fun n t ↦ (u (P.refinement.subsequence n)).map t)
        (fun t ↦ v.map t) atTop := by
  let P := selectedOrderedPacket hQ W s p b forward K c T u hB
  exact fun hCount hConcentration ↦
    selectedOrderedPacket_uniformlyConverges hQ W s p b forward K c T
      he u hB P hCount hConcentration

end OriginalSelected

end JainFirst.Unconditional.HomotopyCompositionPreglue

