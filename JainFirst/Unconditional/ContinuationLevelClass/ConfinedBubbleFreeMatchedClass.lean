module

public import JainFirst.Unconditional.ContinuationLevelClass.BubbleFreeClassReadout
public import JainFirst.Unconditional.ContinuationLevelClass.NativeNeckCloseness
public import JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView
import all JainFirst.Floer.CompactStripShift
import all JainFirst.Floer.StripBreakPhysicalCuts
import all JainFirst.Unconditional.ContinuationEndWindowPassage.ZeroLimit

/-!
# Concentration-free class conservation on the original confined carrier

The target need not be compact. The same compact confinement set contains
all original maps, and closedness plus the actual retained convergence
puts every completed level in that set, including its full chord paths.
The original moving lower track is preserved analytically; only its
coefficient view uses the already supplied common fixed label. Matching
and neck control are applied before widening that label.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.StripCompactness
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.EquationPassage
  JainFirst.Unconditional.ContinuationRemovable JainFirst.Unconditional.ContinuationChordMatching
  JainFirst.Unconditional.ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

local notation "CI" => ChordInterval
local notation "R2" => (ℝ × ℝ)

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {L₀ L₁ : Set M} {input output : C(CI, M)}

private def withFullPaths {x y x' y' : C(CI, M)}
    (w : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) x y)
    (hx : x = x') (hy : y = y') :
    ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) x' y' := by
  subst x'
  subst y'
  exact w

@[simp] private theorem withFullPaths_map {x y x' y' : C(CI, M)}
    (w : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) x y)
    (hx : x = x') (hy : y = y') : (withFullPaths w hx hy).map = w.map := by
  subst x'
  subst y'
  rfl

@[simp] private theorem withFullPaths_class {x y x' y' : C(CI, M)}
    (w : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) x y)
    (hx : x = x') (hy : y = y') : (withFullPaths w hx hy).polygonClass = w.polygonClass := by
  subst x'
  subst y'
  rfl


/-- Physical confinement of a continuous compactified map includes both
complete chord paths: they are limits of its finite longitudinal reads. -/
theorem compactified_range_subset_of_closed_of_physical
    {K : Set M} (hK : IsClosed K) (f : C(CI × CI, M))
    (hf : ∀ z ∈ closedStrip, stripMap f z ∈ K) : range f ⊆ K := by
  rintro _ ⟨⟨s,t⟩,rfl⟩
  have hfinite (a : ℝ) : f (stripParameter a,t) ∈ K := by
    simpa only [stripMap, chordParameter, projIcc_of_mem zero_le_one t.property] using hf (a,t) t.property
  rcases param_cases s with rfl | rfl | ⟨a,rfl⟩
  · exact hK.mem_of_tendsto
      (f.continuous.continuousAt.tendsto.comp
        (stripParameter_tendsto_atBot.prodMk_nhds tendsto_const_nhds))
      (Eventually.of_forall hfinite)
  · exact hK.mem_of_tendsto
      (f.continuous.continuousAt.tendsto.comp
        (stripParameter_tendsto_atTop.prodMk_nhds tendsto_const_nhds))
      (Eventually.of_forall hfinite)
  · exact hfinite a

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {lower : CI → Set M} {low high K : Set M}

/-- The actual matched chain, with empty concentration sets, conserves its
whole integral class on one further original strict subsequence. The
ambient and the fixed coefficient labels may be noncompact. Every level
and both full outer chords are retained, and the original moving analytic
trace is used for all neck and compactness arguments. -/
theorem matchedConfined_eventually_coefficientClass_of_no_punctures
    (ret : SquareNeighborhoodRetracts M W low high)
    (hK : IsCompact K) (hClosed₀ : IsClosed low) (hClosed₁ : IsClosed high)
    (hLower : ∀ s, lower s ⊆ low)
    (hf : form.IsNondegenerate) (ends : Bool → StripData form)
    (endLow target : Bool → Set M) (hEndLower : ∀ b, endLow b ⊆ low)
    (hLLE : ∀ b, LimitLevelsComplete (ContinuationData.ofStripData (ends b)) (fun _ ↦ endLow b)
      (fun _ ↦ high) (ends b) (ends b) (endLow b) high (endLow b) high)
    (htarget : ∀ b, IsCompact (target b))
    (hEsc : ∀ b : Bool, ∃ ε₀ > 0, ∀ (w : ℕ → ContinuationStrip D lower (fun _ ↦ high) input output)
      (a : ℕ → ℝ), Tendsto a atTop (if b then atTop else atBot) → ∀ {A : ℝ},
      (∀ n, (w n).energy ≤ A) →
      ∃ (τ : ℕ → ℕ) (Z : Finset R2) (v : ℂ → M), StrictMono τ ∧
        (∀ z ∈ Z, ∀ ρ > 0, ∀ᶠ n in atTop,
          ε₀ ≤ ∫ q in relativeBall z ρ, continuationDensity D (w (τ n)).map (q + (a (τ n), 0))) ∧
        NativeEscapingLimit (ends b) (endLow b) high (target b)
          (fun n ↦ shiftedComplexMap (w (τ n)) (a (τ n))) Z v)
    {rN rP : ℝ}
    (hRayN : Iic rN ⊆ exactEndpointLocus D (ends false) lower (fun _ ↦ high) (endLow false) high)
    (hRayP : Ici rP ⊆ exactEndpointLocus D (ends true) lower (fun _ ↦ high) (endLow true) high)
    (hfinite : ∀ b, Finite (HamiltonianChord (ends b) (endLow b) high))
    (u : ℕ → ContinuationStrip D lower (fun _ ↦ high) input output)
    (huK : ∀ n, range (u n).map ⊆ K) {B : ℝ} (hB : ∀ n, (u n).energy ≤ B)
    {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ} {F : ContinuationCentreFamily Pred N}
    (S : OrderedCentreRefinement F) {δc δe χ : ℝ} {Zc : Finset ℂ} {vc : R2 → M}
    (hres : ∀ W : Set R2, IsCompact W → W ⊆ closedStrip → ∀ a : ℕ → ℝ,
      (∀ i, Tendsto (fun n ↦ |a n - S.centre i n|) atTop atTop) →
      Tendsto (fun n ↦ continuationNativeWindowMass u W (S.subsequence n) (a n)) atTop (𝓝 0))
    (C : MatchedLevelChain ends endLow (fun _ ↦ high) target u S δc δe B χ Zc vc)
    (hMatch : C.Matched) (hZc : Zc = ∅)
    (hZe : ∀ i : {i : Fin (N + 1) // i ≠ S.zeroIndex}, (C.level i).Z = ∅) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ᶠ n in atTop, (coefficientView hLower (u (S.subsequence (τ n)))).polygonClass =
        ∑ i : Fin (N + 1), if h : i = S.zeroIndex then
          (coefficientView hLower C.central.strip).polygonClass
        else (coefficientView (fun _ ↦ hEndLower (C.level ⟨i,h⟩).sign)
          (C.level ⟨i,h⟩).strip.toContinuation).polygonClass := by
  classical
  let ch : Fin (N + 2) → C(CI, M) := Fin.cases output C.inPath
  have hout : ch 0 = output := rfl
  have hin' (i : Fin (N + 1)) : ch i.succ = C.inPath i := rfl
  have hout' (i : Fin (N + 1)) : ch i.castSucc = C.outPath i := by
    refine Fin.cases hMatch.1.symm (fun j ↦ ?_) i
    rw [show j.succ.castSucc = j.castSucc.succ from Fin.ext rfl, hin']
    exact hMatch.2.2 j
  have hin : ch (Fin.last (N + 1)) = input := (hin' (Fin.last N)).trans hMatch.2.1
  let Piece (i : Fin (N + 1)) := Σ e : ContinuationData form,
    ContinuationStrip e (fun _ ↦ low) (fun _ ↦ high) (ch i.succ) (ch i.castSucc)
  let central (i : Fin (N + 1)) (hi : i = S.zeroIndex) : Piece i :=
    ⟨D, withFullPaths (coefficientView hLower C.central.strip)
      (by simpa only [MatchedLevelChain.inPath, dite_eq_left hi] using (hin' i).symm)
      (by simpa only [MatchedLevelChain.outPath, dite_eq_left hi] using (hout' i).symm)⟩
  let escaping (i : Fin (N + 1)) (hi : i ≠ S.zeroIndex) : Piece i :=
    ⟨ContinuationData.ofStripData (ends (C.level ⟨i, hi⟩).sign),
      withFullPaths (coefficientView (fun _ ↦ hEndLower (C.level ⟨i,hi⟩).sign)
        (C.level ⟨i,hi⟩).strip.toContinuation)
        (by simpa only [MatchedLevelChain.inPath, dite_eq_right hi] using (hin' i).symm)
        (by simpa only [MatchedLevelChain.outPath, dite_eq_right hi] using (hout' i).symm)⟩
  let q (i : Fin (N + 1)) : Piece i :=
    if hi : i = S.zeroIndex then central i hi else escaping i hi
  let e (i : Fin (N + 1)) := (q i).1
  let U (i : Fin (N + 1)) :
      ContinuationStrip (e i) (fun _ ↦ low) (fun _ ↦ high) (ch i.succ) (ch i.castSucc) := (q i).2
  -- Expose the actual map and literal class despite the equality casts
  -- of the endpoint paths.
  have hClass (i : Fin (N + 1)) : (U i).polygonClass =
      if h : i = S.zeroIndex then (coefficientView hLower C.central.strip).polygonClass
      else (coefficientView (fun _ ↦ hEndLower (C.level ⟨i,h⟩).sign)
        (C.level ⟨i,h⟩).strip.toContinuation).polygonClass := by
    by_cases hi : i = S.zeroIndex
    · rw [dite_eq_left hi]
      have hq : q i = central i hi := dite_eq_left hi
      exact (congrArg (fun A : Piece i ↦ A.2.polygonClass) hq).trans
        (by simp only [central, withFullPaths_class])
    · rw [dite_eq_right hi]
      have hq : q i = escaping i hi := dite_eq_right hi
      exact (congrArg (fun A : Piece i ↦ A.2.polygonClass) hq).trans
        (by simp only [escaping, withFullPaths_class, Strip.toContinuation_polygonClass])
  have hMap (i : Fin (N + 1)) : (U i).map =
      if h : i = S.zeroIndex then C.central.strip.map
      else (C.level ⟨i, h⟩).strip.map := by
    by_cases hi : i = S.zeroIndex
    · rw [dite_eq_left hi]
      have hq : q i = central i hi := dite_eq_left hi
      exact (congrArg (fun A : Piece i ↦ A.2.map) hq).trans
        (by simp only [central, withFullPaths_map, coefficientView])
    · rw [dite_eq_right hi]
      have hq : q i = escaping i hi := dite_eq_right hi
      exact (congrArg (fun A : Piece i ↦ A.2.map) hq).trans
        (by simp only [escaping, withFullPaths_map, coefficientView, Strip.toContinuation_map])
  have hValue (i : Fin (N + 1)) :
      TendstoLocallyUniformlyOn
        (fun n (z : R2) ↦ stripMap (u (S.subsequence n)).map (z.1 + S.centre i n, z.2))
        (stripMap (U i).map) atTop closedStrip := by
    by_cases hi : i = S.zeroIndex
    · obtain ⟨-, -, -, -, hVal, -⟩ := C.central.level
      have hV : TendstoLocallyUniformlyOn (fun n ↦ stripMap (u (S.subsequence n)).map) vc
          atTop closedStrip := by
        simpa only [hZc, physicalPunctures, Finset.image_empty, Finset.coe_empty, compl_empty, inter_univ] using hVal
      have hAgrees (z : R2) (hz : z ∈ closedStrip) : stripMap C.central.strip.map z = vc z := by
        apply C.central.agrees
        simpa only [hZc, physicalPunctures, Finset.image_empty, Finset.coe_empty, sdiff_empty] using hz
      have hV' := hV.congr_right (fun z hz ↦ (hAgrees z hz).symm)
      rw [hMap i, dite_eq_left hi]
      simpa only [hi, S.literal_zero, add_zero, Prod.mk.eta] using hV'
    · let j : {i : Fin (N + 1) // i ≠ S.zeroIndex} := ⟨i,hi⟩
      obtain ⟨-, hVal, -⟩ := native_escaping_real_readout
        (fun n ↦ u (S.subsequence n)) (S.centre i) (C.level j).profile.limit
      have hV : TendstoLocallyUniformlyOn
          (fun n ↦ stripMap (compactStripShift (S.centre i n) (u (S.subsequence n)).map))
          (realRead (C.level j).v) atTop closedStrip := by
        simpa only [hZe j, realUnpunctured, Finset.coe_empty, sdiff_empty, realRead] using hVal
      have hAgrees (z : R2) (hz : z ∈ closedStrip) :
          stripMap (C.level j).strip.map z = realRead (C.level j).v z := by
        apply (C.level j).agrees
        simpa only [hZe j, Finset.coe_empty, sdiff_empty] using hz
      have hV' := hV.congr_right (fun z hz ↦ (hAgrees z hz).symm)
      rw [hMap i, dite_eq_right hi]
      exact hV'.congr (fun n z _ ↦ stripMap_compactStripShift (S.centre i n) (u (S.subsequence n)).map z)
  have hfixed (ε : ℝ) (hε : 0 < ε) : ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀,
      ∀ᶠ n in atTop, OriginalLongitudinalCutReading (fun n ↦ originalCompactifiedSlice (u (S.subsequence n)).map)
        (fun i ↦ originalCompactifiedSlice (U i).map) S.centre output input
        (fun i ↦ ch i.castSucc.succ) n R ε := by
    obtain ⟨R₀,h₀,hNear⟩ := matchedChain_eventually_original_neck_closeness hf
      ends endLow (fun _ ↦ high) target hLLE htarget hEsc hRayN hRayP hfinite
      u hB S hres C hMatch ε hε
    refine ⟨R₀, h₀, fun R hR ↦ ?_⟩
    have hBodies := eventually_all.2 (fun i ↦ original_fixed_body_slice_closeness
      (fun n ↦ (u (S.subsequence n)).map) (U i).map (S.centre i) (hValue i) R ε hε)
    filter_upwards [hNear R hR, hBodies] with n hN hBody
    exact ⟨hN.1, hBody, hN.2.1, hN.2.2.1, fun i s hs ↦ by
      rw [hin']
      exact hN.2.2.2 i s hs⟩
  have hUK (i : Fin (N + 1)) : range (U i).map ⊆ K := by
    apply compactified_range_subset_of_closed_of_physical hK.isClosed
    intro z hz
    exact hK.isClosed.mem_of_tendsto ((hValue i).tendsto_at hz)
      (Eventually.of_forall (fun n ↦ huK (S.subsequence n) ⟨_,rfl⟩))
  obtain ⟨τ,hτ,hcls⟩ :=
    fixedPair_polygonClass_on_strict_refinement_of_original_cut_readings ret
      hK hClosed₀ hClosed₁ (fun n ↦ coefficientView hLower (u (S.subsequence n)))
      (fun n ↦ huK (S.subsequence n)) ch hout hin e U hUK S.centre hfixed
  exact ⟨τ,hτ, by simpa only [hClass] using hcls⟩

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.compactified_range_subset_of_closed_of_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.compactified_range_subset_of_closed_of_physical

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.matchedConfined_eventually_coefficientClass_of_no_punctures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.matchedConfined_eventually_coefficientClass_of_no_punctures
