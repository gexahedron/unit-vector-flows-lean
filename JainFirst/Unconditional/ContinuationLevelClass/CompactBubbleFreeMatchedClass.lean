module

public import JainFirst.Unconditional.ContinuationLevelClass.BubbleFreeClassReadout
public import JainFirst.Unconditional.ContinuationLevelClass.NativeNeckCloseness
public import JainFirst.Floer.SignedSquareEmbeddedRetracts
import all JainFirst.Floer.CompactStripShift
import all JainFirst.Unconditional.ContinuationEndWindowPassage.ZeroLimit

/-!
# Actual bubble-free fixed-pair class sum

The existing matched chain is retained. In this branch its selected
concentration sets are empty. Hence the original thick-window convergence
really holds on each full closed strip window; the original ordered-level
residual data already give the genuine neck estimates. No one of those
estimates or any class equality is postulated.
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

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  [CompactSpace M] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- For an actual concentration-free matched fixed compact chain, the
native source class equals the sum on one further original subsequence.
The autonomous summands are literally their ordinary strip classes. -/
theorem matchedFixedCompact_eventually_polygonClass_of_no_punctures
    (ret : SquareNeighborhoodRetracts M W L₀ L₁) (hClosed₀ : IsClosed L₀) (hClosed₁ : IsClosed L₁)
    (hf : form.IsNondegenerate) (ends : Bool → StripData form) (target : Bool → Set M)
    (hLLE : ∀ b, LimitLevelsComplete (ContinuationData.ofStripData (ends b)) (fun _ ↦ L₀)
      (fun _ ↦ L₁) (ends b) (ends b) L₀ L₁ L₀ L₁)
    (htarget : ∀ b, IsCompact (target b))
    (hEsc : ∀ b : Bool, ∃ ε₀ > 0, ∀ (w : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
      (a : ℕ → ℝ), Tendsto a atTop (if b then atTop else atBot) → ∀ {A : ℝ},
      (∀ n, (w n).energy ≤ A) →
      ∃ (τ : ℕ → ℕ) (Z : Finset R2) (v : ℂ → M), StrictMono τ ∧
        (∀ z ∈ Z, ∀ ρ > 0, ∀ᶠ n in atTop,
          ε₀ ≤ ∫ q in relativeBall z ρ, continuationDensity D (w (τ n)).map (q + (a (τ n), 0))) ∧
        NativeEscapingLimit (ends b) L₀ L₁ (target b)
          (fun n ↦ shiftedComplexMap (w (τ n)) (a (τ n))) Z v)
    {rN rP : ℝ}
    (hRayN : Iic rN ⊆ exactEndpointLocus D (ends false) (fun _ ↦ L₀) (fun _ ↦ L₁) L₀ L₁)
    (hRayP : Ici rP ⊆ exactEndpointLocus D (ends true) (fun _ ↦ L₀) (fun _ ↦ L₁) L₀ L₁)
    (hfinite : ∀ b, Finite (HamiltonianChord (ends b) L₀ L₁))
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output) {B : ℝ} (hB : ∀ n, (u n).energy ≤ B)
    {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ} {F : ContinuationCentreFamily Pred N}
    (S : OrderedCentreRefinement F) {δc δe χ : ℝ} {Zc : Finset ℂ} {vc : R2 → M}
    (hres : ∀ W : Set R2, IsCompact W → W ⊆ closedStrip → ∀ a : ℕ → ℝ,
      (∀ i, Tendsto (fun n ↦ |a n - S.centre i n|) atTop atTop) →
      Tendsto (fun n ↦ continuationNativeWindowMass u W (S.subsequence n) (a n)) atTop (𝓝 0))
    (C : MatchedLevelChain ends (fun _ ↦ L₀) (fun _ ↦ L₁) target u S δc δe B χ Zc vc)
    (hMatch : C.Matched) (hZc : Zc = ∅)
    (hZe : ∀ i : {i : Fin (N + 1) // i ≠ S.zeroIndex}, (C.level i).Z = ∅) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ᶠ n in atTop, (u (S.subsequence (τ n))).polygonClass =
        ∑ i : Fin (N + 1), if h : i = S.zeroIndex then C.central.strip.polygonClass
          else (C.level ⟨i, h⟩).strip.polygonClass := by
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
    ContinuationStrip e (fun _ ↦ L₀) (fun _ ↦ L₁) (ch i.succ) (ch i.castSucc)
  let central (i : Fin (N + 1)) (hi : i = S.zeroIndex) : Piece i :=
    ⟨D, withFullPaths C.central.strip
      (by simpa only [MatchedLevelChain.inPath, dite_eq_left hi] using (hin' i).symm)
      (by simpa only [MatchedLevelChain.outPath, dite_eq_left hi] using (hout' i).symm)⟩
  let escaping (i : Fin (N + 1)) (hi : i ≠ S.zeroIndex) : Piece i :=
    ⟨ContinuationData.ofStripData (ends (C.level ⟨i, hi⟩).sign),
      withFullPaths (C.level ⟨i,hi⟩).strip.toContinuation
        (by simpa only [MatchedLevelChain.inPath, dite_eq_right hi] using (hin' i).symm)
        (by simpa only [MatchedLevelChain.outPath, dite_eq_right hi] using (hout' i).symm)⟩
  let q (i : Fin (N + 1)) : Piece i :=
    if hi : i = S.zeroIndex then central i hi else escaping i hi
  let e (i : Fin (N + 1)) := (q i).1
  let U (i : Fin (N + 1)) :
      ContinuationStrip (e i) (fun _ ↦ L₀) (fun _ ↦ L₁) (ch i.succ) (ch i.castSucc) := (q i).2
  -- Expose the actual map and literal class despite the equality casts
  -- of the endpoint paths.
  have hClass (i : Fin (N + 1)) : (U i).polygonClass =
      if h : i = S.zeroIndex then C.central.strip.polygonClass
      else (C.level ⟨i, h⟩).strip.polygonClass := by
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
        (by simp only [central, withFullPaths_map])
    · rw [dite_eq_right hi]
      have hq : q i = escaping i hi := dite_eq_right hi
      exact (congrArg (fun A : Piece i ↦ A.2.map) hq).trans
        (by simp only [escaping, withFullPaths_map, Strip.toContinuation_map])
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
      ends (fun _ ↦ L₀) (fun _ ↦ L₁) target hLLE htarget hEsc hRayN hRayP hfinite
      u hB S hres C hMatch ε hε
    refine ⟨R₀, h₀, fun R hR ↦ ?_⟩
    have hBodies := eventually_all.2 (fun i ↦ original_fixed_body_slice_closeness
      (fun n ↦ (u (S.subsequence n)).map) (U i).map (S.centre i) (hValue i) R ε hε)
    filter_upwards [hNear R hR, hBodies] with n hN hBody
    exact ⟨hN.1, hBody, hN.2.1, hN.2.2.1, fun i s hs ↦ by
      rw [hin']
      exact hN.2.2.2 i s hs⟩
  obtain ⟨τ,hτ,hcls⟩ :=
    fixedPair_polygonClass_on_strict_refinement_of_original_cut_readings ret (K := univ)
      isCompact_univ hClosed₀ hClosed₁ (fun n ↦ u (S.subsequence n)) (fun _ ↦ subset_univ _)
      ch hout hin e U (fun _ ↦ subset_univ _) S.centre hfixed
  exact ⟨τ,hτ, by simpa only [hClass] using hcls⟩

/-- The actual compact smooth boundary labels give the necessary
neighborhood retracts and closedness, rather than postulating these
for the original comparison. -/
theorem matchedFixedCompact_eventually_polygonClass_of_no_punctures_of_embedded_labels
    {E₀ H₀ N₀ E₁ H₁ N₁ : Type}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
    {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
    [TopologicalSpace N₀] [CompactSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
    [TopologicalSpace N₁] [CompactSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : IsSmoothEmbedding I₀ I ∞ j₀) (hj₁ : IsSmoothEmbedding I₁ I ∞ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hf : form.IsNondegenerate) (ends : Bool → StripData form) (target : Bool → Set M)
    (hLLE : ∀ b, LimitLevelsComplete (ContinuationData.ofStripData (ends b)) (fun _ ↦ L₀)
      (fun _ ↦ L₁) (ends b) (ends b) L₀ L₁ L₀ L₁)
    (htarget : ∀ b, IsCompact (target b))
    (hEsc : ∀ b : Bool, ∃ ε₀ > 0, ∀ (w : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
      (a : ℕ → ℝ), Tendsto a atTop (if b then atTop else atBot) → ∀ {A : ℝ},
      (∀ n, (w n).energy ≤ A) →
      ∃ (τ : ℕ → ℕ) (Z : Finset R2) (v : ℂ → M), StrictMono τ ∧
        (∀ z ∈ Z, ∀ ρ > 0, ∀ᶠ n in atTop,
          ε₀ ≤ ∫ q in relativeBall z ρ, continuationDensity D (w (τ n)).map (q + (a (τ n), 0))) ∧
        NativeEscapingLimit (ends b) L₀ L₁ (target b)
          (fun n ↦ shiftedComplexMap (w (τ n)) (a (τ n))) Z v)
    {rN rP : ℝ}
    (hRayN : Iic rN ⊆ exactEndpointLocus D (ends false) (fun _ ↦ L₀) (fun _ ↦ L₁) L₀ L₁)
    (hRayP : Ici rP ⊆ exactEndpointLocus D (ends true) (fun _ ↦ L₀) (fun _ ↦ L₁) L₀ L₁)
    (hfinite : ∀ b, Finite (HamiltonianChord (ends b) L₀ L₁))
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output) {B : ℝ} (hB : ∀ n, (u n).energy ≤ B)
    {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ} {F : ContinuationCentreFamily Pred N}
    (S : OrderedCentreRefinement F) {δc δe χ : ℝ} {Zc : Finset ℂ} {vc : R2 → M}
    (hres : ∀ W : Set R2, IsCompact W → W ⊆ closedStrip → ∀ a : ℕ → ℝ,
      (∀ i, Tendsto (fun n ↦ |a n - S.centre i n|) atTop atTop) →
      Tendsto (fun n ↦ continuationNativeWindowMass u W (S.subsequence n) (a n)) atTop (𝓝 0))
    (C : MatchedLevelChain ends (fun _ ↦ L₀) (fun _ ↦ L₁) target u S δc δe B χ Zc vc)
    (hMatch : C.Matched) (hZc : Zc = ∅)
    (hZe : ∀ i : {i : Fin (N + 1) // i ≠ S.zeroIndex}, (C.level i).Z = ∅) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ᶠ n in atTop, (u (S.subsequence (τ n))).polygonClass =
        ∑ i : Fin (N + 1), if h : i = S.zeroIndex then C.central.strip.polygonClass
          else (C.level ⟨i, h⟩).strip.polygonClass := by
  obtain ⟨m, ⟨ret⟩⟩ := exists_squareNeighborhoodRetracts_of_smoothEmbedding hj₀ hj₁
  have ret' : SquareNeighborhoodRetracts M (EuclideanSpace ℝ (Fin m)) L₀ L₁ := by
    rw [hL₀, hL₁]
    exact ret
  have hClosed₀ : IsClosed L₀ := by
    rw [hL₀]
    exact (isCompact_range hj₀.contMDiff.continuous).isClosed
  have hClosed₁ : IsClosed L₁ := by
    rw [hL₁]
    exact (isCompact_range hj₁.contMDiff.continuous).isClosed
  exact matchedFixedCompact_eventually_polygonClass_of_no_punctures ret' hClosed₀ hClosed₁
    hf ends target hLLE htarget hEsc hRayN hRayP hfinite u hB S hres C hMatch hZc hZe

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.matchedFixedCompact_eventually_polygonClass_of_no_punctures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.matchedFixedCompact_eventually_polygonClass_of_no_punctures

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.matchedFixedCompact_eventually_polygonClass_of_no_punctures_of_embedded_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.matchedFixedCompact_eventually_polygonClass_of_no_punctures_of_embedded_labels
