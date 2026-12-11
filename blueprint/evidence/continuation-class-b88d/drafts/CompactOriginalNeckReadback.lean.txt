module

public import JainFirst.Unconditional.ContinuationLevelClass.NativeNeckCloseness
public import JainFirst.Unconditional.ContinuationLevelClass.BubbleFreeClassReadout
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedLevelExistence
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAllSiteExtraction

/-!
# Original compact neck readback for the same completed level packet

The fixed compact branes, autonomous end completeness, exact endpoint
rays and finite complete chord sets provide all three original neck
estimates. The supplied W and matched chain C are retained. The second
theorem transports the estimates through the literal packing clock and
any later strict selector; it does not remove or replace punctures.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.StripCompactness JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.ContinuationRemovable
  JainFirst.Unconditional.ContinuationChordMatching JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 800000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)

variable {Pminus Pplus : StripData (sphereProductForm (Dart E))}
  (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input : HamiltonianChord Pplus L₀ L₁} {output : HamiltonianChord Pminus L₀ L₁}
  {u : ℕ → ContinuationStrip (F.family.data b)
    (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val}
  {δc δe B χ : ℝ}

/-- All original necks of the supplied compact matched chain are
uniformly close to their literal full chords for every large fixed cut. -/
theorem compact_original_eventually_necks
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hLLN : LimitLevelsComplete (ContinuationData.ofStripData Pminus)
      (fun _ ↦ L₀) (fun _ ↦ L₁) Pminus Pminus L₀ L₁ L₀ L₁)
    (hLLP : LimitLevelsComplete (ContinuationData.ofStripData Pplus)
      (fun _ ↦ L₀) (fun _ ↦ L₁) Pplus Pplus L₀ L₁ L₀ L₁)
    (hFinN : Finite (HamiltonianChord Pminus L₀ L₁))
    (hFinP : Finite (HamiltonianChord Pplus L₀ L₁))
    (hB : ∀ n,(u n).energy ≤ B)
    (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ)
    (C : MatchedLevelChain (compactForestSignedEnd Pminus Pplus)
      (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ)
      u W.ordered δc δe B χ W.centralPunctures W.centralLimit)
    (hMatch : C.Matched) (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ > (0:ℝ),∀ Rwin ≥ R₀,∀ᶠ n in atTop,
      (∀ j : Fin W.length,
        W.ordered.centre j.castSucc n+Rwin ≤ W.ordered.centre j.succ n-Rwin) ∧
      (∀ x ≤ W.ordered.centre 0 n-Rwin,
        dist (originalCompactifiedSlice (u (W.ordered.subsequence n)).map x) output.val < ε) ∧
      (∀ x ≥ W.ordered.centre (Fin.last W.length) n+Rwin,
        dist (originalCompactifiedSlice (u (W.ordered.subsequence n)).map x) input.val < ε) ∧
      (∀ (j : Fin W.length) x,
        x ∈ Icc (W.ordered.centre j.castSucc n+Rwin) (W.ordered.centre j.succ n-Rwin) →
        dist (originalCompactifiedSlice (u (W.ordered.subsequence n)).map x)
          (C.inPath j.castSucc) < ε) := by
  obtain ⟨Bl,hMl,hBl,hCl,hLagl,hrl⟩ := hL
  obtain ⟨Bu,hMu,hBu,hCu,hLagu,hru⟩ := hU
  have := hMl
  have := hMu
  have := hBl
  have := hBu
  have := hCl
  have := hCu
  have hc₀ : IsClosed L₀ := by
    rw [← hrl]
    exact (isCompact_range hLagl.isImmersion.contMDiff.continuous).isClosed
  have hc₁ : IsClosed L₁ := by
    rw [← hru]
    exact (isCompact_range hLagu.isImmersion.contMDiff.continuous).isClosed
  exact matchedChain_eventually_original_neck_closeness (hΩ).isNondegenerate
    (compactForestSignedEnd Pminus Pplus) (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ)
    (fun positive ↦ by
      cases positive
      · exact hLLN
      · exact hLLP)
    (fun _ ↦ isCompact_univ)
    (fun positive ↦ by
      obtain ⟨δ,hδ,h⟩ :=
        compact_selected_escaping_limits F b hLagl hLagu hc₀ hc₁ hrl hru positive
      refine ⟨δ,hδ,?_⟩
      intro w a ha A hA
      obtain ⟨σ,Z,v,hσ,-,-,hconc,hlim⟩ := h hδ le_rfl w a ha hA
      exact ⟨σ,Z,v,hσ,hconc,hlim⟩)
    (rN := 0) (rP := 1)
    (by simpa only [compactForestSignedEnd] using
      compact_selected_exact_endpoint_ray (L₀ := L₀) (L₁ := L₁) F b false)
    (by simpa only [compactForestSignedEnd] using
      compact_selected_exact_endpoint_ray (L₀ := L₀) (L₁ := L₁) F b true)
    (fun positive ↦ by
      cases positive
      · exact hFinN
      · exact hFinP)
    u hB W.ordered W.escapingResidual C hMatch ε hε

/-- The same complete-chord estimates on the exact actual packing clock,
including any further strict forest or root-junction selection. -/
theorem compact_packing_eventually_original_necks
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hLLN : LimitLevelsComplete (ContinuationData.ofStripData Pminus)
      (fun _ ↦ L₀) (fun _ ↦ L₁) Pminus Pminus L₀ L₁ L₀ L₁)
    (hLLP : LimitLevelsComplete (ContinuationData.ofStripData Pplus)
      (fun _ ↦ L₀) (fun _ ↦ L₁) Pplus Pplus L₀ L₁ L₀ L₁)
    (hFinN : Finite (HamiltonianChord Pminus L₀ L₁))
    (hFinP : Finite (HamiltonianChord Pplus L₀ L₁))
    (hB : ∀ n,(u n).energy ≤ B)
    (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ)
    (A : CompactActualForestPacking W)
    (C : MatchedLevelChain (compactForestSignedEnd Pminus Pplus)
      (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ)
      u W.ordered δc δe B χ W.centralPunctures W.centralLimit)
    (hMatch : C.Matched) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ > (0:ℝ),∀ Rwin ≥ R₀,∀ᶠ n in atTop,
      (∀ j : Fin W.length,
        W.ordered.centre j.castSucc (A.τ (A.retains.select (σ n)))+Rwin ≤
          W.ordered.centre j.succ (A.τ (A.retains.select (σ n)))-Rwin) ∧
      (∀ x ≤ W.ordered.centre 0 (A.τ (A.retains.select (σ n)))-Rwin,
        dist (originalCompactifiedSlice (u (A.packing.subsequence (σ n))).map x) output.val < ε) ∧
      (∀ x ≥ W.ordered.centre (Fin.last W.length) (A.τ (A.retains.select (σ n)))+Rwin,
        dist (originalCompactifiedSlice (u (A.packing.subsequence (σ n))).map x) input.val < ε) ∧
      (∀ (j : Fin W.length) x,
        x ∈ Icc
          (W.ordered.centre j.castSucc (A.τ (A.retains.select (σ n)))+Rwin)
          (W.ordered.centre j.succ (A.τ (A.retains.select (σ n)))-Rwin) →
        dist (originalCompactifiedSlice (u (A.packing.subsequence (σ n))).map x)
          (C.inPath j.castSucc) < ε) := by
  let κ : ℕ → ℕ := A.τ ∘ A.retains.select ∘ σ
  have hκ : StrictMono κ := A.strict.comp (A.retains.select_strict.comp hσ)
  obtain ⟨R₀,hR₀,hNeck⟩ := compact_original_eventually_necks F b
    hL hU hLLN hLLP hFinN hFinP hB W C hMatch ε hε
  refine ⟨R₀,hR₀,?_⟩
  intro Rwin hRwin
  have hTaken := hκ.tendsto_atTop.eventually (hNeck Rwin hRwin)
  simpa only [κ,A.sequence_exact,Function.comp_apply] using hTaken

end JainFirst.Unconditional.ContinuationLevelClass

#print axioms JainFirst.Unconditional.ContinuationLevelClass.compact_original_eventually_necks
#print axioms JainFirst.Unconditional.ContinuationLevelClass.compact_packing_eventually_original_necks
