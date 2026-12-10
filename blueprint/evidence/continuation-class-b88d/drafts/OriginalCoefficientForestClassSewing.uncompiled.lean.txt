module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootCutNeckReadback
public import JainFirst.Unconditional.ContinuationLevelClass.ContinuousComplementCutReadings
public import JainFirst.Unconditional.ContinuationLevelClass.ContinuousSquareClassSewing

/-! Exact coefficient-class sewing of a completed original forest.
Whole filled-level convergence and original matched neck readings are
the remaining analytic inputs. The class sum follows from the actual
constructed cut state and the continuous-square sewing theorem. -/

@[expose] public noncomputable section

open CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology BigOperators

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer Floer.V4 StripCompactness ContinuationBubbles StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

local notation "CI" => ChordInterval
local notation "Sq" => CI × CI
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

variable {E H M Wret ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Wret] [NormedSpace ℝ Wret]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lo hi : Set M} {loRoot hiRoot : ι → Set M} {lower upper : CI → Set M} {input output : C(CI,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {data : ι → ContinuationData form} {site : ι → R2}
  {filled : ι → M} {K' : ι → Set M}
  {δ₀ δ : ℝ} {NSeed N NLevel : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ NSeed} {P : PhysicalAffinePacking u δ N}
  {Q₀ : FrozenPayloadPackingTrimmed data site loRoot hiRoot K' P₀}
  {Q : FrozenPayloadPackingTrimmed data site loRoot hiRoot K' P}
  {R : FrozenPayloadTrimmedPackingRetains Q₀ Q}
  {level : ι → Fin (NLevel+1)} {a : Fin (NLevel+1) → ℕ → ℝ}


namespace CoefficientForestCutState

variable {actual : FrozenPayloadPackingActualMaps level a R}
  {T : OriginalRescaledMatchedBubbleTrees P
    (fun z ↦ ⟨data z,site z,loRoot z,hiRoot z,filled z⟩)}
  {hLo : ∀ r,loRoot r ⊆ lo} {hHi : ∀ r,hiRoot r ⊆ hi}
  {hOriginalLo : ∀ n x,(u n).map (x,0) ∈ lo}
  {hOriginalHi : ∀ n x,(u n).map (x,1) ∈ hi}
  {σ : ℕ → ℕ}
  (S : CoefficientForestCutState actual T hLo hHi hOriginalLo hOriginalHi
    Finset.univ σ)

variable [LocallyCompactSpace M]

/-- The exact class of the same original sequence is the sum of the
same filled-level classes and the original frozen-node coefficient
classes. This consumes the actual fully constructed forest state.

The analytic inputs keep whole filled-body convergence and the original
neck estimates separate. No equation is imposed on the continuous
complement, and no new image confinement or class identity is assumed. -/
theorem original_class_eq_levels_add_nodes_on_strict_refinement
    (ret : SquareNeighborhoodRetracts M Wret lo hi)
    (hClosedLo : IsClosed lo) (hClosedHi : IsClosed hi)
    (chords : Fin (NLevel+2) → C(CI,M))
    (hOut : chords 0 = output)
    (hIn : chords (Fin.last (NLevel+1)) = input)
    (v : Fin (NLevel+1) → C(Sq,M))
    (hvLo : ∀ i x,v i (x,0) ∈ lo)
    (hvHi : ∀ i x,v i (x,1) ∈ hi)
    (hvOut : ∀ i t,v i (0,t) = chords i.castSucc t)
    (hvIn : ∀ i t,v i (1,t) = chords i.succ t)
    (hMono : ∀ n,Monotone (fun i ↦ a i (R.select (σ n))))
    (hBody : ∀ i,TendstoLocallyUniformlyOn
      (fun n (z : R2) ↦ stripMap (S.square n)
        (z.1+a i (R.select (σ n)),z.2))
      (stripMap (v i)) atTop Floer.closedStrip)
    (hOriginalNeck : ∀ ε > (0:ℝ),∃ R₀ > (0:ℝ),
      ∀ Rwin ≥ R₀,∀ᶠ n in atTop,
      (∀ j : Fin NLevel,
        a j.castSucc (R.select (σ n))+Rwin ≤
          a j.succ (R.select (σ n))-Rwin) ∧
      (∀ x ≤ a 0 (R.select (σ n))-Rwin,
        dist (originalCompactifiedSlice (u (P.subsequence (σ n))).map x)
          output < ε) ∧
      (∀ x ≥ a (Fin.last NLevel) (R.select (σ n))+Rwin,
        dist (originalCompactifiedSlice (u (P.subsequence (σ n))).map x)
          input < ε) ∧
      (∀ (j : Fin NLevel) x,
        x ∈ Icc (a j.castSucc (R.select (σ n))+Rwin)
          (a j.succ (R.select (σ n))-Rwin) →
        dist (originalCompactifiedSlice (u (P.subsequence (σ n))).map x)
          (chords j.castSucc.succ) < ε)) :
    ∃ τ : ℕ → ℕ,StrictMono τ ∧ ∀ᶠ n in atTop,
      signedSquareClass (stripLabels lo hi) false true
        (u (P.subsequence (σ (τ n)))).map
        (hOriginalLo (P.subsequence (σ (τ n))))
        (hOriginalHi (P.subsequence (σ (τ n)))) =
      (∑ i,signedSquareClass (stripLabels lo hi) false true
        (v i) (hvLo i) (hvHi i)) +
      ∑ j,T.coefficientNodeClass hLo hHi j := by
  classical
  have hBodySlice : ∀ Rwin ε : ℝ,0 < ε → ∀ᶠ n in atTop,
      ∀ i x,x ∈ Icc (-Rwin) Rwin →
        dist (originalCompactifiedSlice (S.square n)
          (x+a i (R.select (σ n))))
          (originalCompactifiedSlice (v i) x) < ε := by
    intro Rwin ε hε
    exact Filter.eventually_all.2 fun i ↦
      original_fixed_body_slice_closeness S.square (v i)
        (fun n ↦ a i (R.select (σ n))) (hBody i) Rwin ε hε
  have hFixed := fixed_cut_readings_of_body_and_original_necks
    (fun n ↦ originalCompactifiedSlice (u (P.subsequence (σ n))).map)
    (fun n ↦ originalCompactifiedSlice (S.square n))
    (fun i ↦ originalCompactifiedSlice (v i))
    (fun i n ↦ a i (R.select (σ n)))
    output input (fun j ↦ chords j.castSucc.succ)
    hMono S.error S.error_zero
    S.exterior_slice_closeness_away_from_level_windows
    hBodySlice hOriginalNeck
  have hFullOut : ∀ n t,S.square n (0,t) = output t := by
    intro n t
    exact (S.ends n t).1.trans ((u (P.subsequence (σ n))).atOutput t)
  have hFullIn : ∀ n t,S.square n (1,t) = input t := by
    intro n t
    exact (S.ends n t).2.trans ((u (P.subsequence (σ n))).atInput t)
  obtain ⟨τ,hτ,hClass⟩ :=
    continuous_square_signedClass_on_strict_refinement_of_original_cut_readings
      ret hClosedLo hClosedHi S.square S.lower_mem S.upper_mem
      hFullOut hFullIn chords hOut hIn v hvLo hvHi hvOut hvIn
      (fun i n ↦ a i (R.select (σ n))) hFixed
  refine ⟨τ,hτ,?_⟩
  filter_upwards [hClass] with n hn
  calc
    signedSquareClass (stripLabels lo hi) false true
        (u (P.subsequence (σ (τ n)))).map
        (hOriginalLo (P.subsequence (σ (τ n))))
        (hOriginalHi (P.subsequence (σ (τ n)))) =
        signedSquareClass (stripLabels lo hi) false true
          (S.square (τ n)) (S.lower_mem (τ n)) (S.upper_mem (τ n)) +
          ∑ j,T.coefficientNodeClass hLo hHi j := S.class_eq (τ n)
    _ = (∑ i,signedSquareClass (stripLabels lo hi) false true
          (v i) (hvLo i) (hvHi i)) +
          ∑ j,T.coefficientNodeClass hLo hHi j := by rw [hn]

end CoefficientForestCutState
end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.CoefficientForestCutState.original_class_eq_levels_add_nodes_on_strict_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.CoefficientForestCutState.original_class_eq_levels_add_nodes_on_strict_refinement
