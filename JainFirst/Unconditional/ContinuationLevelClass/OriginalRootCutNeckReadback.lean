module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootCutLevelWindows
public import JainFirst.Unconditional.ContinuationLevelClass.BubbleFreeClassReadout

/-! Uniform full-slice readback outside the actual root-cut windows.
The final processed forest exposes precisely its original roots. Their
full circles or signed rectangles fit inside fixed level windows, so
the exterior estimate controls every transverse point in each neck. -/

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
  {δ₀ δ : ℝ} {NSeed N L₀ : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ NSeed} {P : PhysicalAffinePacking u δ N}
  {Q₀ : FrozenPayloadPackingTrimmed data site loRoot hiRoot K' P₀}
  {Q : FrozenPayloadPackingTrimmed data site loRoot hiRoot K' P}
  {R : FrozenPayloadTrimmedPackingRetains Q₀ Q}
  {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}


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

/-- Outside the fixed original level windows, the final continuous
complement is uniformly close to the entire original transverse path,
including both boundary points. The error is the one already carried
by the constructed forest state. -/
theorem exterior_slice_closeness_away_from_level_windows :
    ∃ R₀ > (0:ℝ),∀ Rwin ≥ R₀,∀ᶠ n in atTop,
      ∀ x : ℝ,
      (∀ k : Fin L₀,Rwin ≤ |x-a k (R.select (σ n))|) →
        dist (originalCompactifiedSlice (S.square n) x)
          (originalCompactifiedSlice (u (P.subsequence (σ n))).map x) ≤
            S.error n := by
  classical
  obtain ⟨R₀,hR₀,hCuts⟩ := S.root_cuts_inside_original_level_windows
  refine ⟨R₀,hR₀,?_⟩
  intro Rwin hRwin
  filter_upwards [hCuts Rwin hRwin,S.exterior] with n hn hExterior
  intro x hFar
  rw [ContinuousMap.dist_le (S.error_nonneg n)]
  intro t
  let z : ℂ := ⟨x,(t:ℝ)⟩
  have hStrip : L z ∈ Floer.closedStrip := t.property
  have hOutside : ∀ j,
      (j ∈ (Finset.univ : Finset (Fin N)) ∧
        ∀ parent,T.forest.IsParent parent j →
          parent ∉ (Finset.univ : Finset (Fin N))) →
      z ∉ originalForestPhysicalCut actual σ S.radius j n := by
    intro j hj hz
    have hRoot : T.forest.parent j = none := by
      cases hp : T.forest.parent j with
      | none => rfl
      | some entry =>
        exact (hj.2 entry.1 ⟨entry.2,hp⟩ (Finset.mem_univ _)).elim
    have hNear := hn j hRoot z hz
    have hAway := hFar (level (Q.root j))
    change |x-a (level (Q.root j)) (R.select (σ n))| < Rwin at hNear
    exact (not_lt_of_ge hAway) hNear
  have hPoint := hExterior z hStrip hOutside
  have hT : chordParameter (t:ℝ) = t :=
    projIcc_of_mem zero_le_one t.property
  change dist (S.square n (stripParameter x,t))
    ((u (P.subsequence (σ n))).map (stripParameter x,t)) ≤ S.error n
  change dist (S.square n (stripParameter x,chordParameter (t:ℝ)))
    ((u (P.subsequence (σ n))).map
      (stripParameter x,chordParameter (t:ℝ))) ≤ S.error n at hPoint
  simpa only [hT] using hPoint

end CoefficientForestCutState
end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.CoefficientForestCutState.exterior_slice_closeness_away_from_level_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.CoefficientForestCutState.exterior_slice_closeness_away_from_level_windows
