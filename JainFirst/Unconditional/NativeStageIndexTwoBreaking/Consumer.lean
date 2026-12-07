module

public import JainFirst.Unconditional.NativeStageIndexTwoBreaking.Main

/-!
# Independent original-action consumer

The statement below spells out the original proper-stage index-two action
without asking its caller for a constructed breaking record, an index sum,
profile nonstationarity or any convergence conclusion.  The caller supplies
arbitrary already retained profiles, centres and source subsequence.  The
output exposes the literal full chords and heterogeneous equality of the
retargeted strips, the original breaking relation and its same-centre local
value/all-chart-jet witnesses, and the actual retained derivative indices
and native quotient isolation of the resulting levels.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeStageIndexTwoBreaking.Consumer

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.NativeInterface.V2 GraphCoefficients
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.OrderedLevels
  JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedSection
  JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

attribute [local instance] JainFirst.Pairwise.nativeSelectedStageEnergyBoundExponentInst

/-- Full original-action consumption, including the particular retained
centres witnessing convergence.  The hypotheses contain no part of the
target breaking, level-count, index-additivity or quotient-isolation result. -/
theorem original_action_on_arbitrary_retained_profiles
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
    {stage : Finset E} (hs : stage ≠ ∅)
    {input output : mixedStageChord G (P.data stage) stage}
    (u : ℕ → Strip (P.data stage) input output)
    (hk : ∀ n,
      (fderiv ℝ (selectedSection G φ P hw hs (u n)).chart.sectionMap 0).index = 2)
    (hu : ∀ n, (u n).Nonstationary)
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    (hLevels : OrderedLevelsAlong (P.data stage) G.vertexConstraint (edgeStage stage)
      χ u σ c (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap))
    (hZ : ∀ i, (p i).concentration = ∅) :
    ∃ (b : BrokenStrip input output) (hLength : b.length = N),
      (∀ i, b.chord i.succ = (p (Fin.cast hLength i)).input) ∧
      (∀ i, b.chord i.castSucc = (p (Fin.cast hLength i)).output) ∧
      (∀ i, HEq (b.level i) (p (Fin.cast hLength i)).strip) ∧
      StripConvergesWithoutBubbles (u ∘ σ) b ∧
      (∀ i j, i < j → Tendsto
        (fun n ↦ c (Fin.cast hLength j) n - c (Fin.cast hLength i) n) atTop atTop) ∧
      (∀ i, let f := fun n (z : ℝ × ℝ) ↦
          stripMap (u (σ n)).map (z.1 + c (Fin.cast hLength i) n, z.2)
        let g := stripMap (b.level i).map
        TendstoLocallyUniformlyOn f g atTop JainFirst.Floer.closedStrip ∧
        ∀ x (K : Set (ℝ × ℝ)), IsCompact K →
          K ⊆ JainFirst.Floer.closedStrip ∩ g ⁻¹' (extChartAt (sphereProductModel (Dart E)) x).source → ∀ k,
          TendstoUniformlyOn
            (fun n ↦ iteratedFDerivWithin ℝ k
              (extChartAt (sphereProductModel (Dart E)) x ∘ f n) JainFirst.Floer.closedStrip)
            (iteratedFDerivWithin ℝ k
              (extChartAt (sphereProductModel (Dart E)) x ∘ g) JainFirst.Floer.closedStrip) atTop K) ∧
      (b.length = 1 ∨ b.length = 2) ∧
      (b.length = 1 → ∀ i,
        (fderiv ℝ (selectedSection G φ P hw hs (b.level i)).chart.sectionMap 0).index = 2) ∧
      (b.length = 2 → ∀ i,
        (fderiv ℝ (selectedSection G φ P hw hs (b.level i)).chart.sectionMap 0).index = 1 ∧
        IsOpen ({stripPoint (P.data stage) (b.chord i.succ) (b.chord i.castSucc)
          ⟨b.level i, b.nonstationary i⟩} :
            Set (JainFirst.Floer.StripModuli (b.chord i.succ) (b.chord i.castSucc)))) := by
  obtain ⟨B, hCount, hSingle, hDouble⟩ :=
    exists_indexTwo_retained_breaking G φ P hw hRegular hs u hk hu p hLevels hZ
  exact ⟨B.chain, B.length_eq, B.input_eq, B.output_eq, B.level_heq,
    RetainedProfileBreaking.converges G φ B, B.centres_ordered,
    B.level_convergence, hCount, hSingle, hDouble⟩

end JainFirst.Unconditional.NativeStageIndexTwoBreaking.Consumer
