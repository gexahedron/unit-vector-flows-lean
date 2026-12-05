module

public import JainFirst.Pairwise.NativeSelectedStageCompactnessConcentration
public import JainFirst.Pairwise.NativeSelectedStageProfileConvergenceIndex

/-!
# Actual original index-one selected-stage convergence

The genuine retained index and sharp physical budget first construct one
empty-concentration selected profile. The native topology attachment then
converges the original shifted representatives to that exact filled map.
Its unchanged retained index is one, so the original regular quotient limit
is isolated and the selected unshifted quotient sequence is eventually
that same orbit. No compactness, energy cutoff or singleton-selection
premise is supplied.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageCompactness

open Floer Floer.V4 NativeInterface.V2 GraphCoefficients NativeSelectedStageConvergence
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

attribute [local instance] JainFirst.Pairwise.nativeSelectedStageEnergyBoundExponentInst

/-- Every original proper-stage index-one nonstationary sequence has one
actual empty-concentration selected limit at the original family and weight.
The same profile, source subsequence and centres witness original native
representative convergence, quotient convergence and eventual equality in
the original quotient. All source and limit energies are exactly equal. -/
theorem ordinaryStage_indexOne_native_convergence
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw) :
    ∃ χ > (0 : ℝ), ∀ (stage : Finset E) (hs : stage ≠ ∅)
      (input output : mixedStageChord G (P.data stage) stage)
      (u : ℕ → Strip (P.data stage) input output),
      (∀ n, (fderiv ℝ (selectedSection G φ P hw hs (u n)).chart.sectionMap 0).index = 1) →
      ∀ hu : ∀ n, (u n).Nonstationary,
      ∃ (σ : ℕ → ℕ) (c : ℕ → ℝ) (p : ActualStageSelectedProfile G (u ∘ σ) c χ)
        (v : Strip (P.data stage) input output) (hv : v.Nonstationary),
        StrictMono σ ∧ p.concentration = ∅ ∧ output = p.output ∧ p.input = input ∧
        v.map = p.strip.map ∧ (∀ n, (u n).energy = (u 0).energy) ∧
        v.energy = (u 0).energy ∧
        (fderiv ℝ (selectedSection G φ P hw hs v).chart.sectionMap 0).index = 1 ∧
        Tendsto (fun n ↦ (u (σ n)).longitudinalShift (c n)) atTop (𝓝 v) ∧
        Tendsto (fun n ↦ stripPoint (P.data stage) input output ⟨u (σ n), hu (σ n)⟩)
          atTop (𝓝 (stripPoint (P.data stage) input output ⟨v, hv⟩)) ∧
        IsOpen ({stripPoint (P.data stage) input output ⟨v, hv⟩} :
          Set (Floer.StripModuli input output)) ∧
        ∀ᶠ n in atTop, stripPoint (P.data stage) input output ⟨u (σ n), hu (σ n)⟩ =
          stripPoint (P.data stage) input output ⟨v, hv⟩ := by
  obtain ⟨χ, hχ, hExtract⟩ := ordinaryStage_indexOne_single_selected G φ P hw hRegular
  refine ⟨χ, hχ, ?_⟩
  intro stage hs input output u hk hu
  obtain ⟨σ, c, p, hσ, hConstant, hZ, hOut, hIn, _, _, _, hSmall⟩ :=
    hExtract stage hs input output u hk hu
  obtain ⟨v, hv, hMap, hEnergy, hIndex, hStrip, hIsolated, hEventually⟩ :=
    ordinaryStage_indexOne_singleProfile_eventually_constant G φ P hw hRegular hs
      (u ∘ σ) (fun n ↦ hk (σ n)) (fun n ↦ hu (σ n)) p hZ hSmall
  have hQuotient :
      Tendsto (fun n ↦ stripPoint (P.data stage) input output ⟨u (σ n), hu (σ n)⟩)
        atTop (𝓝 (stripPoint (P.data stage) input output ⟨v, hv⟩)) :=
    (tendsto_const_nhds : Tendsto
      (fun _ : ℕ ↦ stripPoint (P.data stage) input output ⟨v, hv⟩) atTop
      (𝓝 (stripPoint (P.data stage) input output ⟨v, hv⟩))).congr'
        (Filter.Eventually.mono hEventually fun _ hn ↦ hn.symm)
  exact ⟨σ, c, p, v, hv, hσ, hZ, hOut, hIn, hMap, hConstant,
    hEnergy.trans (hConstant (σ 0)), hIndex, hStrip, hQuotient, hIsolated, hEventually⟩

end JainFirst.Pairwise.NativeSelectedStageCompactness
