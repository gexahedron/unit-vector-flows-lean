module

public import JainFirst.Pairwise.NativeSelectedStageCompactnessConvergence
public import JainFirst.Pairwise.NativeSelectedStageIsolatedIndex
import all JainFirst.Floer.IsolatedStripCore
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# Finiteness of the complete original proper-stage isolated fibre

Every isolated orbit of the same regular retained member has full index one.
The actual selected-profile compactness theorem therefore applies to any
sequence of representatives in the complete original isolated carrier.
Its original quotient subsequence is eventually constant, contradicting
injectivity of any sequence of distinct orbits. This proves finiteness of
the whole fibre with no energy cutoff, finite subcarrier, prescribed cover,
compactness hypothesis or index-additivity hypothesis.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageCompactness

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 NativeSelectedStageQuotient
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

attribute [local instance] JainFirst.Pairwise.nativeSelectedStageEnergyBoundExponentInst

/-- The complete original isolated translation-quotient fibre is finite
at every proper stage of the same retained regular member and weight.
All analytic extraction, concentration and breaking exclusion, original
quotient convergence and isolated-limit arguments are constructed. -/
theorem retainedRegular_selectedStage_isolated_finite
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
    {stage : Finset E} (hs : stage ≠ ∅)
    (input output : mixedStageChord G (P.data stage) stage) :
    Finite (IsolatedStrip input output) := by
  classical
  obtain ⟨_, _, hConvergence⟩ := ordinaryStage_indexOne_native_convergence G φ P hw hRegular
  by_contra hFinite
  let : Infinite (IsolatedStrip input output) := not_finite_iff_infinite.mp hFinite
  let f : ℕ ↪ IsolatedStrip input output := Infinite.natEmbedding _
  let rep (n : ℕ) : {u : Strip (P.data stage) input output // u.Nonstationary} :=
    Quotient.out (f n).val
  let u (n : ℕ) : Strip (P.data stage) input output := (rep n).val
  have hu (n : ℕ) : (u n).Nonstationary := (rep n).property
  have hPoint (n : ℕ) : stripPoint (P.data stage) input output ⟨u n, hu n⟩ = (f n).val :=
    Quotient.out_eq _
  have hIsolated (n : ℕ) :
      IsOpen ({stripPoint (P.data stage) input output ⟨u n, hu n⟩} :
        Set (Floer.StripModuli input output)) := by
    rw [hPoint]
    exact (f n).property
  have hOne (n : ℕ) :
      (fderiv ℝ (selectedSection G φ P hw hs (u n)).chart.sectionMap 0).index = 1 := by
    have hD : fderiv ℝ (selectedSection G φ P hw hs (u n)).chart.sectionMap 0 =
        (selectedSection G φ P hw hs (u n)).linearization :=
      (selectedSection G φ P hw hs (u n)).hasFDerivAt.fderiv
    rw [hD]
    exact selectedStage_index_one_of_isolated G φ P hw hs (u n) (hu n)
      (hRegular stage hs input output (u n) (hu n)) (hIsolated n)
  obtain ⟨σ, _, _, v, hv, hσ, _, _, _, _, _, _, _, _, _, _, hEventually⟩ :=
    hConvergence stage hs input output u hOne hu
  have hEventually' : ∀ᶠ n in atTop,
      (f (σ n)).val = stripPoint (P.data stage) input output ⟨v, hv⟩ := by
    filter_upwards [hEventually] with n hn
    exact (hPoint (σ n)).symm.trans hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 hEventually'
  have he : f (σ N) = f (σ (N + 1)) :=
    Subtype.ext ((hN N le_rfl).trans (hN (N + 1) (Nat.le_succ N)).symm)
  exact (Nat.ne_of_lt (hσ (Nat.lt_succ_self N))) (f.injective he)

end JainFirst.Pairwise.NativeSelectedStageCompactness
