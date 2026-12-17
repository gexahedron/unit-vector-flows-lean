module

public import JainFirst.Pairwise.NativeSelectedStageProfileConvergence
public import JainFirst.Pairwise.NativeGraphFiniteSelectedBreakWeights
public import JainFirst.Pairwise.NativeSelectedStageRegularIsolation
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.NativeInterface.V2.Application

/-!
# The original retained index of the same single-profile limit

Actual finite-profile energy conservation identifies the physical energy of
an empty-concentration single profile. For a fixed retained index source,
the original same-ended energy-index identity then identifies the retained
index of that same limit, at the same family and weight. No continuity of
the energy in an arbitrary map topology is assumed.

At retained index one and the original regular member, the native limit
orbit is isolated. The already constructed convergence in the actual native
quotient therefore makes the entire supplied source sequence eventually
constant in that original quotient. Singleton extraction is still an input;
whole index-one compactness or whole isolated-fibre finiteness is not asserted.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageConvergence

open Floer Floer.V4 NativeInterface.V2 GraphCoefficients
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.OrderedLevels
  JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedSection
  JainFirst.Unconditional.StageRegularity NativeSelectedStageQuotient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

attribute [local instance] JainFirst.Pairwise.nativeSelectedStageEnergyBoundExponentInst

/-- The same exhaustive single profile receives the entire original source
energy. This invokes the actual finite-profile conservation theorem on the
literal stage, without an energy identity or class-conservation premise. -/
theorem ordinaryStage_singleProfile_energy_convergence
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {stage : Finset E}
    {input output : HamiltonianChord (P.data stage) G.vertexConstraint (edgeStage stage)}
    {u : ℕ → Strip (P.data stage) input output} {c : ℕ → ℝ} {χ : ℝ}
    (p : ActualStageSelectedProfile G u c χ)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) (hZ : p.concentration = ∅)
    (hSmall : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ,
      R ≤ |r - c n| → (u n).longitudinalWindowMass r 2 < η) :
    Tendsto (fun n ↦ (u n).energy) atTop (𝓝 p.strip.energy) := by
  let centres : Fin 1 → ℕ → ℝ := fun _ ↦ c
  let profiles : ∀ i, ActualStageSelectedProfile G u (centres i) χ := fun _ ↦ p
  have hOrder : ∀ i j : Fin 1, i < j →
      Tendsto (fun n ↦ centres j n - centres i n) atTop atTop := by
    intro i j hij
    exact (hij.ne (Subsingleton.elim _ _)).elim
  have hResidual : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ,
      (∀ i, R ≤ |r - centres i n|) → (u n).longitudinalWindowMass r 2 < η := by
    intro η hη
    obtain ⟨R, hR, hTail⟩ := hSmall η hη
    exact ⟨R, hR, hTail.mono fun n hn r hr ↦ hn r (hr 0)⟩
  have h := (actualStage_selected_finite_energy_and_unitMonomial G φ
    (stageNondegenerate G φ axes F aL P stage) (chordFiniteness G φ axes F aL P stage)
    hA profiles hOrder hResidual (fun _ ↦ hZ)).1
  simpa only [Fin.sum_univ_one, profiles] using h

/-- A fixed-index original source has the same retained index at its exact
single-profile native limit. The actual source energy and all original
quotient and representative convergence are proved, at the original weight. -/
theorem ordinaryStage_fixedIndex_singleProfile_converges
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {stage : Finset E} (hs : stage ≠ ∅)
    {input output : mixedStageChord G (P.data stage) stage}
    (u : ℕ → Strip (P.data stage) input output) (k : ℤ)
    (hk : ∀ n, (fderiv ℝ (selectedSection G φ P hw hs (u n)).chart.sectionMap 0).index = k)
    (hu : ∀ n, (u n).Nonstationary) {c : ℕ → ℝ} {χ : ℝ}
    (p : ActualStageSelectedProfile G u c χ) (hZ : p.concentration = ∅)
    (hSmall : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ,
      R ≤ |r - c n| → (u n).longitudinalWindowMass r 2 < η) :
    ∃ (v : Strip (P.data stage) input output) (hv : v.Nonstationary),
      v.map = p.strip.map ∧ v.energy = (u 0).energy ∧
        (fderiv ℝ (selectedSection G φ P hw hs v).chart.sectionMap 0).index = k ∧
        Tendsto (fun n ↦ (u n).longitudinalShift (c n)) atTop (𝓝 v) ∧
        Tendsto (fun n ↦ stripPoint (P.data stage) input output ⟨u n, hu n⟩)
          atTop (𝓝 (stripPoint (P.data stage) input output ⟨v, hv⟩)) ∧
        Tendsto (fun n ↦ (u n).energy) atTop (𝓝 v.energy) := by
  have hEnergy (n : ℕ) : (u n).energy = (u 0).energy :=
    nativeSelectedStage_chart_fixedIndex_energy_eq G φ P hw hs (u n) (u 0)
      ((hk n).trans (hk 0).symm)
  have hConserved := ordinaryStage_singleProfile_energy_convergence G φ P p
    (fun n ↦ (hEnergy n).le) hZ hSmall
  have hProfileEnergy : p.strip.energy = (u 0).energy :=
    tendsto_nhds_unique hConserved (by
      simpa only [hEnergy] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (u 0).energy) atTop (𝓝 (u 0).energy)))
  obtain ⟨v, hv, hMap, hStrip, hQuotient⟩ := ordinaryStage_singleProfile_tendsto_quotient
    G φ P p (fun n ↦ (hEnergy n).le) hu hZ hSmall
  have hEv : v.energy = (u 0).energy := by
    have he : v.energy = p.strip.energy := by simp only [Strip.energy, hMap]
    exact he.trans hProfileEnergy
  have hRel := nativeSelectedStage_energy_sub_eq_pi_mul_selectedSection_index_sub
    G φ P hw hs (u 0) v
  have hD (w : Strip (P.data stage) input output) :
      fderiv ℝ (selectedSection G φ P hw hs w).chart.sectionMap 0 =
        (selectedSection G φ P hw hs w).linearization :=
    (selectedSection G φ P hw hs w).hasFDerivAt.fderiv
  rw [← hD (u 0), ← hD v, hk 0] at hRel
  have hMul : Real.pi *
      ((k - (fderiv ℝ (selectedSection G φ P hw hs v).chart.sectionMap 0).index : ℤ) : ℝ) = 0 := by
    simpa only [hEv, sub_self] using hRel.symm
  have hCast := (mul_eq_zero.mp hMul).resolve_left Real.pi_ne_zero
  have hDiff : k - (fderiv ℝ (selectedSection G φ P hw hs v).chart.sectionMap 0).index = 0 := by
    exact_mod_cast hCast
  refine ⟨v, hv, hMap, hEv, (sub_eq_zero.mp hDiff).symm, hStrip, hQuotient, ?_⟩
  rw [hEv]
  simpa only [hEnergy] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (u 0).energy) atTop (𝓝 (u 0).energy))

/-- The actual index-one single-profile limit is isolated in the original
quotient, and the original unshifted quotient sequence is eventually that
same orbit. No finite carrier, compactness or isolated-limit premise is used. -/
theorem ordinaryStage_indexOne_singleProfile_eventually_constant
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
    {stage : Finset E} (hs : stage ≠ ∅)
    {input output : mixedStageChord G (P.data stage) stage}
    (u : ℕ → Strip (P.data stage) input output)
    (hk : ∀ n, (fderiv ℝ (selectedSection G φ P hw hs (u n)).chart.sectionMap 0).index = 1)
    (hu : ∀ n, (u n).Nonstationary) {c : ℕ → ℝ} {χ : ℝ}
    (p : ActualStageSelectedProfile G u c χ) (hZ : p.concentration = ∅)
    (hSmall : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ,
      R ≤ |r - c n| → (u n).longitudinalWindowMass r 2 < η) :
    ∃ (v : Strip (P.data stage) input output) (hv : v.Nonstationary),
      v.map = p.strip.map ∧ v.energy = (u 0).energy ∧
        (fderiv ℝ (selectedSection G φ P hw hs v).chart.sectionMap 0).index = 1 ∧
        Tendsto (fun n ↦ (u n).longitudinalShift (c n)) atTop (𝓝 v) ∧
        IsOpen ({stripPoint (P.data stage) input output ⟨v, hv⟩} :
          Set (Floer.StripModuli input output)) ∧
        ∀ᶠ n in atTop, stripPoint (P.data stage) input output ⟨u n, hu n⟩ =
          stripPoint (P.data stage) input output ⟨v, hv⟩ := by
  obtain ⟨v, hv, hMap, hEnergy, hIndex, hStrip, hQuotient, _⟩ :=
    ordinaryStage_fixedIndex_singleProfile_converges G φ P hw hs u 1 hk hu p hZ hSmall
  have hD : fderiv ℝ (selectedSection G φ P hw hs v).chart.sectionMap 0 =
      (selectedSection G φ P hw hs v).linearization :=
    (selectedSection G φ P hw hs v).hasFDerivAt.fderiv
  have hOne : (selectedSection G φ P hw hs v).linearization.index = 1 := by
    rw [← hD]
    exact hIndex
  have hIsolated := retainedRegular_selectedStage_isolated_of_index_one G φ P hw hRegular hs v hv hOne
  refine ⟨v, hv, hMap, hEnergy, hIndex, hStrip, hIsolated, ?_⟩
  filter_upwards [hQuotient.eventually (hIsolated.mem_nhds (mem_singleton _))] with n hn
  exact mem_singleton_iff.mp hn

end JainFirst.Pairwise.NativeSelectedStageConvergence
