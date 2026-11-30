module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumCuts
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryAntipodalSector
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumCuts
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumRays
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryAntipodalSector
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers

/-! The four minimum phase sectors keep their actual Morse-side limits under the chosen field. -/

public noncomputable section

open Filter Function Projectivization Set TauCeti Topology
open scoped LinearAlgebra.Projectivization Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryMorseBoundary FirstUnaryMarkCollision MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

local notation "F" => trineShearMorseFunction
local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "p₁" => trineShearMorsePoint (1 : Fin 4)

private theorem cutSlice_eq_legacy :
    trineAdaptiveField_adapted.morseTrajectorySlice (trineShearMorsePoint 1) (trineShearMorsePoint 0) =
      trineShearMorseField_adapted.morseTrajectorySlice (trineShearMorsePoint 1) (trineShearMorsePoint 0) :=
  trineAdaptive_morseTrajectorySlice
    (mem_criticalPoints_iff_mfderiv_eq_zero.2 (trineShearMorsePoint_critical 1))
    (mem_criticalPoints_iff_mfderiv_eq_zero.2 (trineShearMorsePoint_critical 0))

private theorem adaptive_affine_mem_flow (k : Fin 4) {x : TrineLevel}
    (hx : trineShearCoordinates x ∈ affineOpen k) (t : ℝ) :
    trineShearCoordinates (Φ t x) ∈ affineOpen k := by
  rw [← trineAdaptiveFlow_coordinates]
  exact (adaptiveFlow_affineOpen k _ t).2 hx

/-- The actual gradient orbit preserves its side of the pivot-one stable hyperplane. -/
theorem adaptive_branch_sign_flow {x : TrineLevel}
    (hx₀ : trineShearCoordinates x ∈ affineOpen 0) (hx₁ : trineShearCoordinates x ∈ affineOpen 1)
    (t : ℝ) : 0 < branchCoordinate (Φ t x) ↔ 0 < branchCoordinate x := by
  let g (s : ℝ) := branchCoordinate (Φ s x)
  have hnc (s : ℝ) : g s ≠ 0 := branchCoordinate_ne_zero (adaptive_affine_mem_flow 0 hx₀ s) (adaptive_affine_mem_flow 1 hx₁ s)
  have hf : Continuous (fun s : ℝ ↦ Φ s x) := (Φ).continuous continuous_id continuous_const
  have hc : Continuous g := by
    apply continuous_iff_continuousAt.2
    intro s
    change ContinuousAt (branchCoordinate ∘ fun t : ℝ ↦ Φ t x) s
    have hAt := continuousAt_branchCoordinate (adaptive_affine_mem_flow 1 hx₁ s)
    exact ContinuousAt.comp (f := fun t : ℝ ↦ Φ t x) (x := s) hAt (hf.continuousAt (x := s))
  have hOpposite {a b : ℝ} (ha : g a ≤ 0) (hb : 0 ≤ g b) : False := by
    have hmid : (0 : ℝ) ∈ uIcc (g a) (g b) := by
      rw [uIcc_of_le (ha.trans hb)]
      exact ⟨ha, hb⟩
    obtain ⟨s, _, hs⟩ := intermediate_value_uIcc hc.continuousOn hmid
    exact hnc s hs
  have hg : g 0 = branchCoordinate x := by simp only [g, Flow.map_zero_apply]
  rw [← hg]
  change 0 < g t ↔ 0 < g 0
  exact ⟨fun h ↦ lt_of_not_ge (fun hn ↦ hOpposite hn h.le),
    fun h ↦ lt_of_not_ge (fun hn ↦ hOpposite hn h.le)⟩

/-- A limiting midpoint cut retains the original side of the actual Morse orbit. -/
theorem adaptive_midpoint_cut_sign (x : ℕ → TrineLevel) (τ : ℕ → ℝ)
    (z : trineShearMorseField_adapted.morseTrajectorySlice p₁ p₀) (positive : Bool)
    (hcut : Tendsto (fun n ↦ Φ (τ n) (x n)) atTop (𝓝 z.val))
    (hchart : ∀ᶠ n in atTop, trineShearCoordinates (x n) ∈ affineOpen 0 ∧
      trineShearCoordinates (x n) ∈ affineOpen 1)
    (hside : ∀ᶠ n in atTop, (0 < branchCoordinate (x n)) ↔ positive = true) :
    (0 < branchCoordinate z.val) ↔ positive = true := by
  have hz := midpoint_chart_membership z
  have hl := (continuousAt_branchCoordinate hz.2).tendsto.comp hcut
  have he : ∀ᶠ n in atTop, (0 < branchCoordinate (Φ (τ n) (x n))) ↔ positive = true := by
    filter_upwards [hchart, hside] with n hc hs
    exact (adaptive_branch_sign_flow hc.1 hc.2 (τ n)).trans hs
  cases positive with
  | false =>
    have hw : branchCoordinate z.val ≤ 0 := le_of_tendsto hl
      (he.mono fun _ h ↦ le_of_not_gt (fun hh ↦ Bool.false_ne_true (h.1 hh)))
    exact ⟨fun h ↦ (not_lt_of_ge hw h).elim, fun h ↦ (Bool.false_ne_true h).elim⟩
  | true =>
    have hw : 0 ≤ branchCoordinate z.val := ge_of_tendsto hl (he.mono fun _ h ↦ (h.2 rfl).le)
    exact ⟨fun _ ↦ rfl, fun _ ↦ lt_of_le_of_ne hw (branchCoordinate_ne_zero hz.1 hz.2).symm⟩

/-- The actual translated tail has a unique sector limit for any choice of
cuts at the indicated intermediate critical-value level. -/
theorem adaptive_antipodal_cut_points (i : Fin 3) (w : ℕ → MinimumPhase) (upper : Bool)
    (hsector : ∀ᶠ n in atTop, phaseSector (w n) = upper)
    (hlim : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (-1 : Circle)))
    (τ : ℕ → ℝ)
    (hcut : ∀ᶠ n in atTop, F (Φ (τ n) (Incidence.axialBoundary i (w n).val)) = (1 : ℝ) / 2) :
    Tendsto τ atTop atTop ∧
      Tendsto (fun n ↦ Φ (τ n) (Incidence.axialBoundary i (w n).val)) atTop
        (𝓝 (antipodalSectorTrajectory i upper).val) := by
  let y (n : ℕ) := Incidence.axialBoundary i (w n).val
  let p := Incidence.axialBoundary i (-1)
  let z (n : ℕ) := Φ (τ n) (y n)
  have hy : Tendsto y atTop (𝓝 p) := (continuous_axialBoundary i).continuousAt.tendsto.comp hlim
  have ht : Tendsto τ atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro a
    have ha : (1 : ℝ) / 2 < F (Φ a p) :=
      (by norm_num : (1 : ℝ) / 2 < 1).trans_le (value_ge_one_of_stable_one (stable_antipodal_phase i) a)
    have hva := (continuous_morseValueAt a).continuousAt.tendsto.comp hy
    filter_upwards [hva.eventually (lt_mem_nhds ha), hcut] with n hn hncut
    apply le_of_not_gt
    intro hta
    exact hn.not_ge ((trineAdaptiveField_adapted.antitone_flow (y n) hta.le).trans_eq hncut)
  refine ⟨ht, ?_⟩
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨q, σ, hσ, hq⟩ := CompactSpace.tendsto_subseq (z ∘ ns)
  let s := ns ∘ σ
  have hs : Tendsto s atTop atTop := hns.comp hσ.tendsto_atTop
  have hmid : F q = (1 : ℝ) / 2 := by
    have h1 := continuous_morseFunction.continuousAt.tendsto.comp hq
    have h2 : Tendsto (fun n ↦ F (z (s n))) atTop (𝓝 ((1 : ℝ) / 2)) :=
      tendsto_const_nhds.congr' ((hs.eventually hcut).mono fun _ h ↦ h.symm)
    exact tendsto_nhds_unique h1 h2
  have hshift (t : ℝ) : Tendsto (fun n ↦ Φ (τ (s n) + t) (y (s n))) atTop (𝓝 (Φ t q)) := by
    refine (((Φ).continuous_toFun t).continuousAt.tendsto.comp hq).congr (fun n ↦ ?_)
    change Φ t (Φ (τ (s n)) (y (s n))) = _
    rw [← Flow.map_add, add_comm]
  have hbounded (t a : ℝ) : F (Φ t q) ≤ F (Φ a p) := by
    apply le_of_tendsto_of_tendsto
      (continuous_morseFunction.continuousAt.tendsto.comp (hshift t))
      ((continuous_morseValueAt a).continuousAt.tendsto.comp (hy.comp hs))
    filter_upwards [Filter.tendsto_atTop.1 (ht.comp hs) (a - t)] with n hn
    change a - t ≤ τ (s n) at hn
    exact trineAdaptiveField_adapted.antitone_flow (y (s n)) (by linarith)
  have hpF : Tendsto (fun t : ℝ ↦ F (Φ t p)) atTop (𝓝 1) := by
    simpa only [trineShearMorsePoint_value, Fin.val_one, Nat.cast_one, comp_def] using
      continuous_morseFunction.continuousAt.tendsto.comp
        (Flow.mem_stableSet.1 (stable_antipodal_phase i))
  have hupper (t : ℝ) : F (Φ t q) ≤ 1 := ge_of_tendsto hpF (Eventually.of_forall (hbounded t))
  have hSlice : q ∈ trineAdaptiveField_adapted.morseTrajectorySlice
      (trineShearMorsePoint 1) (trineShearMorsePoint 0) := by
    apply trineAdaptiveField_adapted.mem_morseTrajectorySlice.2
    refine ⟨midpoint_unstable_one hmid hupper, midpoint_stable_minimum hmid, ?_⟩
    rw [hmid, trineShearMorsePoint_value, trineShearMorsePoint_value]
    norm_num
  have hLegacy : q ∈ trineShearMorseField_adapted.morseTrajectorySlice p₁ p₀ := by
    rw [← cutSlice_eq_legacy]
    exact hSlice
  let a : AntipodalTrajectory := ⟨q, hLegacy⟩
  have hsign := hs.eventually (arbitrarySector_branch_sign i w upper hsector hlim)
  have ha := trajectory_eq_of_sectorSign i upper a
    (adaptive_midpoint_cut_sign (y ∘ s) (τ ∘ s) a _ hq
      (hsign.mono fun _ h ↦ ⟨h.1, h.2.1⟩) (hsign.mono fun _ h ↦ h.2.2))
  exact ⟨σ, (congrArg Subtype.val ha : q = (antipodalSectorTrajectory i upper).val) ▸ hq⟩

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
