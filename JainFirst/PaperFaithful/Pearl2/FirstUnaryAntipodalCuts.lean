module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryAntipodalSector
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryAntipodalSector
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumTopology
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers

/-!
# Full compact-open convergence of the broken Morse tail

Every eventual midpoint cut escapes. Compactness and the sector sign
force every subsequential cut limit to be the same actual Morse slice
point, so the complete shifted paths converge in compact-open topology.
-/

public noncomputable section

open Filter Function Set TauCeti Topology
open JainFirst.Floer
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary

open FirstUnaryMarkCollision FirstUnaryCarrier MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

local notation "F" => trineShearMorseFunction
local notation "Φ" => trineShearMorseField_adapted.flow

/-- Every approach to the antipode has actual midpoint cuts on its tail. -/
theorem eventual_antipodal_cuts (i : Fin 3) (w : ℕ → MinimumPhase)
    (hlim : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (-1 : Circle))) :
    ∃ τ : ℕ → ℝ, ∀ᶠ n in atTop,
      0 ≤ τ n ∧ F (Φ (τ n) (Incidence.axialBoundary i (w n).val)) = (1 : ℝ) / 2 := by
  let y (n : ℕ) := Incidence.axialBoundary i (w n).val
  have hy : Tendsto y atTop (𝓝 (Incidence.axialBoundary i (-1))) :=
    (continuous_axialBoundary i).continuousAt.tendsto.comp hlim
  have ha : (1 : ℝ) / 2 < F (Incidence.axialBoundary i (-1)) :=
    (by norm_num : (1 : ℝ) / 2 < 1).trans_le (by
      simpa only [Flow.map_zero_apply] using value_ge_one_of_stable_one (axial_antipode_stable_one i) 0)
  have hm (n : ℕ) (hn : (1 : ℝ) / 2 < F (y n)) :
      ∃ t : ℝ, 0 ≤ t ∧ F (Φ t (y n)) = (1 : ℝ) / 2 :=
    exists_midpoint ((axial_stable_minimum_iff i (w n).val).2 (w n).property.2) hn
  let τ (n : ℕ) : ℝ := if hn : (1 : ℝ) / 2 < F (y n) then (hm n hn).choose else 0
  refine ⟨τ, ?_⟩
  filter_upwards [(continuous_morseFunction.continuousAt.tendsto.comp hy).eventually (lt_mem_nhds ha)]
    with n hn
  change (1 : ℝ) / 2 < F (y n) at hn
  simpa only [τ, dite_eq_left hn] using (hm n hn).choose_spec

/-- The actual translated tail has a unique sector limit for any choice of
cuts at the indicated intermediate critical-value level. -/
theorem actual_antipodal_cut_points (i : Fin 3) (w : ℕ → MinimumPhase) (upper : Bool)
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
      (by norm_num : (1 : ℝ) / 2 < 1).trans_le (value_ge_one_of_stable_one (axial_antipode_stable_one i) a)
    have hva := (continuous_morseValueAt a).continuousAt.tendsto.comp hy
    filter_upwards [hva.eventually (lt_mem_nhds ha), hcut] with n hn hncut
    apply le_of_not_gt
    intro hta
    exact hn.not_ge ((trineShearMorseField_adapted.antitone_flow (y n) hta.le).trans_eq hncut)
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
    exact trineShearMorseField_adapted.antitone_flow (y (s n)) (by linarith)
  have hpF : Tendsto (fun t : ℝ ↦ F (Φ t p)) atTop (𝓝 1) := by
    simpa only [trineShearMorsePoint_value, Fin.val_one, Nat.cast_one, comp_def] using
      continuous_morseFunction.continuousAt.tendsto.comp
        (Flow.mem_stableSet.1 (axial_antipode_stable_one i))
  have hupper (t : ℝ) : F (Φ t q) ≤ 1 := ge_of_tendsto hpF (Eventually.of_forall (hbounded t))
  have hSlice : q ∈ trineShearMorseField_adapted.morseTrajectorySlice
      (trineShearMorsePoint 1) (trineShearMorsePoint 0) := by
    apply trineShearMorseField_adapted.mem_morseTrajectorySlice.2
    refine ⟨midpoint_unstable_one hmid hupper, midpoint_stable_minimum hmid, ?_⟩
    rw [hmid, trineShearMorsePoint_value, trineShearMorsePoint_value]
    norm_num
  let a : AntipodalTrajectory := ⟨q, hSlice⟩
  have hsign := hs.eventually (arbitrarySector_branch_sign i w upper hsector hlim)
  have ha := trajectory_eq_of_sectorSign i upper a
    (midpoint_cut_sign (y ∘ s) (τ ∘ s) a _ hq
      (hsign.mono fun _ h ↦ ⟨h.1, h.2.1⟩) (hsign.mono fun _ h ↦ h.2.2))
  exact ⟨σ, (congrArg Subtype.val ha : q = (antipodalSectorTrajectory i upper).val) ▸ hq⟩

/-- The actual shifted complete rays converge on compact sets of time. -/
theorem actual_antipodal_shifted_curves (i : Fin 3) (w : ℕ → MinimumPhase) (upper : Bool)
    (hsector : ∀ᶠ n in atTop, phaseSector (w n) = upper)
    (hlim : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (-1 : Circle)))
    (τ : ℕ → ℝ)
    (hcut : ∀ᶠ n in atTop, F (Φ (τ n) (Incidence.axialBoundary i (w n).val)) = (1 : ℝ) / 2) :
    ∃ (u : ℕ → C(ℝ, TrineLevel)) (v : C(ℝ, TrineLevel)),
      (∀ n t, u n t = Φ (τ n + t) (Incidence.axialBoundary i (w n).val)) ∧
      (∀ t, v t = Φ t (antipodalSectorTrajectory i upper).val) ∧
      Tendsto u atTop (𝓝 v) := by
  let G : C(TrineLevel × ℝ, TrineLevel) := ⟨fun q ↦ Φ q.2 q.1, (Φ).cont'.comp
    (continuous_snd.prodMk continuous_fst)⟩
  have h := (actual_antipodal_cut_points i w upper hsector hlim τ hcut).2
  refine ⟨fun n ↦ G.curry (Φ (τ n) (Incidence.axialBoundary i (w n).val)),
    G.curry (antipodalSectorTrajectory i upper).val, ?_, fun _ ↦ rfl,
    G.curry.continuous.continuousAt.tendsto.comp h⟩
  intro n t
  change Φ t (Φ (τ n) (Incidence.axialBoundary i (w n).val)) = _
  rw [← Flow.map_add, add_comm]

/-- At an antipodal approach the actual holomorphic component, both marks,
and the original unshifted exterior rays converge along the full sequence. -/
theorem actual_antipodal_disc_and_ray_limit (i : Fin 3) (w : ℕ → MinimumPhase)
    (hlim : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (-1 : Circle))) :
    DiscGromovConverges trineProductForm (fun n ↦ (fromPhase i (w n)).disc.map.val)
      (fun n ↦ (fromPhase i (w n)).disc.mark 0)
      (FirstUnaryNativeConvergence.nativeStableTarget (trineRelativeMaslov_diagonalBasis i)
        (antipodalFirst i)) ∧
    Tendsto (fun n ↦ ((fromPhase i (w n)).disc.mark 1 : ℂ)) atTop
      (𝓝 ((antipodalFirst i).disc.mark 1 : ℂ)) ∧
    (∀ n, (fromPhase i (w n)).output.curve = (antipodalFirst i).output.curve) ∧
    ∃ v : C(Ici (0 : ℝ), TrineLevel),
      ⇑v = (antipodalFirst i).input.curve ∧
      Tendsto (fun n ↦ (fromPhase i (w n)).observation.2.2) atTop (𝓝 v) := by
  refine ⟨?_, ?_, fun n ↦ fromPhase_output_eq i (w n), ?_⟩
  · exact (FirstUnaryNativeConvergence.nativeGromovConverges_of_fixedClass
      (trineRelativeMaslov_diagonalBasis i) (fun _ ↦ antipodalFirst i) (antipodalFirst i)).1
  · change Tendsto (fun n ↦ ((phaseDisc i (w n).val (w n).property.1).mark 1 : ℂ)) atTop
      (𝓝 ((phaseDisc i (-1) neg_one_ne_one_circle).mark 1 : ℂ))
    simp only [phaseDisc_mark_one]
    exact continuous_subtype_val.continuousAt.tendsto.comp hlim
  · let p := Incidence.axialBoundary i (-1)
    have hp : Tendsto (fun n ↦ Incidence.axialBoundary i (w n).val) atTop (𝓝 p) :=
      (continuous_axialBoundary i).continuousAt.tendsto.comp hlim
    refine ⟨flowPath (Ici 0) p, ?_, ?_⟩
    · funext t
      exact (antipodalFirst_input_curve i t).symm
    · have h := (flowPath (Ici 0)).continuous.continuousAt.tendsto.comp hp
      refine h.congr (fun n ↦ ?_)
      change flowPath (Ici 0) (Incidence.axialBoundary i (w n).val) =
        flowPath (Ici 0) (markedEval (phaseDisc i (w n).val (w n).property.1) 1)
      rw [phaseDisc_eval_one]

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
