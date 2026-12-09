module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumEndpoints
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryBoundarySelection
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryPhaseArcs
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary

/-!
# The actual Morse trajectory determined by each antipodal sector

The sign of the physical second mark fixes the sign of the limiting
trajectory in the actual sheared affine chart. Both trajectories are
used, and the assignment applies to arbitrary approaching sequences
in either sector.
-/

public noncomputable section

open Complex Filter Function Projectivization Set TauCeti Topology
open JainFirst.Floer
open scoped LinearAlgebra.Projectivization Topology

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary

open FirstUnaryMarkCollision MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Φ" => trineShearMorseField_adapted.flow

private def antipodalFactor (i : Fin 3) :=
  Incidence.normalFactor i / shearDenominator (axialProjective i (-1))

private def sectorBranchPositive (i : Fin 3) (upper : Bool) : Bool :=
  decide (if upper then 0 < antipodalFactor i else antipodalFactor i < 0)

private theorem sectorBranchPositive_iff (i : Fin 3) (upper : Bool) :
    sectorBranchPositive i upper = true ↔
      if upper then 0 < antipodalFactor i else antipodalFactor i < 0 := by
  unfold sectorBranchPositive
  rw [decide_eq_true_iff]

private theorem sectorBranchPositive_injective (i : Fin 3) : Injective (sectorBranchPositive i) := by
  have hne : sectorBranchPositive i false ≠ sectorBranchPositive i true := by
    intro he
    rcases lt_or_gt_of_ne (show antipodalFactor i ≠ 0 from branch_factor_nonzero i) with h | h
    · have hfalse := (sectorBranchPositive_iff i false).2 h
      exact (not_lt_of_gt h) ((sectorBranchPositive_iff i true).1 (he ▸ hfalse))
    · have htrue := (sectorBranchPositive_iff i true).2 h
      exact (not_lt_of_gt h) ((sectorBranchPositive_iff i false).1 (he.symm ▸ htrue))
  intro a b hab
  cases a <;> cases b
  · rfl
  · exact (hne hab).elim
  · exact (hne hab.symm).elim
  · rfl

/-- The genuine descending (1\to0) Morse trajectory selected by the
physical upper or lower phase sector. -/
def antipodalSectorTrajectory (i : Fin 3) (upper : Bool) : AntipodalTrajectory :=
  Classical.choose (each_side_realized i (sectorBranchPositive i upper))

private theorem antipodalSectorTrajectory_sign (i : Fin 3) (upper : Bool) :
    0 < branchCoordinate (antipodalSectorTrajectory i upper).val ↔
      sectorBranchPositive i upper = true :=
  (Classical.choose_spec (each_side_realized i (sectorBranchPositive i upper))).1

/-- The two physical sectors pick the two actual Morse trajectories. -/
def antipodalSectorTrajectoryEquiv (i : Fin 3) : Bool ≃ AntipodalTrajectory := by
  have hinj : Injective (antipodalSectorTrajectory i) := by
    intro a b hab
    have h : sectorBranchPositive i a = true ↔ sectorBranchPositive i b = true :=
      (antipodalSectorTrajectory_sign i a).symm.trans
        (hab ▸ antipodalSectorTrajectory_sign i b)
    apply sectorBranchPositive_injective i
    cases ha : sectorBranchPositive i a <;> cases hb : sectorBranchPositive i b <;> simp_all
  let e : AntipodalTrajectory ≃ Bool :=
    (unaryEquivSlice 0 1 rfl).symm.trans (unaryEquivBool 0 1 rfl)
  have hs := Finite.surjective_of_injective (e.injective.comp hinj)
  refine Equiv.ofBijective (antipodalSectorTrajectory i) ⟨hinj, fun z ↦ ?_⟩
  obtain ⟨b, hb⟩ := hs (e z)
  exact ⟨b, e.injective hb⟩

private theorem trajectory_eq_of_sectorSign (i : Fin 3) (upper : Bool) (z : AntipodalTrajectory)
    (h : 0 < branchCoordinate z.val ↔ sectorBranchPositive i upper = true) :
    z = antipodalSectorTrajectory i upper := by
  obtain ⟨b, hb⟩ := (antipodalSectorTrajectoryEquiv i).surjective z
  change antipodalSectorTrajectory i b = z at hb
  subst z
  have he := (antipodalSectorTrajectory_sign i b).symm.trans h
  have hb : sectorBranchPositive i b = sectorBranchPositive i upper := by
    cases hu : sectorBranchPositive i b <;> cases hv : sectorBranchPositive i upper <;> simp_all
  rw [sectorBranchPositive_injective i hb]

private theorem arbitrarySector_branch_sign (i : Fin 3) (w : ℕ → MinimumPhase) (upper : Bool)
    (hsector : ∀ᶠ n in atTop, phaseSector (w n) = upper)
    (hlim : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (-1 : Circle))) :
    ∀ᶠ n in atTop,
      trineShearCoordinates (Incidence.axialBoundary i (w n).val) ∈ affineOpen 0 ∧
      trineShearCoordinates (Incidence.axialBoundary i (w n).val) ∈ affineOpen 1 ∧
      (0 < branchCoordinate (Incidence.axialBoundary i (w n).val) ↔
        sectorBranchPositive i upper = true) := by
  let g (v : Circle) := Incidence.normalFactor i / shearDenominator (axialProjective i v)
  have hden : shearDenominator (axialProjective i (-1)) ≠ 0 := by
    have h := Incidence.axialBoundary_antipode_mem_normalNeighbourhood i
    exact (shear_branch_formula h.1 h.2).1
  have hcont : ContinuousAt g (-1) := by
    have hDenCont : ContinuousAt (shearDenominator ∘ axialProjective i) (-1) :=
      ContinuousAt.comp (g := shearDenominator) (f := axialProjective i) (x := (-1 : Circle))
      (continuousAt_shearDenominator (Incidence.axialBoundary_antipode_mem_normalNeighbourhood i).1)
      (continuous_axialProjective i).continuousAt
    exact continuousAt_const.div hDenCont hden
  have hα : Tendsto (fun n ↦ g (w n).val) atTop (𝓝 (antipodalFactor i)) := hcont.tendsto.comp hlim
  have hαSign : ∀ᶠ n in atTop,
      (0 < g (w n).val ↔ 0 < antipodalFactor i) ∧
      (g (w n).val < 0 ↔ antipodalFactor i < 0) := by
    rcases lt_or_gt_of_ne (show antipodalFactor i ≠ 0 from branch_factor_nonzero i) with h | h
    · filter_upwards [hα.eventually (gt_mem_nhds h)] with n hn
      exact ⟨iff_of_false (not_lt_of_gt hn) (not_lt_of_gt h), iff_of_true hn h⟩
    · filter_upwards [hα.eventually (lt_mem_nhds h)] with n hn
      exact ⟨iff_of_true hn h, iff_of_false (not_lt_of_gt hn) (not_lt_of_gt h)⟩
  have hreal : Continuous (fun v : Circle ↦ 1 - (v : ℂ).re) :=
    continuous_const.sub (Complex.continuous_re.comp continuous_subtype_val)
  have hone : ∀ᶠ n in atTop, 0 < 1 - ((w n).val : ℂ).re := by
    apply (hreal.continuousAt.tendsto.comp hlim).eventually
    apply lt_mem_nhds
    norm_num
  filter_upwards [hαSign, hone, hlim.eventually (eventually_axial_branch_formula i), hsector]
    with n hn hpos hf hs
  refine ⟨axial_affine_zero i (w n), hf.1, ?_⟩
  rw [hf.2, sectorBranchPositive_iff, mul_pos_iff]
  cases upper
  · have him : ((w n).val : ℂ).im < 0 := by
      have hnot : ¬ 0 < ((w n).val : ℂ).im := fun h ↦
        Bool.false_ne_true (hs.symm.trans ((phaseSector_eq_true_iff (w n)).2 h))
      exact lt_of_le_of_ne (le_of_not_gt hnot) (phase_im_ne_zero (w n))
    have hB := div_neg_of_neg_of_pos him hpos
    exact ⟨fun h ↦ hn.2.1 ((h.resolve_left fun h' ↦ (not_lt_of_gt hB) h'.2).1),
      fun h ↦ Or.inr ⟨hn.2.2 h, hB⟩⟩
  · have him := (phaseSector_eq_true_iff (w n)).1 hs
    have hB := div_pos him hpos
    exact ⟨fun h ↦ hn.1.1 ((h.resolve_right fun h' ↦ (not_lt_of_gt hB) h'.2).1),
      fun h ↦ Or.inl ⟨hn.1.2 h, hB⟩⟩

/-- Every sequence in a fixed antipodal sector has a subsequence with the
native disc, both marked attachments, and the actual prescribed Morse break. -/
theorem actual_antipodal_end_of_phaseSector (i : Fin 3) (w : ℕ → MinimumPhase) (upper : Bool)
    (hsector : ∀ᶠ n in atTop, phaseSector (w n) = upper)
    (hlim : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (-1 : Circle))) :
    ∃ (σ : ℕ → ℕ) (τ : ℕ → ℝ),
      StrictMono σ ∧ Tendsto τ atTop atTop ∧
      DiscGromovConverges trineProductForm (fun n ↦ (fromPhase i (w (σ n))).disc.map.val)
        (fun n ↦ (fromPhase i (w (σ n))).disc.mark 0)
        (FirstUnaryNativeConvergence.nativeStableTarget (trineRelativeMaslov_diagonalBasis i)
          (antipodalFirst i)) ∧
      Tendsto (fun n ↦ ((fromPhase i (w (σ n))).disc.mark 1 : ℂ)) atTop
        (𝓝 ((antipodalFirst i).disc.mark 1 : ℂ)) ∧
      (∀ n, (fromPhase i (w (σ n))).output.curve = (antipodalFirst i).output.curve) ∧
      (∀ t : Ici (0 : ℝ), Tendsto (fun n ↦ (fromPhase i (w (σ n))).input.curve t) atTop
        (𝓝 ((antipodalFirst i).input.curve t))) ∧
      (∀ n, trineShearMorseFunction (Φ (τ n) (Incidence.axialBoundary i (w (σ n)).val)) =
        (1 : ℝ) / 2) ∧
      (∀ t : ℝ, Tendsto (fun n ↦ Φ (τ n + t) (Incidence.axialBoundary i (w (σ n)).val)) atTop
        (𝓝 (Φ t (antipodalSectorTrajectory i upper).val))) := by
  obtain ⟨σ, τ, z, hσ, hτ, hG, hMark, hOut, hIn, hcut, htail⟩ := actual_antipodal_morse_end i w hlim
  have hsign := hσ.tendsto_atTop.eventually (arbitrarySector_branch_sign i w upper hsector hlim)
  have hmid : Tendsto (fun n ↦ Φ (τ n) (Incidence.axialBoundary i (w (σ n)).val))
      atTop (𝓝 z.val) := by
    simpa only [add_zero, Flow.map_zero_apply] using htail 0
  have hz := trajectory_eq_of_sectorSign i upper z
    (midpoint_cut_sign _ τ z _ hmid (hsign.mono fun _ h ↦ ⟨h.1, h.2.1⟩)
      (hsign.mono fun _ h ↦ h.2.2))
  exact ⟨σ, τ, hσ, hτ, hG, hMark, hOut, hIn, hcut, hz ▸ htail⟩

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
