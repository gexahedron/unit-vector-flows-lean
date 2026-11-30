module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryNativeConvergence
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryOperationSelection
public import JainFirst.PaperFaithful.Pearl2.RegMorseIncidenceTransverse
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCarrier
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBreaks
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidence
import all JainFirst.PaperFaithful.Pearl2.RegularityMarked
import all JainFirst.J0MarkedSourceSlice

/-!
# A Morse end of the one-dimensional trine unary fibre

With both ends at the minimum, the second mark of a minimal disc can run
along the actual axial boundary away from its antipode. At the antipode its
forward ray limits to the index-one incidence. A lower level cut extracts
the actual trailing Morse trajectory from index one to the minimum.
-/

public noncomputable section

open Filter Function Metric Projectivization Set TauCeti
open JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped ContDiff Manifold LinearAlgebra.Projectivization Topology

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary

open FirstUnaryCarrier MorseCarriers
open FirstUnaryOperationSelection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "F" => trineShearMorseFunction
local notation "Φ" => trineShearMorseField_adapted.flow
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "p₁" => trineShearMorsePoint (1 : Fin 4)

/-- The actual axial curve is continuous as a map into the trine. -/
theorem continuous_axialBoundary (i : Fin 3) : Continuous (Incidence.axialBoundary i) := by
  let a := (Incidence.axialDisc i).map.val
  let w (z : Circle) : closedDisc := ⟨z.val, sphere_subset_closedBall z.property⟩
  have hw : Continuous w := continuous_subtype_val.subtype_mk _
  apply continuous_induced_rng.2
  refine (a.closedMap.continuous.comp hw).congr fun z ↦ ?_
  exact (congrArg Subtype.val (Incidence.axialBoundary_eval i z)).symm

/-- The actual axial boundary lies in the minimum's stable set at exactly the
points other than the antipodal source mark. -/
theorem axial_stable_minimum_iff (i : Fin 3) (w : Circle) :
    Incidence.axialBoundary i w ∈ (Φ).stableSet p₀ ↔ w ≠ -1 := by
  rw [FirstUnaryBreaks.stable_iff_projective, rp3SymmetricField_mem_stableSet_iff]
  have h (a : ℙ ℝ (Fin 4 → ℝ)) :
      (a ∈ affineOpen 0 ∧ ∀ b : Fin 4, b < 0 → a ∉ affineOpen b) ↔ a ∈ affineOpen 0 := by
    exact ⟨And.left, fun h₀ ↦ ⟨h₀, fun b hb ↦ (Fin.not_lt_zero _ hb).elim⟩⟩
  rw [h, Incidence.shear_mem_affineOpen_zero_iff]
  exact ⟨fun hp hw ↦ ((Incidence.axialBoundary_not_mem_affineOpen_zero_iff i w).2 hw) hp,
    fun hw ↦ not_not.mp (fun hp ↦ hw ((Incidence.axialBoundary_not_mem_affineOpen_zero_iff i w).1 hp))⟩

/-- At the actual antipode the input ray converges to the degree-one critical point. -/
theorem axial_antipode_stable_one (i : Fin 3) : Incidence.axialBoundary i (-1) ∈ (Φ).stableSet p₁ :=
  (trineShearMorse_stableOne_iff _).2 ((Incidence.axialBoundary_mem_shearStableOne_iff i (-1)).2 rfl)

private theorem continuous_morseFunction : Continuous F :=
  trineShearMorseFunction_isMorse.contMDiff.continuous

private theorem continuous_morseValueAt (t : ℝ) : Continuous (fun x : TrineLevel ↦ F (Φ t x)) :=
  continuous_morseFunction.comp ((Φ).continuous_toFun t)

private theorem value_ge_one_of_stable_one {y : TrineLevel} (hy : y ∈ (Φ).stableSet p₁) (t : ℝ) :
    1 ≤ F (Φ t y) := by
  have hy' : Φ t y ∈ (Φ).stableSet p₁ := (Flow.apply_mem_stableSet_iff Φ t).2 hy
  have hlim : Tendsto (fun s : ℝ ↦ F (Φ s (Φ t y))) atTop (𝓝 1) := by
    simpa only [trineShearMorsePoint_value, Fin.val_one, Nat.cast_one, comp_def] using
      continuous_morseFunction.continuousAt.tendsto.comp (Flow.mem_stableSet.1 hy')
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  simpa only [Flow.map_zero_apply] using trineShearMorseField_adapted.antitone_flow (Φ t y) hs

private theorem exists_midpoint {y : TrineLevel} (hy : y ∈ (Φ).stableSet p₀) (h : (1 : ℝ) / 2 < F y) :
    ∃ t : ℝ, 0 ≤ t ∧ F (Φ t y) = (1 : ℝ) / 2 := by
  have hlim : Tendsto (fun t : ℝ ↦ F (Φ t y)) atTop (𝓝 0) := by
    simpa only [trineShearMorsePoint_value, Fin.val_zero, Nat.cast_zero, comp_def] using
      continuous_morseFunction.continuousAt.tendsto.comp (Flow.mem_stableSet.1 hy)
  obtain ⟨t, ht, hsmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  have hc : Continuous (fun s : ℝ ↦ F (Φ s y)) := continuous_morseFunction.comp
    ((Φ).continuous continuous_id continuous_const)
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc' ht hc.continuousOn
    ⟨hsmall.le, by simpa only [Flow.map_zero_apply] using h.le⟩
  exact ⟨s, hs.1, he⟩

private theorem critical_label {x : TrineLevel}
    (hx : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) F x = 0) : ∃ k : Fin 4, trineShearMorsePoint k = x := by
  have h := mem_criticalPoints_iff_mfderiv_eq_zero.2 hx
  rw [trineShearMorseFunction_criticalPoints] at h
  exact h

private theorem midpoint_stable_minimum {x : TrineLevel} (hx : F x = (1 : ℝ) / 2) :
    x ∈ (Φ).stableSet p₀ := by
  apply trineShearMorseField_adapted.mem_stableSet_of_forall_mem trineShearMorseFunction_isMorse
    (K := F ⁻¹' Iic ((1 : ℝ) / 2)) (isClosed_Iic.preimage continuous_morseFunction) ?_ ?_
  · intro y hy hcrit
    obtain ⟨k, rfl⟩ := critical_label hcrit
    change F (trineShearMorsePoint k) ≤ (1 : ℝ) / 2 at hy
    rw [trineShearMorsePoint_value] at hy
    have hk : k = 0 := by fin_cases k <;> norm_num at hy; rfl
    rw [hk]
  · intro t ht
    change F (Φ t x) ≤ (1 : ℝ) / 2
    simpa only [Flow.map_zero_apply, hx] using trineShearMorseField_adapted.antitone_flow x ht

private theorem midpoint_unstable_one {x : TrineLevel} (hx : F x = (1 : ℝ) / 2)
    (hupper : ∀ t : ℝ, F (Φ t x) ≤ 1) : x ∈ (Φ).unstableSet p₁ := by
  apply trineShearMorseField_adapted.mem_unstableSet_of_forall_mem trineShearMorseFunction_isMorse
    (K := F ⁻¹' Icc ((1 : ℝ) / 2) 1) (isClosed_Icc.preimage continuous_morseFunction) ?_ ?_
  · intro y hy hcrit
    obtain ⟨k, rfl⟩ := critical_label hcrit
    change (1 : ℝ) / 2 ≤ F (trineShearMorsePoint k) ∧ F (trineShearMorsePoint k) ≤ 1 at hy
    rw [trineShearMorsePoint_value] at hy
    have hk : k = 1 := by fin_cases k <;> norm_num at hy; rfl
    rw [hk]
  · intro t ht
    change (1 : ℝ) / 2 ≤ F (Φ t x) ∧ F (Φ t x) ≤ 1
    refine ⟨?_, hupper t⟩
    simpa only [Flow.map_zero_apply, hx] using trineShearMorseField_adapted.antitone_flow x ht

/-- When actual minimum-bound rays approach the stable cell of index one, their
midpoint cuts escape to infinite time. A subsequence of those cuts lands on the
actual index-one-to-minimum trajectory slice, with shifted convergence. -/
theorem midpoint_break_subseq (y : ℕ → TrineLevel) {p : TrineLevel}
    (hlim : Tendsto y atTop (𝓝 p)) (hstable : p ∈ (Φ).stableSet p₁)
    (hmin : ∀ n, y n ∈ (Φ).stableSet p₀) (habove : ∀ n, (1 : ℝ) / 2 < F (y n)) :
    ∃ (σ : ℕ → ℕ) (τ : ℕ → ℝ) (z : trineShearMorseField_adapted.morseTrajectorySlice p₁ p₀),
      StrictMono σ ∧ Tendsto τ atTop atTop ∧
      (∀ n, F (Φ (τ n) (y (σ n))) = (1 : ℝ) / 2) ∧
      ∀ t : ℝ, Tendsto (fun n ↦ Φ (τ n + t) (y (σ n))) atTop (𝓝 (Φ t z.val)) := by
  choose T hnonneg hT using fun n ↦ exists_midpoint (hmin n) (habove n)
  have ht : Tendsto T atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro A
    have hA : (1 : ℝ) / 2 < F (Φ A p) := (by norm_num : (1 : ℝ) / 2 < 1).trans_le
      (value_ge_one_of_stable_one hstable A)
    have hval : Tendsto (fun n ↦ F (Φ A (y n))) atTop (𝓝 (F (Φ A p))) :=
      (continuous_morseValueAt A).continuousAt.tendsto.comp hlim
    filter_upwards [hval.eventually (lt_mem_nhds hA)] with n hn
    refine (lt_of_not_ge fun htA ↦ hn.not_ge ?_).le
    have hanti := trineShearMorseField_adapted.antitone_flow (y n) htA
    change F (Φ A (y n)) ≤ F (Φ (T n) (y n)) at hanti
    rwa [hT n] at hanti
  obtain ⟨z, σ, hσ, hz⟩ := CompactSpace.tendsto_subseq (fun n ↦ Φ (T n) (y n))
  have hMid : F z = (1 : ℝ) / 2 := by
    have hzF : Tendsto (fun n ↦ F (Φ (T (σ n)) (y (σ n)))) atTop (𝓝 (F z)) :=
      continuous_morseFunction.continuousAt.tendsto.comp hz
    rw [show (fun n ↦ F (Φ (T (σ n)) (y (σ n)))) = fun _ : ℕ ↦ (1 : ℝ) / 2 from
      funext fun n ↦ hT (σ n)] at hzF
    exact tendsto_nhds_unique hzF tendsto_const_nhds
  have hshift (t : ℝ) : Tendsto (fun n ↦ Φ (T (σ n) + t) (y (σ n))) atTop (𝓝 (Φ t z)) := by
    apply (((Φ).continuous_toFun t).continuousAt.tendsto.comp hz).congr
    intro n
    change Φ t (Φ (T (σ n)) (y (σ n))) = _
    rw [← Flow.map_add, add_comm]
  have hbounded (t S : ℝ) : F (Φ t z) ≤ F (Φ S p) := by
    apply le_of_tendsto_of_tendsto
      (continuous_morseFunction.continuousAt.tendsto.comp (hshift t))
      ((continuous_morseValueAt S).continuousAt.tendsto.comp (hlim.comp hσ.tendsto_atTop))
    filter_upwards [Filter.tendsto_atTop.1 (ht.comp hσ.tendsto_atTop) (S - t)] with n hn
    change S - t ≤ T (σ n) at hn
    exact trineShearMorseField_adapted.antitone_flow (y (σ n)) (by linarith)
  have hpF : Tendsto (fun t : ℝ ↦ F (Φ t p)) atTop (𝓝 1) := by
    simpa only [trineShearMorsePoint_value, Fin.val_one, Nat.cast_one, comp_def] using
      continuous_morseFunction.continuousAt.tendsto.comp (Flow.mem_stableSet.1 hstable)
  have hupper (t : ℝ) : F (Φ t z) ≤ 1 := ge_of_tendsto hpF (Eventually.of_forall (hbounded t))
  have hSlice : z ∈ trineShearMorseField_adapted.morseTrajectorySlice p₁ p₀ := by
    apply trineShearMorseField_adapted.mem_morseTrajectorySlice.2
    refine ⟨midpoint_unstable_one hMid hupper, midpoint_stable_minimum hMid, ?_⟩
    rw [hMid, trineShearMorsePoint_value, trineShearMorsePoint_value]
    norm_num
  exact ⟨σ, T ∘ σ, ⟨z, hSlice⟩, hσ, ht.comp hσ.tendsto_atTop, fun n ↦ hT (σ n), hshift⟩

abbrev MinimumPhase := {w : Circle // w ≠ 1 ∧ w ≠ -1}

theorem firstMark_value : (triangleFirstMark : ℂ) = 1 := by
  have hn := triangleNormalizedDisc_normalized 0 Incidence.axialBasePoint
  unfold TriangleMarkedNormalized at hn
  exact (congrArg (fun z : discBoundary ↦ (z : ℂ))
    (triangleNormalizedDisc_firstMark 0 Incidence.axialBasePoint)).symm.trans hn.1

@[expose] def secondMark (w : Circle) (hw : w ≠ 1) : TriangleSecondMark := by
  refine ⟨w, fun h ↦ hw (Subtype.ext ?_)⟩
  exact (congrArg Subtype.val h).trans firstMark_value

/-- The original normalized holomorphic map with its actual second mark. -/
@[expose] def phaseDisc (i : Fin 3) (w : Circle) (hw : w ≠ 1) : TwoMarkedDisc (trineDiagonalBasis i) :=
  triangleTwoMarkedDisc i Incidence.axialBasePoint (secondMark w hw)

theorem phaseDisc_eval_zero (i : Fin 3) (w : Circle) (hw : w ≠ 1) :
    markedEval (phaseDisc i w hw) 0 = Incidence.axialBasePoint :=
  (triangleTwoMarkedOrbit i Incidence.axialBasePoint (secondMark w hw)).property

theorem phaseDisc_eval_one (i : Fin 3) (w : Circle) (hw : w ≠ 1) :
    markedEval (phaseDisc i w hw) 1 = Incidence.axialBoundary i w := by
  have h := Incidence.triangleTwoMarked_secondEvaluation_eq_axial i
    (triangleTwoMarkedOrbit i Incidence.axialBasePoint (secondMark w hw))
  rw [triangleTwoMarkedFibreEquiv_orbit] at h
  exact h

theorem phaseDisc_mark_one (i : Fin 3) (w : Circle) (hw : w ≠ 1) :
    ((phaseDisc i w hw).mark 1 : ℂ) = w := by
  unfold phaseDisc triangleTwoMarkedDisc secondMarkEmbedding secondMark
  rfl

/-- An actual two-marked Maslov-two minimum-to-minimum unary configuration. -/
structure MinimumRaw (i : Fin 3) where
  disc : TwoMarkedDisc (trineDiagonalBasis i)
  output : BackwardEdge trineShearMorseField (markedEval disc 0) p₀
  input : ForwardEdge trineShearMorseField (markedEval disc 1) p₀

private def minimumOutput {i : Fin 3} (u : TwoMarkedDisc (trineDiagonalBasis i))
    (h : markedEval u 0 = Incidence.axialBasePoint) :
    BackwardEdge trineShearMorseField (markedEval u 0) p₀ :=
  HalfTrajectory.ofFlow trineShearMorseField_adapted (Iic_mem_atBot 0)
    (Flow.mem_unstableSet.1 (by
      rw [unstableSet_minimum, mem_singleton_iff, h, trineShearMorsePoint_zero]))

/-- The actual family of unbroken configurations with both Morse ends at the minimum. -/
def fromPhase (i : Fin 3) (w : MinimumPhase) : MinimumRaw i where
  disc := phaseDisc i w.val w.property.1
  output := minimumOutput _ (phaseDisc_eval_zero i w.val w.property.1)
  input := HalfTrajectory.ofFlow trineShearMorseField_adapted (Ici_mem_atTop 0)
    (Flow.mem_stableSet.1 ((phaseDisc_eval_one i w.val w.property.1).symm ▸
      (axial_stable_minimum_iff i w.val).2 w.property.2))

theorem fromPhase_input_curve (i : Fin 3) (w : MinimumPhase) (t : Ici (0 : ℝ)) :
    (fromPhase i w).input.curve t = Φ t.val (Incidence.axialBoundary i w.val) := by
  change Φ t.val (markedEval (phaseDisc i w.val w.property.1) 1) = _
  rw [phaseDisc_eval_one]

private theorem neg_one_ne_one_circle : (-1 : Circle) ≠ 1 := by
  intro h
  have he := congrArg (fun z : Circle ↦ (z : ℂ)) h
  norm_num at he

/-- The actual first-entry rigid pearl at the antipodal boundary point. -/
def antipodalFirst (i : Fin 3) : Raw (trineDiagonalBasis i) :=
  Raw.attach (phaseDisc i (-1) neg_one_ne_one_circle) (phaseDisc_eval_zero i (-1) neg_one_ne_one_circle)
    ((phaseDisc_eval_one i (-1) neg_one_ne_one_circle).symm ▸ axial_antipode_stable_one i)

theorem antipodalFirst_input_curve (i : Fin 3) (t : Ici (0 : ℝ)) :
    (antipodalFirst i).input.curve t = Φ t.val (Incidence.axialBoundary i (-1)) := by
  change Φ t.val (markedEval (phaseDisc i (-1) neg_one_ne_one_circle) 1) = _
  rw [phaseDisc_eval_one]

private theorem fromPhase_output_eq (i : Fin 3) (w : MinimumPhase) :
    (fromPhase i w).output.curve = (antipodalFirst i).output.curve := by
  funext t
  change Φ t.val (markedEval (phaseDisc i w.val w.property.1) 0) =
    Φ t.val (markedEval (phaseDisc i (-1) neg_one_ne_one_circle) 0)
  rw [phaseDisc_eval_zero, phaseDisc_eval_zero]

/-- The two distinct marks and every physical component converge at the antipodal
Morse end. The outgoing shifted ray gives an actual pure trajectory on the checked
midpoint slice. The disc class is kept as its original diagonal label. -/
theorem actual_antipodal_morse_end (i : Fin 3) (w : ℕ → MinimumPhase)
    (hlim : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (-1 : Circle))) :
    ∃ (σ : ℕ → ℕ) (τ : ℕ → ℝ) (z : trineShearMorseField_adapted.morseTrajectorySlice p₁ p₀),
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
      (∀ n, F (Φ (τ n) (Incidence.axialBoundary i (w (σ n)).val)) = (1 : ℝ) / 2) ∧
      (∀ t : ℝ, Tendsto (fun n ↦ Φ (τ n + t) (Incidence.axialBoundary i (w (σ n)).val)) atTop
        (𝓝 (Φ t z.val))) := by
  let y (n : ℕ) := Incidence.axialBoundary i (w n).val
  have hY : Tendsto y atTop (𝓝 (Incidence.axialBoundary i (-1))) :=
    (continuous_axialBoundary i).continuousAt.tendsto.comp hlim
  have habove : (1 : ℝ) / 2 < F (Incidence.axialBoundary i (-1)) :=
    (by norm_num : (1 : ℝ) / 2 < 1).trans_le (by
      simpa only [Flow.map_zero_apply] using value_ge_one_of_stable_one (axial_antipode_stable_one i) 0)
  have hYabove : ∀ᶠ n in atTop, (1 : ℝ) / 2 < F (y n) :=
    (continuous_morseFunction.continuousAt.tendsto.comp hY).eventually (lt_mem_nhds habove)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hYabove
  let shift (n : ℕ) := N + n
  have hshift : StrictMono shift := fun _ _ h ↦ Nat.add_lt_add_left h N
  obtain ⟨σ, τ, z, hσ, hτ, hcut, hflow⟩ := midpoint_break_subseq (y ∘ shift)
    (hY.comp hshift.tendsto_atTop) (axial_antipode_stable_one i)
    (fun n ↦ (axial_stable_minimum_iff i (w (shift n)).val).2 (w (shift n)).property.2)
    (fun n ↦ hN (shift n) (Nat.le_add_right N n))
  let r := shift ∘ σ
  have hr : StrictMono r := hshift.comp hσ
  refine ⟨r, τ, z, hr, hτ, ?_, ?_, fun n ↦ fromPhase_output_eq i (w (r n)), ?_, hcut, hflow⟩
  · exact (FirstUnaryNativeConvergence.nativeGromovConverges_of_fixedClass
      (trineRelativeMaslov_diagonalBasis i) (fun _ ↦ antipodalFirst i) (antipodalFirst i)).1
  · change Tendsto (fun n ↦ ((phaseDisc i (w (r n)).val (w (r n)).property.1).mark 1 : ℂ))
      atTop (𝓝 ((phaseDisc i (-1) neg_one_ne_one_circle).mark 1 : ℂ))
    simp only [phaseDisc_mark_one]
    exact continuous_subtype_val.continuousAt.tendsto.comp (hlim.comp hr.tendsto_atTop)
  · intro t
    simp only [fromPhase_input_curve, antipodalFirst_input_curve]
    exact ((Φ).continuous_toFun t.val).continuousAt.tendsto.comp (hY.comp hr.tendsto_atTop)

private abbrev wholeUnary : AInfinityBlock 1 := ⟨1, 0⟩

private theorem wholeUnary_inner : wholeUnary.innerTuple (H := fun _ _ : Unit ↦ Fin 4)
    (fun _ ↦ ()) ![0] = ![0] := by
  have h := wholeUnary.map_innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ())
    (fun _ _ z ↦ z) ![0]
  change wholeUnary.innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0] =
    wholeUnary.innerInputs ![0] at h
  rw [h]
  funext j
  have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst j
  rfl

private theorem wholeUnary_outer : wholeUnary.replaceTuple (H := fun _ _ : Unit ↦ Fin 4)
    (fun _ ↦ ()) ![0] 1 = ![1] := by
  have h := wholeUnary.map_replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ())
    (fun _ _ z ↦ z) ![0] (1 : Fin 4)
  change wholeUnary.replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0] 1 =
    wholeUnary.replaceInputs ![0] 1 at h
  rw [h]
  funext j
  have hj : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  subst j
  rfl

private def purePiece (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (z : trineShearMorseField_adapted.morseTrajectorySlice p₁ p₀) :
    (withLocalEntries D discs).moduli 1 ![0] 1 :=
  .inr ⟨.inl ((pureLowArityUnaryEquivSlice 0 1 rfl).symm z),
    fun h ↦ (by decide : (1 : Fin 4) ≠ 0) h.2.1⟩

private def antipodalPiece (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (i : Fin 3) : (withLocalEntries D discs).moduli 1 ![1] 0 :=
  (firstEntryEquiv (withPureLowArity D discs)).symm
    (FirstUnaryStrings.equivRaw.symm
      ⟨⟨trineDiagonalBasis i, trineRelativeMaslov_diagonalBasis i⟩, Quotient.mk _ (antipodalFirst i)⟩)

/-- An antipodal Morse end maps to the literal composition of the actual pure
unary branch and the actual first positive unary branch of the selected family. -/
def toSelectedBroken (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (i : Fin 3) (z : trineShearMorseField_adapted.morseTrajectorySlice p₁ p₀) :
    (withLocalEntries D discs).Broken ![0] 0 :=
  ⟨wholeUnary, 1, wholeUnary_inner.symm ▸ purePiece D discs z,
    wholeUnary_outer.symm ▸ antipodalPiece D discs i⟩

private theorem moduli_transport_injective (D : Family) {n : ℕ} {x y : Fin n → Fin 4} {z : Fin 4}
    (h : x = y) : Injective (fun a : D.moduli n x z ↦ (h ▸ a : D.moduli n y z)) := by
  subst y
  exact injective_id

theorem toSelectedBroken_injective (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (i : Fin 3) : Injective (toSelectedBroken D discs i) := by
  intro z z' h
  unfold toSelectedBroken at h
  have h₁ := eq_of_heq (Sigma.mk.inj h).2
  have h₂ := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h₁).2)
  have hp := moduli_transport_injective (withLocalEntries D discs) wholeUnary_inner.symm h₂
  unfold purePiece at hp
  exact (pureLowArityUnaryEquivSlice 0 1 rfl).symm.injective
    (Sum.inl.inj (congrArg Subtype.val (Sum.inr.inj hp)))

private theorem relClass_transport (D : Family) {n : ℕ} {x y : Fin n → Fin 4} {z : Fin 4}
    (h : x = y) (a : D.moduli n x z) : D.relClass n y z (h ▸ a) = D.relClass n x z a := by
  subst y
  rfl

theorem toSelectedBroken_class (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (i : Fin 3) (z : trineShearMorseField_adapted.morseTrajectorySlice p₁ p₀) :
    (withLocalEntries D discs).brokenClass ![0] 0 (toSelectedBroken D discs i z) = trineDiagonalBasis i := by
  unfold toSelectedBroken Pearl.OperationFamily.brokenClass
  rw [relClass_transport, relClass_transport]
  change (withLocalEntries D discs).relClass 1 ![0] 1 (purePiece D discs z) +
    (withLocalEntries D discs).relClass 1 ![1] 0 (antipodalPiece D discs i) = _
  have hzero : (withLocalEntries D discs).relClass 1 ![0] 1 (purePiece D discs z) = 0 := rfl
  rw [hzero, zero_add]
  change (withFirstEntry (withPureLowArity D discs)).relClass 1 ![1] 0 (antipodalPiece D discs i) = _
  rw [firstEntryEquiv_relClass]
  unfold antipodalPiece
  rw [Equiv.apply_symm_apply, FirstUnaryStrings.equivRaw_relClass, Equiv.apply_symm_apply]

local notation "Ψ" => rp3SymmetricField_adapted.flow

private theorem projective_flow (t : ℝ) (x : TrineLevel) :
    trineShearCoordinates (Φ t x) = Ψ t (trineShearCoordinates x) := by
  have h₁ := Floer.V5.Morse3.flow_apply trineShearMorseField_adapted Incidence.shearField_adapted
    projectiveTrineDiffeomorph.symm
    (projectiveTrineDiffeomorph.symm.mfderiv_apply_mpullback (by simp) Incidence.shearField) t x
  change Incidence.shearDiffeomorph (projectiveTrineDiffeomorph.symm (Φ t x)) =
    Ψ t (Incidence.shearDiffeomorph (projectiveTrineDiffeomorph.symm x))
  rw [← h₁]
  exact (Floer.V5.Morse3.flow_apply Incidence.shearField_adapted rp3SymmetricField_adapted
    Incidence.shearDiffeomorph (Incidence.shearDiffeomorph.mfderiv_apply_mpullback (by simp)
      rp3SymmetricField) t (projectiveTrineDiffeomorph.symm x)).symm

private theorem affine_mem_flow (k : Fin 4) {x : TrineLevel}
    (hx : trineShearCoordinates x ∈ affineOpen k) (t : ℝ) :
    trineShearCoordinates (Φ t x) ∈ affineOpen k := by
  rw [projective_flow]
  by_contra h
  have hh := projectiveFlow_not_mem_affineOpen rp3SymmetricField_adapted k
    (rp3SymmetricField_reflection k) (rp3_coordinateLine_critical k) h (-t)
  rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at hh
  exact hh hx

/-- The signed expanding homogeneous coordinate in the actual pivot-one chart. -/
@[expose] def branchCoordinate (x : TrineLevel) : ℝ :=
  affineChart (1 : Fin 4) (trineShearCoordinates x) (0 : Fin 3)

private theorem continuousAt_branchCoordinate {x : TrineLevel}
    (hx : trineShearCoordinates x ∈ affineOpen 1) : ContinuousAt branchCoordinate x := by
  have hc : ContinuousAt (affineChart (1 : Fin 4)) (trineShearCoordinates x) :=
    (continuousOn_affineChart 1).continuousAt ((isOpen_affineOpen 1).mem_nhds hx)
  exact (continuous_apply (0 : Fin 3)).continuousAt.comp
    (hc.comp trineShearCoordinates.continuous.continuousAt)

private theorem branchCoordinate_ne_zero {x : TrineLevel}
    (hx₀ : trineShearCoordinates x ∈ affineOpen 0) (hx₁ : trineShearCoordinates x ∈ affineOpen 1) :
    branchCoordinate x ≠ 0 := by
  have h := affineChart_zero_iff_not_mem_affineOpen (1 : Fin 4) hx₁ (0 : Fin 3)
  rw [show (1 : Fin 4).succAbove 0 = 0 by decide] at h
  exact fun he ↦ (h.1 he) hx₀

/-- The actual gradient orbit preserves its side of the pivot-one stable hyperplane. -/
theorem branch_sign_flow {x : TrineLevel}
    (hx₀ : trineShearCoordinates x ∈ affineOpen 0) (hx₁ : trineShearCoordinates x ∈ affineOpen 1)
    (t : ℝ) : 0 < branchCoordinate (Φ t x) ↔ 0 < branchCoordinate x := by
  let g (s : ℝ) := branchCoordinate (Φ s x)
  have hnc (s : ℝ) : g s ≠ 0 := branchCoordinate_ne_zero (affine_mem_flow 0 hx₀ s) (affine_mem_flow 1 hx₁ s)
  have hf : Continuous (fun s : ℝ ↦ Φ s x) := (Φ).continuous continuous_id continuous_const
  have hc : Continuous g := by
    apply continuous_iff_continuousAt.2
    intro s
    change ContinuousAt (branchCoordinate ∘ fun t : ℝ ↦ Φ t x) s
    have hAt := continuousAt_branchCoordinate (affine_mem_flow 1 hx₁ s)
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

private theorem midpoint_chart_membership
    (z : trineShearMorseField_adapted.morseTrajectorySlice p₁ p₀) :
    trineShearCoordinates z.val ∈ affineOpen 0 ∧ trineShearCoordinates z.val ∈ affineOpen 1 := by
  have h := trineShearMorseField_adapted.mem_morseTrajectorySlice.1 z.property
  refine ⟨(rp3SymmetricField_mem_stableSet_iff _ _).1
    ((FirstUnaryBreaks.stable_iff_projective 0 _).1 h.2.1) |>.1, ?_⟩
  have hu := trineShearCoordinates.continuous.continuousAt.tendsto.comp (Flow.mem_unstableSet.1 h.1)
  have hu' : trineShearCoordinates z.val ∈ (Ψ).unstableSet (coordinateLine 1) := by
    apply Flow.mem_unstableSet.2
    simpa only [comp_def, projective_flow, trineShearCoordinates_point] using hu
  exact (rp3SymmetricField_mem_unstableSet_iff _ _).1 hu' |>.1

/-- A limiting midpoint cut retains the original side of the actual Morse orbit. -/
theorem midpoint_cut_sign (x : ℕ → TrineLevel) (τ : ℕ → ℝ)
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
    exact (branch_sign_flow hc.1 hc.2 (τ n)).trans hs
  cases positive with
  | false =>
    have hw : branchCoordinate z.val ≤ 0 := le_of_tendsto hl
      (he.mono fun _ h ↦ le_of_not_gt (fun hh ↦ Bool.false_ne_true (h.1 hh)))
    exact ⟨fun h ↦ (not_lt_of_ge hw h).elim, fun h ↦ (Bool.false_ne_true h).elim⟩
  | true =>
    have hw : 0 ≤ branchCoordinate z.val := ge_of_tendsto hl (he.mono fun _ h ↦ (h.2 rfl).le)
    exact ⟨fun _ ↦ rfl, fun _ ↦ lt_of_le_of_ne hw (branchCoordinate_ne_zero hz.1 hz.2).symm⟩

private def shearDenominator (q : ℙ ℝ (Fin 4 → ℝ)) : ℝ :=
  affineChart (3 : Fin 4) q (1 : Fin 3) + affineChart (3 : Fin 4) q (2 : Fin 3) + 1

private theorem continuousAt_shearDenominator {q : ℙ ℝ (Fin 4 → ℝ)}
    (hq : q ∈ affineOpen 3) : ContinuousAt shearDenominator q := by
  have hc : ContinuousAt (affineChart (3 : Fin 4)) q :=
    (continuousOn_affineChart 3).continuousAt ((isOpen_affineOpen 3).mem_nhds hq)
  exact (((continuous_apply (1 : Fin 3)).continuousAt.comp hc).add
    ((continuous_apply (2 : Fin 3)).continuousAt.comp hc)).add continuousAt_const

private theorem shear_branch_formula {q : ℙ ℝ (Fin 4 → ℝ)} (hq₃ : q ∈ affineOpen 3)
    (hq₁ : Incidence.shearDiffeomorph q ∈ affineOpen 1) :
    shearDenominator q ≠ 0 ∧
      affineChart (1 : Fin 4) (Incidence.shearDiffeomorph q) (0 : Fin 3) =
        affineChart (3 : Fin 4) q (0 : Fin 3) / shearDenominator q := by
  induction q using Projectivization.ind with
  | h v hv =>
    have hv₃ : v 3 ≠ 0 := (mk_mem_affineOpen_iff _ _ _).1 hq₃
    have hvS : Incidence.shear v ≠ 0 := by
      intro h
      exact hv (Incidence.shear.injective (h.trans Incidence.shear.map_zero.symm))
    have hshear : Incidence.shearDiffeomorph (Projectivization.mk ℝ v hv) =
        Projectivization.mk ℝ (Incidence.shear v) hvS := by
      simp only [Incidence.shearDiffeomorph, coe_mapDiffeomorph, map_mk]
      rw [mk_eq_mk_iff']
      exact ⟨1, by rw [one_smul]; rfl⟩
    rw [hshear] at hq₁ ⊢
    have hv₁ : v 1 + v 2 + v 3 ≠ 0 := by
      have h := (mk_mem_affineOpen_iff _ _ _).1 hq₁
      simpa [Incidence.shear] using h
    have h₀ : (3 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide
    have h₁ : (3 : Fin 4).succAbove (1 : Fin 3) = 1 := by decide
    have h₂ : (3 : Fin 4).succAbove (2 : Fin 3) = 2 := by decide
    have h₃ : (1 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide
    simp only [shearDenominator, affineChart_mk, h₀, h₁, h₂, h₃]
    change v 1 / v 3 + v 2 / v 3 + 1 ≠ 0 ∧
      v 0 / (v 1 + v 2 + v 3) = (v 0 / v 3) / (v 1 / v 3 + v 2 / v 3 + 1)
    have he : v 1 / v 3 + v 2 / v 3 + 1 = (v 1 + v 2 + v 3) / v 3 := by
      field_simp [hv₃]
    rw [he]
    exact ⟨div_ne_zero hv₁ hv₃, by field_simp [hv₃, hv₁]⟩

private def axialProjective (i : Fin 3) (w : Circle) : ℙ ℝ (Fin 4 → ℝ) :=
  projectiveTrineHomeomorph.symm (Incidence.axialBoundary i w)

private theorem continuous_axialProjective (i : Fin 3) : Continuous (axialProjective i) :=
  projectiveTrineHomeomorph.symm.continuous.comp (continuous_axialBoundary i)

private theorem branch_factor_nonzero (i : Fin 3) :
    Incidence.normalFactor i / shearDenominator (axialProjective i (-1)) ≠ 0 := by
  have h := Incidence.axialBoundary_antipode_mem_normalNeighbourhood i
  have hn : Incidence.normalFactor i ≠ 0 := by
    intro he
    exact Incidence.axialBoundary_affineNormal_derivative_ne_zero i (by rw [he]; norm_num)
  exact div_ne_zero hn (shear_branch_formula h.1 h.2).1

private theorem eventually_axial_branch_formula (i : Fin 3) :
    ∀ᶠ w in 𝓝 (-1 : Circle),
      trineShearCoordinates (Incidence.axialBoundary i w) ∈ affineOpen 1 ∧
      branchCoordinate (Incidence.axialBoundary i w) =
        (Incidence.normalFactor i / shearDenominator (axialProjective i w)) *
          ((w : ℂ).im / (1 - (w : ℂ).re)) := by
  have hpre : ∀ᶠ w in 𝓝 (-1 : Circle), axialProjective i w ∈ Incidence.stableOneNormalNeighbourhood :=
    (continuous_axialProjective i).continuousAt.tendsto.eventually
      (Incidence.isOpen_stableOneNormalNeighbourhood.mem_nhds
        (Incidence.axialBoundary_antipode_mem_normalNeighbourhood i))
  filter_upwards [hpre] with w hw
  refine ⟨hw.2, ?_⟩
  change affineChart (1 : Fin 4) (Incidence.shearDiffeomorph (axialProjective i w)) 0 = _
  rw [(shear_branch_formula hw.1 hw.2).2]
  change affineChart (3 : Fin 4) (projectiveTrineHomeomorph.symm (Incidence.axialBoundary i w)) 0 /
    shearDenominator (axialProjective i w) = _
  rw [Incidence.axialBoundary_affineNormal]
  simp only [div_eq_mul_inv]
  ring

private def smallAngle (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem smallAngle_pos (n : ℕ) : 0 < smallAngle n := by unfold smallAngle; positivity

private theorem smallAngle_lt_pi (n : ℕ) : smallAngle n < Real.pi := by
  have hcast : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn : smallAngle n ≤ 1 := (inv_le_one₀ (by positivity : 0 < (n : ℝ) + 1)).2 (by linarith)
  exact hn.trans_lt (by linarith [Real.pi_gt_three])

private theorem smallAngle_limit : Tendsto smallAngle atTop (𝓝 0) := by
  apply (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (𝓝 0)).comp
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [Filter.tendsto_atTop.1 tendsto_natCast_atTop_atTop b] with n hn
  change b ≤ (n : ℝ) at hn
  change b ≤ (n : ℝ) + 1
  linarith

private def approachingMark (right : Bool) (n : ℕ) : Circle :=
  Circle.exp (if right then Real.pi + smallAngle n else Real.pi - smallAngle n)

private theorem approachingMark_im (right : Bool) (n : ℕ) :
    (approachingMark right n : ℂ).im = if right then -Real.sin (smallAngle n) else Real.sin (smallAngle n) := by
  cases right
  · change (Circle.exp (Real.pi - smallAngle n) : ℂ).im = Real.sin (smallAngle n)
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub]
  · change (Circle.exp (Real.pi + smallAngle n) : ℂ).im = -Real.sin (smallAngle n)
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, add_comm, Real.sin_add_pi]

/-- Approaching the actual antipode from either side in the ordered source circle. -/
def approachingPhase (right : Bool) (n : ℕ) : MinimumPhase := by
  have hs := (Real.sin_pos_of_pos_of_lt_pi (smallAngle_pos n) (smallAngle_lt_pi n)).ne'
  have hi : (approachingMark right n : ℂ).im ≠ 0 := by
    rw [approachingMark_im]
    cases right <;> simpa using hs
  refine ⟨approachingMark right n, fun h ↦ hi ?_, fun h ↦ hi ?_⟩
  · exact (congrArg (fun w : Circle ↦ (w : ℂ).im) h).trans (by simp)
  · exact (congrArg (fun w : Circle ↦ (w : ℂ).im) h).trans (by simp)

theorem approachingPhase_limit (right : Bool) :
    Tendsto (fun n ↦ (approachingPhase right n).val) atTop (𝓝 (-1 : Circle)) := by
  have hexp : Circle.exp Real.pi = -1 := by
    apply Circle.ext
    simp [Circle.coe_exp, Complex.exp_pi_mul_I]
  have hθ : Tendsto (fun n ↦ if right then Real.pi + smallAngle n else Real.pi - smallAngle n)
      atTop (𝓝 Real.pi) := by
    have hp : Tendsto (fun _ : ℕ ↦ Real.pi) atTop (𝓝 Real.pi) := tendsto_const_nhds
    cases right
    · simpa using hp.sub smallAngle_limit
    · simpa using hp.add smallAngle_limit
  simpa only [approachingPhase, approachingMark, comp_def, hexp] using
    Circle.exp.continuous.continuousAt.tendsto.comp hθ

private theorem axial_affine_zero (i : Fin 3) (w : MinimumPhase) :
    trineShearCoordinates (Incidence.axialBoundary i w.val) ∈ affineOpen 0 :=
  (rp3SymmetricField_mem_stableSet_iff _ _).1 ((FirstUnaryBreaks.stable_iff_projective 0 _).1
    ((axial_stable_minimum_iff i w.val).2 w.property.2)) |>.1

private theorem approachingPhase_branch_sign (i : Fin 3) (right : Bool) :
    let α := Incidence.normalFactor i / shearDenominator (axialProjective i (-1))
    ∀ᶠ n in atTop,
      trineShearCoordinates (Incidence.axialBoundary i (approachingPhase right n).val) ∈ affineOpen 1 ∧
      (0 < branchCoordinate (Incidence.axialBoundary i (approachingPhase right n).val) ↔
        if right then α < 0 else 0 < α) := by
  let w (n : ℕ) := (approachingPhase right n).val
  let g (w : Circle) := Incidence.normalFactor i / shearDenominator (axialProjective i w)
  have hlim := approachingPhase_limit right
  have hden : shearDenominator (axialProjective i (-1)) ≠ 0 := by
    have h := Incidence.axialBoundary_antipode_mem_normalNeighbourhood i
    exact (shear_branch_formula h.1 h.2).1
  have hcont : ContinuousAt g (-1) := by
    change ContinuousAt (fun w : Circle ↦ Incidence.normalFactor i /
      shearDenominator (axialProjective i w)) (-1)
    have hDenCont : ContinuousAt (shearDenominator ∘ axialProjective i) (-1) :=
      ContinuousAt.comp (g := shearDenominator) (f := axialProjective i) (x := (-1 : Circle))
        (continuousAt_shearDenominator (Incidence.axialBoundary_antipode_mem_normalNeighbourhood i).1)
        (continuous_axialProjective i).continuousAt
    exact continuousAt_const.div hDenCont hden
  have hα : Tendsto (fun n ↦ g (w n)) atTop (𝓝 (g (-1))) := hcont.tendsto.comp hlim
  have hαSign : ∀ᶠ n in atTop, (0 < g (w n) ↔ 0 < g (-1)) ∧ (g (w n) < 0 ↔ g (-1) < 0) := by
    rcases lt_or_gt_of_ne (branch_factor_nonzero i) with h | h
    · filter_upwards [hα.eventually (gt_mem_nhds h)] with n hn
      exact ⟨iff_of_false (not_lt_of_gt hn) (not_lt_of_gt h), iff_of_true hn h⟩
    · filter_upwards [hα.eventually (lt_mem_nhds h)] with n hn
      exact ⟨iff_of_true hn h, iff_of_false (not_lt_of_gt hn) (not_lt_of_gt h)⟩
  have hreal : Continuous (fun z : Circle ↦ 1 - (z : ℂ).re) :=
    continuous_const.sub (Complex.continuous_re.comp continuous_subtype_val)
  have hone : ∀ᶠ n in atTop, 0 < 1 - (w n : ℂ).re := by
    apply (hreal.continuousAt.tendsto.comp hlim).eventually
    apply lt_mem_nhds
    norm_num
  have hformula := hlim.eventually (eventually_axial_branch_formula i)
  filter_upwards [hαSign, hone, hformula] with n hn hpos hf
  refine ⟨hf.1, ?_⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi (smallAngle_pos n) (smallAngle_lt_pi n)
  change 0 < branchCoordinate (Incidence.axialBoundary i (approachingMark right n)) ↔
    if right then g (-1) < 0 else 0 < g (-1)
  have hEq := hf.2
  change branchCoordinate (Incidence.axialBoundary i (approachingMark right n)) =
    g (w n) * ((approachingMark right n : ℂ).im / (1 - (w n : ℂ).re)) at hEq
  rw [hEq, approachingMark_im, mul_pos_iff]
  cases right
  · have hB := div_pos hs hpos
    exact ⟨fun h ↦ hn.1.1 ((h.resolve_right fun h' ↦ (not_lt_of_gt hB) h'.2).1),
      fun h ↦ Or.inl ⟨hn.1.2 h, hB⟩⟩
  · have hB := div_neg_of_neg_of_pos (neg_lt_zero.2 hs) hpos
    exact ⟨fun h ↦ hn.2.1 ((h.resolve_left fun h' ↦ (not_lt_of_gt hB) h'.2).1),
      fun h ↦ Or.inr ⟨hn.2.2 h, hB⟩⟩

/-- The given pure trajectory occurs as the actual trailing ray of a sequence
of minimum-to-minimum configurations approaching the antipodal mark. -/
def IsAntipodalMorseEnd (i : Fin 3) (z : trineShearMorseField_adapted.morseTrajectorySlice p₁ p₀) : Prop :=
  ∃ (w : ℕ → MinimumPhase) (τ : ℕ → ℝ),
    Tendsto (fun n ↦ (w n).val) atTop (𝓝 (-1 : Circle)) ∧ Tendsto τ atTop atTop ∧
    DiscGromovConverges trineProductForm (fun n ↦ (fromPhase i (w n)).disc.map.val)
      (fun n ↦ (fromPhase i (w n)).disc.mark 0)
      (FirstUnaryNativeConvergence.nativeStableTarget (trineRelativeMaslov_diagonalBasis i)
        (antipodalFirst i)) ∧
    Tendsto (fun n ↦ ((fromPhase i (w n)).disc.mark 1 : ℂ)) atTop
      (𝓝 ((antipodalFirst i).disc.mark 1 : ℂ)) ∧
    (∀ n, (fromPhase i (w n)).output.curve = (antipodalFirst i).output.curve) ∧
    (∀ t : Ici (0 : ℝ), Tendsto (fun n ↦ (fromPhase i (w n)).input.curve t) atTop
      (𝓝 ((antipodalFirst i).input.curve t))) ∧
    (∀ n, F (Φ (τ n) (Incidence.axialBoundary i (w n).val)) = (1 : ℝ) / 2) ∧
    ∀ t : ℝ, Tendsto (fun n ↦ Φ (τ n + t) (Incidence.axialBoundary i (w n).val)) atTop
      (𝓝 (Φ t z.val))

private theorem each_side_realized (i : Fin 3) (positive : Bool) :
    ∃ z : trineShearMorseField_adapted.morseTrajectorySlice p₁ p₀,
      (0 < branchCoordinate z.val ↔ positive = true) ∧ IsAntipodalMorseEnd i z := by
  let α := Incidence.normalFactor i / shearDenominator (axialProjective i (-1))
  have hChoice : ∃ right : Bool, (if right then α < 0 else 0 < α) ↔ positive = true := by
    rcases lt_or_gt_of_ne (show α ≠ 0 from branch_factor_nonzero i) with h | h
    · cases positive
      · exact ⟨false, by simp [not_lt_of_gt h]⟩
      · exact ⟨true, by simp [h]⟩
    · cases positive
      · exact ⟨true, by simp [not_lt_of_gt h]⟩
      · exact ⟨false, by simp [h]⟩
  obtain ⟨right, hRight⟩ := hChoice
  obtain ⟨σ, τ, z, hσ, hτ, hG, hMark, hOut, hIn, hcut, htail⟩ :=
    actual_antipodal_morse_end i (approachingPhase right) (approachingPhase_limit right)
  let w := approachingPhase right ∘ σ
  have hsign := hσ.tendsto_atTop.eventually (approachingPhase_branch_sign i right)
  have hCharts : ∀ᶠ n in atTop, trineShearCoordinates (Incidence.axialBoundary i (w n).val) ∈
      affineOpen 0 ∧ trineShearCoordinates (Incidence.axialBoundary i (w n).val) ∈ affineOpen 1 :=
    hsign.mono fun n h ↦ ⟨axial_affine_zero i (w n), h.1⟩
  have hSide : ∀ᶠ n in atTop, (0 < branchCoordinate (Incidence.axialBoundary i (w n).val)) ↔
      positive = true := hsign.mono (fun _ h ↦ h.2.trans hRight)
  have hmid : Tendsto (fun n ↦ Φ (τ n) (Incidence.axialBoundary i (w n).val)) atTop (𝓝 z.val) := by
    simpa only [w, comp_def, add_zero, Flow.map_zero_apply] using htail 0
  refine ⟨z, midpoint_cut_sign (fun n ↦ Incidence.axialBoundary i (w n).val) τ z positive
    hmid hCharts hSide, ?_⟩
  exact ⟨w, τ, (approachingPhase_limit right).comp hσ.tendsto_atTop, hτ, hG, hMark, hOut, hIn, hcut, htail⟩

/-- Both actual (1\to0) Morse trajectories occur at the antipodal end. The two
directions of approach give different signs, so the checked two-element slice is exhausted. -/
theorem all_antipodal_morse_ends_realized (i : Fin 3)
    (z : trineShearMorseField_adapted.morseTrajectorySlice p₁ p₀) : IsAntipodalMorseEnd i z := by
  obtain ⟨a, ha, haEnd⟩ := each_side_realized i true
  obtain ⟨b, hb, hbEnd⟩ := each_side_realized i false
  have hne : a ≠ b := by
    intro h
    subst b
    exact Bool.false_ne_true (hb.1 (ha.2 rfl))
  let e := (unaryEquivSlice 0 1 rfl).symm.trans (unaryEquivBool 0 1 rfl)
  have hne' : e a ≠ e b := e.injective.ne hne
  have h : e z = e a ∨ e z = e b := by
    cases ea : e a <;> cases eb : e b <;> cases ez : e z <;> simp_all
  rcases h with h | h
  · exact (e.injective h).symm ▸ haEnd
  · exact (e.injective h).symm ▸ hbEnd

theorem antipodal_morse_end_count (i : Fin 3) :
    Nat.card {z : trineShearMorseField_adapted.morseTrajectorySlice p₁ p₀ // IsAntipodalMorseEnd i z} = 2 :=
  (Nat.card_congr (Equiv.subtypeUnivEquiv (all_antipodal_morse_ends_realized i))).trans
    ((Nat.card_congr ((unaryEquivSlice 0 1 rfl).symm.trans (unaryEquivBool 0 1 rfl))).trans (by simp))

/-- Each class contributes two distinct, geometrically realized elements of the
actual length-one insertion summand. -/
theorem selected_antipodal_morse_end_count
    (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc) (i : Fin 3) :
    Nat.card (Set.range (toSelectedBroken D discs i)) = 2 :=
  (Nat.card_congr (Equiv.ofInjective _ (toSelectedBroken_injective D discs i)).symm).trans
    ((Nat.card_congr ((unaryEquivSlice 0 1 rfl).symm.trans (unaryEquivBool 0 1 rfl))).trans (by simp))

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
