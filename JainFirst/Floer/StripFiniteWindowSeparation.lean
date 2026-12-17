module

public import JainFirst.Floer.StripShiftSeparation
public import JainFirst.Floer.StripEndTopology

/-!
# Finite-window detection of a nonzero longitudinal shift

Every nonstationary native strip detects all shifts outside a prescribed
neighborhood of zero on one fixed finite physical window.  The observation
window is in the unshifted component coordinates; it does not require the
shifted maps to be close on the whole compactified strip square.

Compactify the shift parameter by the two actual native chord limits.  At
each finite nonzero shift, translation freeness supplies a finite observation.
At either infinite shift, nonstationarity supplies an observation different
from that end chord.  A finite subcover of the compact parameter complement
then gives one positive separation and one bounded observation window.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

/-- A fixed finite observation, extended continuously to both infinite
shift parameters using the original compactified strip map. -/
private def finiteShiftObservation (u : Strip A input output)
    (s : ℝ) (t : ChordInterval) (a : EReal) : ℝ :=
  dist ((compactStripShift s u.map) (stripParameterHomeomorph a, t))
    (u.map (stripParameter s, t))

private theorem continuous_finiteShiftObservation (u : Strip A input output)
    (s : ℝ) (t : ChordInterval) : Continuous (finiteShiftObservation u s t) :=
  ((compactStripShift s u.map).continuous.comp
    (stripParameterHomeomorph.continuous.prodMk continuous_const)).dist continuous_const

private theorem finiteShiftObservation_coe (u : Strip A input output)
    (s a : ℝ) (t : ChordInterval) :
    finiteShiftObservation u s t (a : EReal) =
      dist (u.map (stripParameter (s + a), t)) (u.map (stripParameter s, t)) := by
  simp only [finiteShiftObservation, stripParameterHomeomorph_coe,
    compactStripShift_finite, add_comm a s]

private theorem exists_positive_finiteShiftObservation (u : Strip A input output)
    (hu : u.Nonstationary) (a : EReal) (ha : a ≠ (0 : ℝ)) :
    ∃ (s : ℝ) (t : ChordInterval), 0 < finiteShiftObservation u s t a := by
  induction a using EReal.rec with
  | bot =>
    have hSpot : ∃ (s : ℝ) (t : ChordInterval),
        output.val t ≠ u.map (stripParameter s, t) := by
      by_contra! h
      obtain ⟨s, s', t, hne⟩ := hu
      exact hne ((h s t).symm.trans (h s' t))
    obtain ⟨s, t, hst⟩ := hSpot
    refine ⟨s, t, ?_⟩
    simpa only [finiteShiftObservation, stripParameterHomeomorph_bot,
      compactStripShift_apply, JainFirst.Native.BlockG2.lengthShift_start,
      u.atOutput] using dist_pos.mpr hst
  | coe a =>
    have ha₀ : a ≠ 0 := by
      intro he
      exact ha (congrArg ((↑) : ℝ → EReal) he)
    have hne : compactStripShift a u.map ≠ u.map :=
      mt (u.compactStripShift_eq_self_iff hu a).1 ha₀
    have hSpot : ∃ (s : ℝ) (t : ChordInterval),
        u.map (stripParameter (s + a), t) ≠ u.map (stripParameter s, t) := by
      by_contra! h
      exact hne (compactStripMap_ext fun s t ↦
        (compactStripShift_finite a u.map s t).trans (h s t))
    obtain ⟨s, t, hst⟩ := hSpot
    exact ⟨s, t, (finiteShiftObservation_coe u s a t).symm ▸ dist_pos.mpr hst⟩
  | top =>
    have hSpot : ∃ (s : ℝ) (t : ChordInterval),
        input.val t ≠ u.map (stripParameter s, t) := by
      by_contra! h
      obtain ⟨s, s', t, hne⟩ := hu
      exact hne ((h s t).symm.trans (h s' t))
    obtain ⟨s, t, hst⟩ := hSpot
    refine ⟨s, t, ?_⟩
    simpa only [finiteShiftObservation, stripParameterHomeomorph_top,
      compactStripShift_apply, JainFirst.Native.BlockG2.lengthShift_finish,
      u.atInput] using dist_pos.mpr hst

/-- One finite physical window detects every longitudinal self-shift whose
absolute size is at least the prescribed positive number.  Both the window
and its positive separation are fixed before the shift is chosen. -/
theorem Strip.exists_finiteWindow_self_shift_separation
    (u : Strip A input output) (hu : u.Nonstationary) {η : ℝ} (hη : 0 < η) :
    ∃ B > (0 : ℝ), ∃ d > (0 : ℝ), ∀ a : ℝ, η ≤ |a| →
      ∃ (s : ℝ) (t : ChordInterval), |s| ≤ B ∧
        d ≤ dist (u.map (stripParameter (s + a), t)) (u.map (stripParameter s, t)) := by
  classical
  let K : Set EReal := (Ioo ((-η : ℝ) : EReal) (η : EReal))ᶜ
  have hK : IsCompact K := isOpen_Ioo.isClosed_compl.isCompact
  have hKnon : K.Nonempty := ⟨⊤, by simp [K]⟩
  have hNonzero (a : K) : a.val ≠ (0 : ℝ) := by
    intro ha
    apply a.property
    rw [ha]
    exact ⟨EReal.coe_lt_coe_iff.mpr (neg_neg_of_pos hη),
      EReal.coe_lt_coe_iff.mpr hη⟩
  choose pos time hPositive using
    fun a : K ↦ exists_positive_finiteShiftObservation u hu a.val (hNonzero a)
  let separation (a : K) : ℝ := finiteShiftObservation u (pos a) (time a) a.val / 2
  have hSeparation (a : K) : 0 < separation a := half_pos (hPositive a)
  let U (a : K) : Set EReal :=
    {b | separation a < finiteShiftObservation u (pos a) (time a) b}
  have hOpen (a : K) : IsOpen (U a) :=
    isOpen_lt continuous_const (continuous_finiteShiftObservation u (pos a) (time a))
  have hMem (a : K) : a.val ∈ U a := half_lt_self (hPositive a)
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover U hOpen
    (fun a ha ↦ mem_iUnion.mpr ⟨⟨a, ha⟩, hMem ⟨a, ha⟩⟩)
  have hFnon : F.Nonempty := by
    obtain ⟨a, ha⟩ := hKnon
    obtain ⟨b, hb, _⟩ := mem_iUnion₂.mp (hF ha)
    exact ⟨b, hb⟩
  let d := F.inf' hFnon separation
  have hd : 0 < d := (Finset.lt_inf'_iff hFnon).mpr (fun a _ ↦ hSeparation a)
  let B : ℝ := 1 + ∑ a ∈ F, |pos a|
  have hB : 0 < B := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun a _ ↦ abs_nonneg (pos a))
  refine ⟨B, hB, d, hd, fun a ha ↦ ?_⟩
  have haK : (a : EReal) ∈ K := by
    intro h
    exact (not_lt_of_ge ha) (abs_lt.mpr
      ⟨EReal.coe_lt_coe_iff.mp h.1, EReal.coe_lt_coe_iff.mp h.2⟩)
  obtain ⟨b, hb, hObs⟩ := mem_iUnion₂.mp (hF haK)
  have hPos : |pos b| ≤ B := by
    have hs := Finset.single_le_sum (f := fun a ↦ |pos a|)
      (fun a _ ↦ abs_nonneg (pos a)) hb
    dsimp only [B]
    linarith
  refine ⟨pos b, time b, hPos, ?_⟩
  have hSep : d ≤ finiteShiftObservation u (pos b) (time b) (a : EReal) :=
    (Finset.inf'_le separation hb).trans hObs.le
  exact (finiteShiftObservation_coe u (pos b) a (time b)) ▸ hSep

/-- Contrapositive form suited to comparisons on the original exterior
windows of a physical splice: uniformly small self-displacement on the one
finite window forces the translating parameter to be small. -/
theorem Strip.exists_finiteWindow_translation_small
    (u : Strip A input output) (hu : u.Nonstationary) {η : ℝ} (hη : 0 < η) :
    ∃ B > (0 : ℝ), ∃ d > (0 : ℝ), ∀ a : ℝ,
      (∀ (s : ℝ), |s| ≤ B → ∀ t : ChordInterval,
        dist (u.map (stripParameter (s + a), t)) (u.map (stripParameter s, t)) < d) →
      |a| < η := by
  obtain ⟨B, hB, d, hd, hSeparation⟩ := u.exists_finiteWindow_self_shift_separation hu hη
  refine ⟨B, hB, d, hd, fun a hClose ↦ lt_of_not_ge ?_⟩
  intro ha
  obtain ⟨s, t, hs, hDist⟩ := hSeparation a ha
  exact (hClose s hs t).not_ge hDist

end JainFirst.Floer
