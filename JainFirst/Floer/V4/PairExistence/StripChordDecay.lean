module

public import JainFirst.NativeInterface.Ends
import JainFirst.StripLevelsMatching
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.Ends

/-!
# Chart containment and stationary decay at actual chord ends

The compactified strip puts every compact chord segment in a prescribed open ambient
neighborhood for sufficiently large strip coordinate at the corresponding end.
Stationary strips have identically zero coordinate difference from the actual
Hamiltonian chord, including when the chord is nonconstant in strip time.
-/

public noncomputable section

open Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- The actual strip lies eventually in every open neighborhood of its compact chord segment.
The same statement covers both ends and time segments meeting either Lagrangian side. -/
theorem Strip.exists_end_mapsTo_of_isOpen (u : Strip D input output) (out : Bool)
    {K : Set ℝ} (hK : IsCompact K) {U : Set M} (hU : IsOpen U)
    (hChord : ∀ t ∈ K, (if out then output else input).val (chordParameter t) ∈ U) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ s t, t ∈ K → (if out then s ≤ -R else R ≤ s) →
      stripMap u.map (s, t) ∈ U := by
  let q : ChordInterval := if out then chordStart else chordFinish
  let C := chordParameter '' K
  have hC : IsCompact C := hK.image continuous_projIcc
  have hqC : ({q} : Set ChordInterval) ×ˢ C ⊆ u.map ⁻¹' U := by
    rintro ⟨r, v⟩ ⟨hr, hv⟩
    obtain rfl := mem_singleton_iff.mp hr
    obtain ⟨t, ht, rfl⟩ := hv
    change u.map (q, chordParameter t) ∈ U
    cases out
    · simpa only [q, Bool.false_eq_true, ite_false, u.atInput] using hChord t ht
    · simpa only [q, ite_true, u.atOutput] using hChord t ht
  obtain ⟨V, W, hV, _, hqV, hCW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hC (hU.preimage u.map.continuous) hqC
  have hVq : V ∈ 𝓝 q := hV.mem_nhds (hqV (mem_singleton q))
  cases out
  · obtain ⟨r, hr⟩ := eventually_atTop.1 (stripParameter_tendsto_atTop.eventually hVq)
    refine ⟨max 0 r, le_max_left _ _, fun s t ht hs ↦ ?_⟩
    exact hVW ⟨hr s ((le_max_right 0 r).trans hs), hCW (mem_image_of_mem _ ht)⟩
  · obtain ⟨r, hr⟩ := eventually_atBot.1 (stripParameter_tendsto_atBot.eventually hVq)
    refine ⟨max 0 (-r), le_max_left _ _, fun s t ht hs ↦ ?_⟩
    have hr' : -(max 0 (-r)) ≤ r := by
      simpa only [neg_neg] using neg_le_neg (le_max_right 0 (-r))
    exact hVW ⟨hr s (hs.trans hr'), hCW (mem_image_of_mem _ ht)⟩

/-- On a stationary strip, every slice is both endpoint chords. -/
theorem Strip.stripMap_eq_chord_of_not_nonstationary (u : Strip D input output)
    (hu : ¬ u.Nonstationary) (out : Bool) (z : ℝ × ℝ) :
    stripMap u.map z = (if out then output else input).val (chordParameter z.2) := by
  have he (s : ℝ) : u.slice s = u.slice z.1 := by
    ext t
    exact not_ne_iff.mp (fun h ↦ hu ⟨s, z.1, t, h⟩)
  have he' : u.slice = fun _ ↦ u.slice z.1 := funext he
  have hin := u.tendsto_slice_atInput
  have hout := u.tendsto_slice_atOutput
  rw [he'] at hin hout
  have h₁ : u.slice z.1 = input.val := tendsto_nhds_unique tendsto_const_nhds hin
  have h₀ : u.slice z.1 = output.val := tendsto_nhds_unique tendsto_const_nhds hout
  cases out
  · exact congrArg (fun g : C(ChordInterval, M) ↦ g (chordParameter z.2)) h₁
  · exact congrArg (fun g : C(ChordInterval, M) ↦ g (chordParameter z.2)) h₀

/-- A stationary native strip satisfies the literal all-orders chord decay at every rate. -/
theorem Strip.exponentialChordAsymptotics_of_not_nonstationary (u : Strip D input output)
    (hu : ¬ u.Nonstationary) (rate : ℝ) :
    NativeInterface.ExponentialChordAsymptotics D u rate := by
  intro out x₀ K _ _ hK k
  have hmap := u.stripMap_eq_chord_of_not_nonstationary hu out
  have hzero : (fun z : ℝ × ℝ ↦ extChartAt I x₀ (stripMap u.map z) -
      extChartAt I x₀ ((if out then output else input).val (chordParameter z.2))) = 0 := by
    funext z
    rw [hmap, sub_self, Pi.zero_apply]
  refine ⟨0, 0, le_rfl, le_rfl, fun s t ht _ ↦ ⟨?_, ?_⟩⟩
  · exact (hmap (s, t)).symm ▸ hK t ht
  · rw [hzero, iteratedFDerivWithin_zero]
    simp

end JainFirst.Floer
