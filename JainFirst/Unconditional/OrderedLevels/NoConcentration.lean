module

public import JainFirst.Unconditional.OrderedLevels.Interfaces

/-!
# Ordered principal levels, package P2: no concentration off the concentration set

`ProfileNoConcentration G`: the translated strips `levelWindow u c` of a selected profile do not concentrate off
the profile's concentration set, at any positive threshold.

The proof is the standard one and uses only two fields of the profile: `concentration_subset` and
`compact_mass` (convergence of the original mass on the translated footprint of every compact window away from
the concentration set to the mass of the filled limit strip). Fix `δ > 0` and a point `z` of the closed strip off
the finite set `Z`. A small closed disc around `z` misses `Z`, and since the limit density is integrable its mass
on the closed strip part of a shrinking closed disc tends to the mass of a single point, which is zero; so there is
a radius `r` with limit mass `< δ`. By `compact_mass` the original mass on the translated footprint of that disc is
eventually `< δ`, and by the exact shift identity `Strip.longitudinalShift_mass` and monotonicity of nonnegative set
integrals the translated strips have mass `< δ` on `ball z r ∩ complexStrip`.

The lemma is proved first for every `Floer.V4.NativeSelectedStripProfile` (any compact boundaryless target and
embedding, so it also serves the trine profiles), then specialized to the selected profiles of the literal stage
pair.
-/

@[expose] public noncomputable section

open Filter Metric MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.OrderedLevels

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.StripCompactness JainFirst.Unconditional.EquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

/-- An integrable density on the complex plane has mass `< δ` on the closed strip part of some closed disc of
radius `r ∈ (0, ρ)` around any point. -/
theorem exists_closedBall_strip_setIntegral_lt {f : ℂ → ℝ} (hf : Integrable f) (z : ℂ) {ρ δ : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ r > (0 : ℝ), r < ρ ∧ ∫ ζ in closedBall z r ∩ complexStrip, f ζ < δ := by
  let s : ℕ → Set ℂ := fun n ↦ closedBall z (1 / ((n : ℝ) + 1)) ∩ complexStrip
  have hsm (n : ℕ) : MeasurableSet (s n) :=
    measurableSet_closedBall.inter isClosed_complexStrip.measurableSet
  have hanti : Antitone s := by
    intro m n hmn
    refine inter_subset_inter_left _ (closedBall_subset_closedBall ?_)
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    linarith
  have hT := tendsto_setIntegral_of_antitone (μ := volume) (f := f) hsm hanti ⟨0, hf.integrableOn⟩
  have hzero : (∫ ζ in ⋂ n, s n, f ζ) = 0 := by
    refine setIntegral_measure_zero f (measure_mono_null ?_ (measure_singleton z))
    intro w hw
    rw [mem_iInter] at hw
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
    exact (not_le.2 hn) (mem_closedBall.1 (hw n).1)
  rw [hzero] at hT
  obtain ⟨n, hn, hn'⟩ := ((hT.eventually (gt_mem_nhds hδ)).and
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hρ))).exists
  exact ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat, hn', hn⟩

section General

variable {Em Hm M W : Type} [NormedAddCommGroup Em] [NormedSpace ℝ Em] [FiniteDimensional ℝ Em]
  [TopologicalSpace Hm] {I : ModelWithCorners ℝ Em Hm} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {x y : HamiltonianChord A L₀ L₁}

/-- **Window lemma, general form.** For every selected native profile of a sequence `u` with centres `c`, the
translated strips `levelWindow u c` have no energy concentration off the profile's concentration set, at every
positive threshold. -/
theorem nativeSelectedStripProfile_noConcentrationOff {hω : form.IsSymplectic} {e : M → W}
    {u : ℕ → Strip A x y} {c : ℕ → ℝ} {χ : ℝ} (p : NativeSelectedStripProfile hω e u c χ) :
    NoConcentrationOff (levelWindow u c) p.concentration := by
  refine ⟨p.concentration_subset, fun δ hδ z hz ↦ ?_⟩
  have hopen : IsOpen ((p.concentration : Set ℂ)ᶜ) :=
    p.concentration.finite_toSet.isClosed.isOpen_compl
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen z hz.2
  obtain ⟨r, hr, hrρ, hsmall⟩ :=
    exists_closedBall_strip_setIntegral_lt p.strip.integrable_complexDensity z hρ hδ
  have hK : IsCompact (closedBall z r ∩ complexStrip) :=
    (isCompact_closedBall z r).inter_right isClosed_complexStrip
  have hKsub : closedBall z r ∩ complexStrip ⊆ complexStrip \ ↑p.concentration :=
    fun w hw ↦ ⟨hw.2, hball (closedBall_subset_ball hrρ hw.1)⟩
  refine ⟨r, hr, ?_⟩
  filter_upwards [(p.compact_mass _ hK hKsub).eventually (gt_mem_nhds hsmall)] with n hn
  have hmass := (u n).longitudinalShift_mass (c n) hK.measurableSet
  calc ∫ ζ in ball z r ∩ complexStrip, (levelWindow u c n).complexDensity ζ
      ≤ ∫ ζ in closedBall z r ∩ complexStrip, (levelWindow u c n).complexDensity ζ :=
        setIntegral_mono_set (levelWindow u c n).integrable_complexDensity.integrableOn
          (Eventually.of_forall (levelWindow u c n).complexDensity_nonneg)
          (Eventually.of_forall (inter_subset_inter_left _ ball_subset_closedBall))
    _ = ∫ ζ in affineFootprint (c n : ℂ) 1 (closedBall z r ∩ complexStrip), (u n).complexDensity ζ :=
        hmass
    _ < δ := hn

end General

section Window

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)

omit [Fintype V] [DecidableEq E] in
/-- **Package P2.** The selected profiles of the literal stage pair do not concentrate off their concentration
sets, at any positive threshold. -/
theorem profileNoConcentration : ProfileNoConcentration G :=
  fun p ↦ nativeSelectedStripProfile_noConcentrationOff p

end Window

end JainFirst.Unconditional.OrderedLevels

/-- info: 'JainFirst.Unconditional.OrderedLevels.exists_closedBall_strip_setIntegral_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrderedLevels.exists_closedBall_strip_setIntegral_lt

/-- info: 'JainFirst.Unconditional.OrderedLevels.nativeSelectedStripProfile_noConcentrationOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrderedLevels.nativeSelectedStripProfile_noConcentrationOff

/-- info: 'JainFirst.Unconditional.OrderedLevels.profileNoConcentration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrderedLevels.profileNoConcentration
