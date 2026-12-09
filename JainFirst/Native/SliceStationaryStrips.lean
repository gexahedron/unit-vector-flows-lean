module

public import JainFirst.Native.SliceCornerChords
public import JainFirst.StripLevelsMatching
import all JainFirst.Native.SliceCornerChords
import all JainFirst.Floer.Strip

/-!
# Identification of stationary main components

Stationarity in the translation coordinate identifies the whole compactified
strip with a constant corner strip, including its two asymptotic edges. Zero
energy implies stationarity by the native energy theorem. Thus the possible
constant main components of the bubble stratum are uniquely determined; there
is no assertion here that a disc attachment has a gluing collar.
-/

public noncomputable section

open Filter Function Set TauCeti JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem continuous_stripParameter : Continuous stripParameter := by
  apply Continuous.subtype_mk
  change Continuous (fun s : ℝ ↦ (1 + s / Real.sqrt (1 + s ^ 2)) / 2)
  exact (continuous_const.add (continuous_id.div
    (continuous_const.add (continuous_id.pow 2)).sqrt
    (fun s ↦ ne_of_gt (Real.sqrt_pos.2
      (show 0 < 1 + s ^ 2 by linarith [sq_nonneg s]))))).div_const 2

private theorem denseRange_stripParameter : DenseRange stripParameter := by
  have hc : IsPreconnected (closure (range stripParameter)) :=
    (isPreconnected_range continuous_stripParameter).closure
  have h₀ : chordStart ∈ closure (range stripParameter) :=
    mem_closure_of_tendsto stripParameter_tendsto_atBot
      (Eventually.of_forall fun s ↦ mem_range_self s)
  have h₁ : chordFinish ∈ closure (range stripParameter) :=
    mem_closure_of_tendsto stripParameter_tendsto_atTop
      (Eventually.of_forall fun s ↦ mem_range_self s)
  intro r
  exact hc.Icc_subset h₀ h₁ ⟨r.property.1, r.property.2⟩

/-- A stationary native strip is constant on the entire compactified square. -/
theorem stationary_strip_map {t : ℝ} {input output : Chord t}
    (u : Strip stripData input output) (hu : ¬u.Nonstationary) :
    u.map = ContinuousMap.const _ (output.val chordStart) := by
  have hs (s : ℝ) : u.slice s = u.slice 0 := by
    apply ContinuousMap.ext
    intro r
    by_contra h
    exact hu ⟨s, 0, r, h⟩
  have he : (u.map.curry : ChordInterval → C(ChordInterval, Fin 3 → UnitSphere)) =
      fun _ ↦ u.slice 0 :=
    denseRange_stripParameter.equalizer u.map.curry.continuous continuous_const (funext hs)
  apply ContinuousMap.ext
  rintro ⟨s, r⟩
  have hs' := congrArg (fun f : ChordInterval → C(ChordInterval, Fin 3 → UnitSphere) ↦
    f s r) he
  have h₀ := congrArg (fun f : ChordInterval → C(ChordInterval, Fin 3 → UnitSphere) ↦
    f chordStart r) he
  change u.map (s, r) = u.slice 0 r at hs'
  change u.map (chordStart, r) = u.slice 0 r at h₀
  rw [u.atOutput] at h₀
  exact hs'.trans (h₀.symm.trans (chord_constant output r))

/-- A stationary strip cannot connect two different native chords. -/
theorem stationary_strip_endpoints {t : ℝ} {input output : Chord t}
    (u : Strip stripData input output) (hu : ¬u.Nonstationary) : input = output := by
  have hm := stationary_strip_map u hu
  apply Subtype.ext
  apply ContinuousMap.ext
  intro r
  have h := congrArg (fun m : C(ChordInterval × ChordInterval, Fin 3 → UnitSphere) ↦
    m (chordFinish, r)) hm
  exact (u.atInput r).symm.trans (h.trans (chord_constant output r).symm)

/-- A zero-energy native strip is the constant map at its output corner. -/
theorem zeroEnergy_strip_map {t : ℝ} {input output : Chord t}
    (u : Strip stripData input output) (hu : u.energy = 0) :
    u.map = ContinuousMap.const _ (output.val chordStart) :=
  stationary_strip_map u (u.not_nonstationary_of_energy_zero stripData_hamiltonian hu)

/-- The constant strip at a specified corner is the unique stationary native strip there. -/
theorem stationary_strip_unique {t : ℝ} (p : Corner t)
    (u : Strip stripData (cornerChord p) (cornerChord p)) (hu : ¬u.Nonstationary) :
    u = constantStrip p := by
  have hm : u.map = (constantStrip p).map := stationary_strip_map u hu
  have hext (a b : Strip stripData (cornerChord p) (cornerChord p))
      (h : a.map = b.map) : a = b := by
    cases a
    cases b
    cases h
    rfl
  exact hext u (constantStrip p) hm

/-- Positive energy is necessary for every nonstationary strip in this vertex block. -/
theorem nonstationary_strip_energy_pos {t : ℝ} {input output : Chord t}
    (u : Strip stripData input output) (hu : u.Nonstationary) : 0 < u.energy :=
  u.energy_pos_of_nonstationary stripData_hamiltonian hu

end JainFirst.Native.Slice.Block
