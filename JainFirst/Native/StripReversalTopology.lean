module

public import JainFirst.Native.StripReversal
public import Mathlib.Topology.Homeomorph.Quotient
import all JainFirst.Floer.StripTopologyCore

/-!
# Reversal on native chord and strip spaces

The literal reversal is a homeomorphism for the existing compact-open strip
and translation-quotient topologies. Longitudinal translation changes its sign
under reversal. No topology or map on a solution space is supplied as data.
-/

@[expose] public noncomputable section

open Function Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer.StripAntiSymmetry

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  (A : StripAntiSymmetry D L₀ L₁)

/-- The actual target transformation acts continuously on chord maps. -/
theorem continuous_chord : Continuous (A.chord : HamiltonianChord D L₀ L₁ → _) := by
  have h : Continuous (fun x : HamiltonianChord D L₀ L₁ ↦
      (⟨A.map, A.map.contMDiff.continuous⟩ : C(M, M)).comp x.val) :=
    (ContinuousMap.continuous_postcomp
    (⟨A.map, A.map.contMDiff.continuous⟩ : C(M, M))).comp continuous_subtype_val
  exact h.subtype_mk _

/-- The native Hamiltonian chord space carries the induced involution. -/
def chordHomeomorph : HamiltonianChord D L₀ L₁ ≃ₜ HamiltonianChord D L₀ L₁ where
  toFun := A.chord
  invFun := A.chord
  left_inv := A.chord_twice
  right_inv := A.chord_twice
  continuous_toFun := A.continuous_chord
  continuous_invFun := A.continuous_chord

/-- Reversal is continuous on the actual compactified maps. -/
theorem continuous_compactMap : Continuous (A.compactMap : C(Square, M) → C(Square, M)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : C(Square, M) × Square ↦ A.compactMap p.1 p.2)
  simp only [compactMap_apply]
  apply A.map.contMDiff.continuous.comp
  exact continuous_eval.comp (continuous_fst.prodMk
    ((continuous_reflectStripLength.comp continuous_snd.fst).prodMk continuous_snd.snd))

/-- A compactified longitudinal translate reverses to the opposite translate. -/
theorem compactMap_shift (a : ℝ) (u : C(Square, M)) :
    A.compactMap (compactStripShift a u) = compactStripShift (-a) (A.compactMap u) := by
  apply compactStripMap_ext
  intro s t
  simp only [compactMap_finite, compactStripShift_finite, neg_add, neg_neg]

variable {input output : HamiltonianChord D L₀ L₁}

/-- Reversal is continuous for the existing native strip topology. -/
theorem continuous_strip : Continuous (A.strip : Strip D input output → _) := by
  apply continuous_induced_rng.2
  exact A.continuous_compactMap.comp continuous_induced_dom

/-- Applying the same geometric reversal to the opposite-end strip, with
its double-transformed end labels identified with the original chords. -/
def returnStrip (u : Strip D (A.chord output) (A.chord input)) : Strip D input output where
  map := (A.strip u).map
  atOutput t := by simpa only [A.chord_twice] using (A.strip u).atOutput t
  atInput t := by simpa only [A.chord_twice] using (A.strip u).atInput t
  atLower := (A.strip u).atLower
  atUpper := (A.strip u).atUpper
  smooth := (A.strip u).smooth
  equation := (A.strip u).equation
  finiteEnergy := (A.strip u).finiteEnergy

@[simp] theorem returnStrip_map (u : Strip D (A.chord output) (A.chord input)) :
    (A.returnStrip u).map = A.compactMap u.map := rfl

private theorem strip_ext_map {u v : Strip D input output} (h : u.map = v.map) : u = v := by
  cases u
  cases v
  cases h
  rfl

@[simp] theorem returnStrip_strip (u : Strip D input output) : A.returnStrip (A.strip u) = u := by
  apply strip_ext_map
  exact A.compactMap_twice u.map

@[simp] theorem strip_returnStrip (u : Strip D (A.chord output) (A.chord input)) :
    A.strip (A.returnStrip u) = u := by
  apply strip_ext_map
  exact A.compactMap_twice u.map

/-- The genuine native strip spaces, with reversed antipodal ends, are
homeomorphic through the explicit map. -/
def stripHomeomorph : Strip D input output ≃ₜ Strip D (A.chord output) (A.chord input) where
  toFun := A.strip
  invFun := A.returnStrip
  left_inv := A.returnStrip_strip
  right_inv := A.strip_returnStrip
  continuous_toFun := A.continuous_strip
  continuous_invFun := by
    apply continuous_induced_rng.2
    exact A.continuous_compactMap.comp continuous_induced_dom

/-- The same homeomorphism restricted to nonstationary native strips. -/
def nonstationaryStripHomeomorph : {u : Strip D input output // u.Nonstationary} ≃ₜ
    {u : Strip D (A.chord output) (A.chord input) // u.Nonstationary} :=
  A.stripHomeomorph.subtype (fun u ↦ (A.strip_nonstationary_iff u).symm)

/-- Reversal preserves the native translation relation, changing the sign
of the translating parameter. -/
theorem stripTranslation_iff_reversed
    (u v : {u : Strip D input output // u.Nonstationary}) :
    (stripTranslation input output).r u v ↔
      (stripTranslation (A.chord output) (A.chord input)).r
        (A.nonstationaryStripHomeomorph u) (A.nonstationaryStripHomeomorph v) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨-a, fun s t ↦ ?_⟩
    change (A.strip u.val).map (stripParameter s, t) =
      (A.strip v.val).map (stripParameter (s + -a), t)
    simpa only [strip_map, compactMap_finite, neg_add, neg_neg] using congrArg A.map (ha (-s) t)
  · rintro ⟨a, ha⟩
    refine ⟨-a, fun s t ↦ ?_⟩
    have he := ha (-s) t
    change (A.strip u.val).map (stripParameter (-s), t) =
      (A.strip v.val).map (stripParameter (-s + a), t) at he
    apply A.involutive.injective
    simpa only [strip_map, compactMap_finite, neg_add, neg_neg] using he

/-- The literal reversal descends to a homeomorphism of the genuine native
translation quotients. -/
@[no_expose] def stripModuliHomeomorph : StripModuli input output ≃ₜ
    StripModuli (A.chord output) (A.chord input) := by
  unfold StripModuli
  exact Homeomorph.Quotient.congr A.nonstationaryStripHomeomorph A.stripTranslation_iff_reversed

/-- The quotient homeomorphism sends an actual representative to its literal
reversed strip. -/
@[simp] theorem stripModuliHomeomorph_mk
    (u : {u : Strip D input output // u.Nonstationary}) :
    A.stripModuliHomeomorph (Quotient.mk (stripTranslation input output) u) =
      Quotient.mk (stripTranslation (A.chord output) (A.chord input))
        (A.nonstationaryStripHomeomorph u) :=
  Quotient.congr_mk A.nonstationaryStripHomeomorph.toEquiv A.stripTranslation_iff_reversed u

end JainFirst.Floer.StripAntiSymmetry
