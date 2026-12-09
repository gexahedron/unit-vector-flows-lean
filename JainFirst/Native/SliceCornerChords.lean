module

public import JainFirst.Native.SliceBlockGeometry
public import JainFirst.TiltedTorusTransverse
public import JainFirst.Floer.UnperturbedChords
public import JainFirst.StripCompactnessEnergy
import all JainFirst.Floer.Strip
import all JainFirst.TiltedTorusLocal

/-!
# The four native chords and their constant strips

For the actual tilted three-torus and ordered trine, the zero-Hamiltonian chords
are precisely the four transverse corners. Each corner has an actual constant
strip of energy zero. These strips supply the main components of the disc-bubble
configurations; this module does not assert the existence of gluing collars.
-/

public noncomputable section

open Filter Function Set TauCeti JainFirst.Floer JainFirst.TiltedTorus
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The actual corner set of the tilted torus and the ordered trine. -/
abbrev Corner (t : ℝ) := (vertexTorus t ∩ trine : Set (Fin 3 → UnitSphere))

/-- The native zero-Hamiltonian chord type for this vertex block. -/
abbrev Chord (t : ℝ) := HamiltonianChord stripData (vertexTorus t) trine

private theorem chord_constant {t : ℝ} (x : Chord t) (r : ChordInterval) :
    x.val r = x.val chordStart := by
  let f : ℝ → (Fin 3 → UnitSphere) := x.val ∘ chordParameter
  have hzero (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      mfderiv 𝓘(ℝ) (sphereProductModel (Fin 3)) f s = 0 := by
    have h := x.property.2.2.2 s hs
    simp only [stripData_hamiltonian, SmoothTwoForm.hamiltonianVectorField_const] at h
    exact ContinuousLinearMap.ext_ring h
  have hcont : Continuous f := x.val.continuous.comp continuous_projIcc
  have hc : Ioo (0 : ℝ) 1 ⊆ {s | f s = f (1 / 2)} := by
    intro s hs
    exact MDifferentiableOn.apply_eq_of_mfderiv_eq_zero
      ((x.property.2.2.1.mdifferentiableOn (by simp)).mono Ioo_subset_Icc_self)
      isOpen_Ioo (convex_Ioo _ _).isPreconnected hzero hs (by norm_num)
  have hall := (isClosed_eq hcont continuous_const).closure_subset_iff.mpr hc
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hall
  have hr := hall r.property
  have hz := hall (show (0 : ℝ) ∈ Icc 0 1 by simp)
  have hr' : chordParameter (r : ℝ) = r := projIcc_of_mem zero_le_one r.property
  have hz' : chordParameter 0 = chordStart := by ext; simp [chordParameter]
  simpa only [f, comp_apply, hr', hz'] using hr.trans hz.symm

/-- Every corner gives its actual constant Hamiltonian chord. -/
@[expose] def cornerChord {t : ℝ} (p : Corner t) : Chord t :=
  ⟨ContinuousMap.const _ p.val, p.property.1, p.property.2,
    contMDiff_const.contMDiffOn, by
      intro s _
      simp only [stripData_hamiltonian, SmoothTwoForm.hamiltonianVectorField_const]
      change mfderiv 𝓘(ℝ) (sphereProductModel (Fin 3))
        (fun _ : ℝ ↦ p.val) s (1 : ℝ) = 0
      rw [mfderiv_const]
      rfl⟩

/-- Evaluation identifies corners with all native chords; no chords are omitted. -/
def cornerChordEquiv (t : ℝ) : Corner t ≃ Chord t where
  toFun := cornerChord
  invFun x := ⟨x.val chordStart, x.property.1,
    (chord_constant x chordFinish) ▸ x.property.2.1⟩
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro r
    exact (chord_constant x r).symm

/-- Every native chord is the constant chord at one of the four displayed corners. -/
theorem chord_eq_vertexPoint {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (x : Chord t) :
    ∃ a b, ∀ r, x.val r = vertexPoint t ht a b := by
  let p := (cornerChordEquiv t).symm x
  obtain ⟨a, b, hp⟩ := (mem_vertex_inter_iff ht0 ht p.val).1 p.property
  exact ⟨a, b, fun r ↦ (chord_constant x r).trans hp⟩

/-- There are exactly four actual Hamiltonian chords for the tilted vertex block. -/
theorem card_chord {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3) :
    Nat.card (Chord t) = 4 :=
  (Nat.card_congr (cornerChordEquiv t).symm).trans (card_vertex_inter ht0 ht)

/-- The native chord set is finite without a separate genericity assumption. -/
theorem finite_chord {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3) : Finite (Chord t) :=
  Nat.finite_of_card_ne_zero (by rw [card_chord ht0 ht]; norm_num)

/-- At every corner the tangent kernels of the two defining maps are complementary. -/
theorem corner_transverse {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3) (p : Corner t) :
    IsCompl (LinearMap.ker (torusDifferential t p.val))
      (LinearMap.ker (vertexDifferential p.val)) :=
  vertex_tangent_isCompl ht0 ht p.val p.property

private theorem stripMap_constant (p : Fin 3 → UnitSphere) :
    stripMap (ContinuousMap.const (ChordInterval × ChordInterval) p) =
      fun _ ↦ p := by
  funext z
  rfl

private theorem constant_density_zero (p : Fin 3 → UnitSphere) :
    stripDensity stripData (ContinuousMap.const (ChordInterval × ChordInterval) p) =
      fun _ ↦ 0 := by
  funext z
  rw [stripDensity, stripMap_constant, mfderiv_const]
  exact SmoothBundleForm.eval₂_zero_left _ _ _

/-- The constant strip at an actual corner, with both native asymptotic chords fixed. -/
@[expose] def constantStrip {t : ℝ} (p : Corner t) :
    Strip stripData (cornerChord p) (cornerChord p) where
  map := ContinuousMap.const _ p.val
  atOutput _ := rfl
  atInput _ := rfl
  atLower _ := p.property.1
  atUpper _ := p.property.2
  smooth := by
    rw [stripMap_constant]
    exact contMDiff_const.contMDiffOn
  equation := by
    intro z _
    simp only [stripTimeDerivative]
    rw [stripMap_constant]
    simp [mfderiv_const]
  finiteEnergy := by
    rw [constant_density_zero]
    exact MeasureTheory.integrableOn_zero

/-- The native constant strip has zero geometric energy. -/
@[simp] theorem constantStrip_energy {t : ℝ} (p : Corner t) :
    (constantStrip p).energy = 0 := by
  change ∫ z in openStrip, stripDensity stripData
    (ContinuousMap.const (ChordInterval × ChordInterval) p.val) z = 0
  rw [constant_density_zero]
  simp

/-- The constant strip is outside the nonstationary translation quotient. -/
theorem constantStrip_not_nonstationary {t : ℝ} (p : Corner t) :
    ¬(constantStrip p).Nonstationary := by
  rintro ⟨s, s', r, h⟩
  apply h
  change p.val = p.val
  rfl

end JainFirst.Native.Slice.Block
