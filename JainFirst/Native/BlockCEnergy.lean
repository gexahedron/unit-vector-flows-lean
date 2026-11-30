module

public import JainFirst.Native.SliceStationaryStrips
public import JainFirst.NativeInterface.Boundary
public import JainFirst.NativeInterface.Weights
public import JainFirst.StripCompactnessHamiltonianEnds
import all JainFirst.Floer.Strip
import all JainFirst.StripCompactnessMonotonePeriods
import all JainFirst.StripCompactnessHamiltonianArea
import all JainFirst.StripEnergyClass
import Mathlib.Order.Bounds.Basic

/-!
# Native energy on the vertex-block strip slice

For the actual block datum, the Hamiltonian end terms vanish and the geometric
energy is the integral of the actual symplectic area density. Integrability and
vanishing tails use the native finite-energy condition, without an index or
compactness assumption.

The final acceptance theorem is conditional on the displayed energy/index
difference identity. It does not assign an integer index to native strips or
prove the comparison with their Fredholm operators. Those are separate open
inputs; finiteness of the chord set supplies uniformity over all endpoints.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false

/-- The Hamiltonian integral at every actual block chord is zero. -/
@[simp] theorem chord_hamiltonianIntegral_eq_zero {t : ℝ} (x : Chord t) :
    x.hamiltonianIntegral = 0 := by
  simp [HamiltonianChord.hamiltonianIntegral]

/-- On the open strip the literal Floer density is the ordinary symplectic density. -/
theorem strip_density_eq_area {t : ℝ} {input output : Chord t}
    (u : NativeInterface.Strip input output) {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    stripDensity stripData u.map z =
      stripSymplecticAreaDensity (sphereProductForm (Fin 3)) (stripMap u.map) z := by
  rw [JainFirst.Floer.areaDensity_eq_intrinsic u hz, stripDensity, stripTimeDerivative,
    show (fun x ↦ stripData.hamiltonian (z.2, x)) = fun _ ↦ 0 from rfl,
    SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero]

/-- Finite native energy gives integrable symplectic area on the actual open strip. -/
theorem strip_area_integrable {t : ℝ} {input output : Chord t}
    (u : NativeInterface.Strip input output) :
    IntegrableOn
      (stripSymplecticAreaDensity (sphereProductForm (Fin 3)) (stripMap u.map))
      openStrip := by
  apply u.finiteEnergy.congr
  exact ae_restrict_of_forall_mem (isOpen_Ioo.preimage continuous_snd).measurableSet
    (fun z hz ↦ strip_density_eq_area u hz)

/-- The actual block strip energy equals its symplectic area integral, with no factor. -/
theorem strip_energy_eq_area {t : ℝ} {input output : Chord t}
    (u : NativeInterface.Strip input output) :
    u.energy = ∫ z in openStrip,
      stripSymplecticAreaDensity (sphereProductForm (Fin 3)) (stripMap u.map) z := by
  apply setIntegral_congr_fun (isOpen_Ioo.preimage continuous_snd).measurableSet
  exact fun z hz ↦ strip_density_eq_area u hz

private theorem restrict_openStrip_eq_closedStrip :
    (volume : Measure (ℝ × ℝ)).restrict openStrip =
      volume.restrict ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := by
  have hS : openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by
    ext z
    simp only [openStrip, mem_ofPred_eq, mem_prod, mem_univ, true_and]
  rw [hS, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    restrict_Ioo_eq_restrict_Icc]

/-- The same symplectic density is integrable including both boundary lines. -/
theorem strip_area_integrable_closed {t : ℝ} {input output : Chord t}
    (u : NativeInterface.Strip input output) :
    IntegrableOn
      (stripSymplecticAreaDensity (sphereProductForm (Fin 3)) (stripMap u.map))
      ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := by
  rw [IntegrableOn, ← restrict_openStrip_eq_closedStrip]
  exact strip_area_integrable u

/-- The area on either actual strip tail tends to zero. This is an individual-strip
statement, and does not assert uniform neck control for a sequence of strips. -/
theorem strip_area_tails_tendsto_zero {t : ℝ} {input output : Chord t}
    (u : NativeInterface.Strip input output) :
    Tendsto (fun s : ℝ ↦ ∫ z in Ici s ×ˢ Icc (0 : ℝ) 1,
      stripSymplecticAreaDensity (sphereProductForm (Fin 3)) (stripMap u.map) z)
      atTop (𝓝 0) ∧
    Tendsto (fun s : ℝ ↦ ∫ z in Iic s ×ˢ Icc (0 : ℝ) 1,
      stripSymplecticAreaDensity (sphereProductForm (Fin 3)) (stripMap u.map) z)
      atBot (𝓝 0) :=
  tendsto_stripTailIntegrals_zero (strip_area_integrable_closed u)

/-- Every admissible rectangular exhaustion has area limit equal to native energy. -/
theorem strip_area_rectangles_tendsto_energy {t : ℝ} {input output : Chord t}
    (u : NativeInterface.Strip input output) {a b c d : ℕ → ℝ}
    (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop)
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 1))
    (hab : ∀ n, a n ≤ b n) (hcpos : ∀ n, 0 < c n)
    (hcd : ∀ n, c n ≤ d n) (hdlt : ∀ n, d n < 1) :
    Tendsto (fun n ↦ ∫ z in Icc (a n, c n) (b n, d n),
      stripSymplecticAreaDensity (sphereProductForm (Fin 3)) (stripMap u.map) z)
      atTop (𝓝 u.energy) := by
  simpa only [chord_hamiltonianIntegral_eq_zero, sub_zero, add_zero] using
    u.tendsto_symplecticArea_rectangles
      (sphereProductForm_isSymplectic (Fin 3)).isNondegenerate
      ha hb hc hd hab hcpos hcd hdlt

/-- All native block strips, retaining both actual asymptotic chords. -/
abbrev AllStrips (t : ℝ) :=
  Σ input : Chord t, Σ output : Chord t, NativeInterface.Strip input output

/-- Forgetting endpoints does not alter the native geometric energy. -/
def allStripEnergy {t : ℝ} (u : AllStrips t) : ℝ := u.2.2.energy

/-- The class input to the compactness interface is the actual integral labelled
mapping-cone class, retaining both boundary labels and chord end chains. -/
def allStripClass {t : ℝ} (u : AllStrips t) :
    NativeInterface.RelativeClass (stripLabels (TiltedTorus.vertexTorus t) trine) :=
  u.2.2.polygonClass

/-- A same-endpoint affine energy/index comparison gives the frozen C0 acceptance
on all four block chords. `index` must still be identified with the actual integer
Fredholm index, and `hdifference` must be proved from the actual area/Maslov pairing. -/
theorem energyIndexBound_of_energy_index_difference {t : ℝ}
    (ht0 : t ≠ 0) (ht : t ^ 2 < 3) (index : AllStrips t → ℤ)
    (hdifference : ∀ (input output : Chord t)
      (u v : NativeInterface.Strip input output),
      u.energy - v.energy = Real.pi *
        ((index ⟨input, output, u⟩ : ℝ) - (index ⟨input, output, v⟩ : ℝ)))
    (lower upper : ℤ) :
    NativeInterface.EnergyIndexBoundAcceptance allStripEnergy index lower upper := by
  classical
  let : Finite (Chord t) := finite_chord ht0 ht
  have hbound (p : Chord t × Chord t) :
      ∃ C : ℝ, ∀ u : NativeInterface.Strip p.1 p.2,
        index ⟨p.1, p.2, u⟩ ≤ upper → u.energy ≤ C := by
    by_cases h : Nonempty (NativeInterface.Strip p.1 p.2)
    · let v := h.some
      refine ⟨v.energy + Real.pi * ((upper : ℝ) -
        (index ⟨p.1, p.2, v⟩ : ℝ)), fun u hu ↦ ?_⟩
      have hu' : (index ⟨p.1, p.2, u⟩ : ℝ) ≤ (upper : ℝ) := by exact_mod_cast hu
      have he := hdifference p.1 p.2 u v
      nlinarith [Real.pi_pos]
    · exact ⟨0, fun u _ ↦ False.elim (h ⟨u⟩)⟩
  choose C hC using hbound
  obtain ⟨bound, hbound⟩ := (Set.finite_range C).bddAbove
  refine ⟨bound, ?_⟩
  rintro ⟨input, output, u⟩ _ hu
  exact (hC (input, output) u hu).trans (hbound (mem_range_self _))

end JainFirst.Native.Slice.Block
