module

public import JainFirst.Floer.SplitProductStripsCore
import all JainFirst.Floer.StripCore

/-! The stationary factor in a split rigid strip is the actual Hamiltonian
chord, possibly nonconstant in time. It has zero geometric strip energy. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (D : StripData form) {L₀ L₁ : Set M}

/-- Extend the actual Hamiltonian chord constantly in the length coordinate. -/
def chordStationaryMap (x : HamiltonianChord D L₀ L₁) :
    C(ChordInterval × ChordInterval, M) := x.val.comp ContinuousMap.snd

/-- The length derivative is zero and the time derivative is the chord vector field. -/
theorem chordStationaryMap_derivatives (x : HamiltonianChord D L₀ L₁)
    (z : ℝ × ℝ) (hz : z ∈ openStrip) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap (chordStationaryMap D x)) z (1, 0) = 0 ∧
      stripTimeDerivative D (chordStationaryMap D x) z = 0 := by
  let f := x.val ∘ chordParameter
  have hx : MDifferentiableAt 𝓘(ℝ) I f z.2 :=
    (x.property.2.2.1.mdifferentiableOn (by simp)).mdifferentiableAt
      (Icc_mem_nhds hz.1 hz.2)
  have hs : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) Prod.snd z
      (ContinuousLinearMap.snd ℝ ℝ ℝ) := hasMFDerivAt_iff_hasFDerivAt.2 hasFDerivAt_snd
  have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap (chordStationaryMap D x)) z =
      (mfderiv 𝓘(ℝ) I f z.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    (hx.hasMFDerivAt.comp z hs).mfderiv
  constructor
  · rw [hd]
    change (mfderiv 𝓘(ℝ) I f z.2) 0 = 0
    exact map_zero _
  · rw [stripTimeDerivative, hd]
    change Sub.sub (α := E) (mfderiv 𝓘(ℝ) I (x.val ∘ chordParameter) z.2 (1 : ℝ))
      (form.hamiltonianVectorField (fun p ↦ D.hamiltonian (z.2, p))
        (x.val (chordParameter z.2))) = 0
    rw [x.property.2.2.2 z.2 hz]
    exact sub_self (show E from
      form.hamiltonianVectorField (fun p ↦ D.hamiltonian (z.2, p)) (x.val (chordParameter z.2)))

/-- The actual stationary finite-energy strip exists for every Hamiltonian chord. -/
def chordStationaryStrip (x : HamiltonianChord D L₀ L₁) : Strip D x x where
  map := chordStationaryMap D x
  atOutput _ := rfl
  atInput _ := rfl
  atLower _ := x.property.1
  atUpper _ := x.property.2.1
  smooth := by
    change ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ ((x.val ∘ chordParameter) ∘ Prod.snd) closedStrip
    exact x.property.2.2.1.comp
      (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ)).contMDiff.contMDiffOn
      (fun _ hz ↦ hz)
  equation z hz := by
    rw [(chordStationaryMap_derivatives D x z hz).1,
      (chordStationaryMap_derivatives D x z hz).2, map_zero, add_zero]
  finiteEnergy := by
    refine (integrableOn_zero : IntegrableOn (fun _ : ℝ × ℝ ↦ (0 : ℝ)) openStrip).congr_fun
      (fun z hz ↦ ?_) (isOpen_Ioo.preimage continuous_snd).measurableSet
    symm
    rw [stripDensity, (chordStationaryMap_derivatives D x z hz).1]
    exact SmoothBundleForm.eval₂_zero_left _ _ _

theorem chordStationaryStrip_stationary (x : HamiltonianChord D L₀ L₁) :
    SplitProduct.StationaryStrip D (chordStationaryStrip D x) := fun _ ↦ rfl

theorem chordStationaryStrip_energy (x : HamiltonianChord D L₀ L₁) :
    (chordStationaryStrip D x).energy = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro z hz
  change stripDensity D (chordStationaryMap D x) z = 0
  rw [stripDensity, (chordStationaryMap_derivatives D x z hz).1]
  exact SmoothBundleForm.eval₂_zero_left _ _ _

/-- The stationary solution at a fixed chord is unique as an actual strip. -/
theorem chordStationaryStrip_unique (x : HamiltonianChord D L₀ L₁) (u : Strip D x x)
    (hu : SplitProduct.StationaryStrip D u) : u = chordStationaryStrip D x :=
  SplitProduct.stationaryStrip_unique D u (chordStationaryStrip D x) hu
    (chordStationaryStrip_stationary D x)

end JainFirst.Floer
