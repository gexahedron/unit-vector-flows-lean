module

public import JainFirst.Pairwise.CobordismFixedBoundaryBetweenEnds
public import JainFirst.Pairwise.CobordismFixedBoundaryCompactImageRegular
public import JainFirst.Pairwise.CobordismFixedBoundaryActualChart
public import JainFirst.Pairwise.CobordismFixedBoundaryActualTailJets
public import JainFirst.StripCompactnessHamiltonianEnergy
import all JainFirst.Floer.V4.PairExistence.IntrinsicStripRegularPoints
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripDomain
import all TauCeti.Geometry.Symplectic.StandardCompatible
import TauCeti.Geometry.Symplectic.SymplecticTransport
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Geometrically free interior points of the fixed-boundary strips

The compactification supplies the compact target image needed for the
ordinary regular-point theorem even when the target itself is noncompact.
Any open time-target region actually visited by an original nonstationary
zero-H strip then contains a regular visit with nonzero time derivative and
localized preimage. This says nothing about whether a particular family
allows arbitrary almost-complex perturbations on that region.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace EdgeCircleLift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "S₀" => Set.prod (univ : Set ℝ) (Ioo (0 : ℝ) 1)
local notation "Hₛ" => 𝓘(ℝ, ℝ × ℝ)
local notation "e₁" => ((1, 0) : ℝ × ℝ)
local notation "e₂" => ((0, 1) : ℝ × ℝ)

section Embedded

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem fixedBoundary_longitudinal_ne_zero (hu : u.Nonstationary) :
    ∃ z ∈ openStrip, mfderiv Hₛ I (stripMap u.map) z e₁ ≠ 0 := by
  by_contra! h
  apply u.not_nonstationary_of_energy_eq_zero _ hu
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
  rw [u.density_eq_tame_square hz, h z hz]
  exact SmoothBundleForm.eval₂_zero_left _ _ _

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem fixedBoundary_zeroH_equation (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    mfderiv Hₛ I (stripMap u.map) z e₁ + A.complexStructure.tangentEndomorphism
      (z.2, stripMap u.map z) (mfderiv Hₛ I (stripMap u.map) z e₂) = 0 := by
  have hEq := u.equation z hz
  rw [stripTimeDerivative, show (fun y ↦ A.hamiltonian (z.2, y)) = fun _ ↦ 0 from funext (hZero z.2),
    SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero] at hEq
  exact hEq

/-- The nonstationary actual zero-H strip has its usual open dense regular
set for an embedded noncompact target, using its literal compactified
image and its two genuine constant asymptotes. -/
theorem cobordismFixedBoundary_zeroH_regularPoints_open_dense
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hu : u.Nonstationary) :
    IsOpen (intrinsicStripRegularPoints (I := I) (stripMap u.map)
      (output.val chordStart) (input.val chordStart)) ∧
    openStrip ⊆ closure (intrinsicStripRegularPoints (I := I) (stripMap u.map)
      (output.val chordStart) (input.val chordStart)) := by
  let _ : Nonempty M := ⟨u.map (chordStart, chordStart)⟩
  obtain ⟨U, hU, hiU, _, r, hr, hleft⟩ :=
    i.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ W))
  let e : V ≃L[ℝ] W := ContinuousLinearEquiv.ofFinrankEq (by simp [V])
  let auxForm : SymplecticForm (W × W) :=
    (stdSymplecticForm (V := V)).transport (e.toLinearEquiv.prodCongr e.toLinearEquiv)
  let K := range u.map
  have hK : IsCompact K := isCompact_range u.map.continuous
  have hvK : MapsTo (stripMap u.map) S₀ K := fun z _ ↦
    ⟨(stripParameter z.1, chordParameter z.2), rfl⟩
  have hv : ContMDiffOn Hₛ I 2 (stripMap u.map) S₀ :=
    (u.smooth.mono (show S₀ ⊆ closedStrip from fun _ hz ↦ Ioo_subset_Icc_self hz.2)).of_le (by simp)
  have hreg := cobordismFixedBoundary_intrinsicStripRegularPoints_open_dense_on_compactImage
    i r A.complexStructure auxForm hU i.contMDiff hr (fun x _ ↦ hiU (mem_range_self x)) hleft hK hvK hv
    (cobordismFixedBoundary_tendsto_actualEnd u hZero true)
    (cobordismFixedBoundary_tendsto_actualEnd u hZero false)
    (fun z hz ↦ fixedBoundary_zeroH_equation u hZero hz.2)
    (by
      obtain ⟨z, hz, hne⟩ := fixedBoundary_longitudinal_ne_zero u hu
      exact ⟨z, ⟨mem_univ _, hz⟩, hne⟩)
  exact ⟨hreg.1, fun z hz ↦ hreg.2 ⟨mem_univ z.1, hz⟩⟩

/-- An actual interior visit to any specified open time-target set yields an
open patch of regular visits there. The conclusion supplies precisely the
nonzero transverse derivative and localization used by compatible
parameter-action lemmas, but imposes no claim of admissibility on the set. -/
theorem exists_cobordismFixedBoundary_zeroH_regularVisit
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hu : u.Nonstationary) {O : Set (ℝ × M)} (hO : IsOpen O)
    (hHit : ∃ z ∈ openStrip, (z.2, stripMap u.map z) ∈ O) :
    ∃ G : Set (ℝ × ℝ), IsOpen G ∧ G.Nonempty ∧
      ∀ z ∈ G, z ∈ openStrip ∧ (z.2, stripMap u.map z) ∈ O ∧
        mfderiv Hₛ I (stripMap u.map) z e₂ ≠ 0 ∧
        (𝓝 (z.2, stripMap u.map z)).comap (fun q ↦ (q.2, stripMap u.map q)) ≤ 𝓝 z := by
  let v := stripMap u.map
  let V := openStrip ∩ (fun z : ℝ × ℝ ↦ (z.2, v z)) ⁻¹' O
  let Reg := intrinsicStripRegularPoints (I := I) v (output.val chordStart) (input.val chordStart)
  obtain ⟨hOpen, hDense⟩ := cobordismFixedBoundary_zeroH_regularPoints_open_dense u i hZero hu
  have hv : Continuous v := u.map.continuous.comp
    ((continuous_stripParameter.comp continuous_fst).prodMk ((continuous_projIcc (h := zero_le_one)).comp continuous_snd))
  have hV : IsOpen V := (isOpen_Ioo.preimage continuous_snd).inter
    (hO.preimage (continuous_snd.prodMk hv))
  obtain ⟨z, hz, hzO⟩ := hHit
  obtain ⟨w, hwV, hwR⟩ := mem_closure_iff.1 (hDense hz) V hV ⟨hz, hzO⟩
  refine ⟨V ∩ Reg, hV.inter hOpen, ⟨w, hwV, hwR⟩, ?_⟩
  intro q hq
  refine ⟨hq.1.1, hq.1.2, ?_, ?_⟩
  · intro hzero
    have h := fixedBoundary_zeroH_equation u hZero hq.1.1
    have hqReg : q ∈ intrinsicStripRegularPoints (I := I) v
        (output.val chordStart) (input.val chordStart) := hq.2
    rw [intrinsicStripRegularPoints] at hqReg
    exact hqReg.2.1 (by simpa only [hzero, map_zero, add_zero] using h)
  · exact comap_nhds_intrinsicStripRegularPoints (I := I) hv.continuousOn
      (cobordismFixedBoundary_tendsto_actualEnd u hZero true)
      (cobordismFixedBoundary_tendsto_actualEnd u hZero false) hq.2

end Embedded

section Product

variable (D : Type) [Fintype D]

local notation "Rest" => (D → UnitSphere)
local notation "Target" => CobordismFixedBoundaryAmbient Rest
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) Iₚ)
local notation "Iₘ" => (ModelWithCorners.prod Iₜ (sphereProductModel D))

/-- On the exact product target, a strip joining different incoming levels
has a geometrically free regular visit in the central slab, with neither
a regularity assumption nor a choice of admissible perturbation family.
The upper trace chooses the slab before any of the strip data. -/
theorem exists_cobordismFixedBoundary_crossIncoming_transitionRegularRegion
    {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    ∃ C > (0 : ℝ), ∀ (σ : ℝ → ℝ) (P' : Set ((UnitSphere × UnitSphere) × Rest)) (rest : Set Rest)
      {form : SmoothTwoForm Iₘ Target} (A : StripData form)
      {input output : HamiltonianChord A (cobordismFixedBoundaryLower σ P')
        (cobordismFixedBoundaryUpper hR rest)} (u : Strip A input output)
      (_hZero : ∀ t x, A.hamiltonian (t, x) = 0),
      ((input.val chordStart).1.1.im = 0 ∧
        (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im ∨
       (output.val chordStart).1.1.im = 0 ∧
        (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im) →
      ∃ G : Set (ℝ × ℝ), IsOpen G ∧ G.Nonempty ∧
        ∀ z ∈ G, z ∈ openStrip ∧
          (stripMap u.map z).1.1 ∈ cobordismFixedBoundary_transitionRegion C R ∧
          mfderiv Hₛ Iₘ (stripMap u.map) z e₂ ≠ 0 ∧
          (𝓝 (z.2, stripMap u.map z)).comap (fun q ↦ (q.2, stripMap u.map q)) ≤ 𝓝 z := by
  obtain ⟨C, hC, hCentral⟩ := exists_cobordismFixedBoundary_crossIncoming_transitionRegion
    (N := Rest) (I := sphereProductModel D) hR hsmall
  refine ⟨C, hC, ?_⟩
  intro σ P' rest form A input output u hZero hEnds
  have hHeight : 0 < 8 * R * horizontalTraceRotation.im :=
    mul_pos (mul_pos (by norm_num) hR) horizontalTraceRotation_im_pos
  have hu := cobordismFixedBoundary_crossFibre_nonstationary hR σ P' rest A hZero u (by
    intro h
    have he := congrArg Complex.im h
    rcases hEnds with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> rw [hx, hy] at he <;> linarith)
  let O : Set (ℝ × Target) := (fun p ↦ p.2.1.1) ⁻¹' cobordismFixedBoundary_transitionRegion C R
  have hO : IsOpen O := (isOpen_cobordismFixedBoundary_transitionRegion C R).preimage
    continuous_snd.fst.fst
  exact exists_cobordismFixedBoundary_zeroH_regularVisit u
    (cobordismFixedBoundary_fullAmbientInclusion D) hZero hu hO
    (hCentral σ P' rest A u hZero hEnds)

end Product

end JainFirst.Pairwise
