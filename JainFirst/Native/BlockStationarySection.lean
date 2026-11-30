module

public import JainFirst.Floer.V4.PairExistence.StationarySectionChart
public import JainFirst.Floer.V4.PairExistence.StationaryBlockTube
public import JainFirst.Native.BlockF2CornerStripInverse
import all JainFirst.Native.BlockFEnds
import all JainFirst.Native.BlockF2Branes
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.V4.PairExistence.StationarySectionChart
import all JainFirst.Floer.Strip
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic

/-!
# Actual stationary regularity at the block corners

The full-state chart realizes the native geometric equation at every stationary
block strip. Its genuine derivative at the represented map is the corner
operator already equipped with a bounded inverse at small positive weights.
-/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Native.Slice.Block

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {t : ℝ} (p : Corner t) (δ : ℝ)

/-- A realized full-state chart at every actual stationary strip at a corner,
with the derivative identified as the existing native corner operator. -/
theorem exists_block_stationarySectionChart (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (hδ : 0 < δ) (u : Floer.Strip stripData (cornerChord p) (cornerChord p))
    (hu : ¬u.Nonstationary) :
    ∃ c : StripSectionChart stripData (cornerChord p) (cornerChord p) 4 δ,
      c.SectionRealized stripData (cornerChord p) (cornerChord p) (lowerBrane t) upperBrane ∧
      (0 : StripW1p δ c.planes 4) ∈ c.core ∧ c.map 0 = u.map ∧ c.sectionMap 0 = 0 ∧
      HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap 0) 0 ∧
      ((fderiv ℝ c.sectionMap 0).IsInvertible ↔ (cornerStripDbar p δ 4).IsInvertible) := by
  obtain ⟨ψ, hp, T, hball, hzero, hframe, hT, hF, hside, hstationary, hnorm⟩ :=
    exists_block_stationaryStripTube p δ ht0 ht hδ.le
  let J := potentialProductStructure (Fin 3)
  let c := T.stationarySectionChart J ψ hball stripData (cornerChord p) (cornerChord p)
  have hreal := T.stationarySectionChart_realized J ψ hball stripData
    (cornerChord p) (cornerChord p) (lowerBrane t) upperBrane
    (lowerBrane_support t) upperBrane_support hδ stripData_hamiltonian
    (fun τ x v ↦ stripData_complexStructure τ x v) hT hF
    (fun b hb s v ↦ (hside b hb.1 s v).1)
    (fun b hb s v ↦ (hside b hb.1 s v).2) hnorm
  have hcenter : J.chartPushforward ψ.toOpenPartialHomeomorph 0 =
      (cornerStructure p).toLinearMap.toContinuousLinearMap := by
    rw [partialChartStructure_center_of_frame J ψ hp hzero (cornerFrame p) hframe]
    ext v
    rfl
  have hderiv := T.stationarySection_hasFDerivAt_zero J ψ hball
  rw [hcenter, ← cornerStripDbar_eq_stripConstantPrincipal p δ 4] at hderiv
  refine ⟨c, hreal, T.zero_mem_core, hstationary u hu,
    T.stationarySection_zero J ψ hball, ?_, ?_⟩
  · change HasFDerivAt (T.stationarySection J ψ hball)
      (fderiv ℝ (T.stationarySection J ψ hball) 0) 0
    rw [hderiv.fderiv]
    exact hderiv
  · change (fderiv ℝ (T.stationarySection J ψ hball) 0).IsInvertible ↔ _
    rw [hderiv.fderiv]

/-- One positive weight interval gives actual stationary regularity at all four
corners, for the original full-state section and its genuine derivative. -/
theorem exists_uniform_smallWeight_block_stationaryRegularity
    (ht0 : t ≠ 0) (ht : t ^ 2 < 3) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < ε →
      ∀ (p : Corner t) (u : Floer.Strip stripData (cornerChord p) (cornerChord p)),
        ¬u.Nonstationary →
        ∃ c : StripSectionChart stripData (cornerChord p) (cornerChord p) 4 δ,
          c.SectionRealized stripData (cornerChord p) (cornerChord p) (lowerBrane t) upperBrane ∧
          ∃ b ∈ c.core, c.map b = u.map ∧ c.sectionMap b = 0 ∧
            HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap b) b ∧
            (fderiv ℝ c.sectionMap b).IsFredholm ∧
            Surjective (fderiv ℝ c.sectionMap b) ∧ (fderiv ℝ c.sectionMap b).index = 0 := by
  obtain ⟨ε, hε, hinv⟩ := exists_uniform_smallWeight_cornerStripDbarFour_isInvertible ht0 ht
  refine ⟨ε, hε, fun δ hδ hδε p u hu ↦ ?_⟩
  obtain ⟨c, hc, hcore, hmap, hzero, hderiv, hinverse⟩ :=
    exists_block_stationarySectionChart p δ ht0 ht hδ u hu
  have hi := hinverse.mpr (hinv p δ (by rwa [abs_of_pos hδ]))
  obtain ⟨hFredholm, hBijective⟩ :=
    ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mp hi
  exact ⟨c, hc, 0, hcore, hmap, hzero, hderiv, hFredholm, hBijective.surjective,
    ContinuousLinearMap.index_eq_zero_of_bijective _ hBijective⟩

/-- The literal stationary regularity clause for all native block chords,
with one positive interval of weights and no assumed chart or inverse. -/
theorem exists_smallWeight_block_stationaryAcceptance
    (ht0 : t ≠ 0) (ht : t ^ 2 < 3) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < ε →
      ∀ (input output : Chord t) (u : Floer.Strip stripData input output),
        ¬u.Nonstationary →
        ∃ c : StripSectionChart stripData input output 4 δ,
          c.SectionRealized stripData input output (lowerBrane t) upperBrane ∧
          ∃ b ∈ c.core, c.map b = u.map ∧ c.sectionMap b = 0 ∧
            HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap b) b ∧
            (fderiv ℝ c.sectionMap b).IsFredholm ∧
            Surjective (fderiv ℝ c.sectionMap b) ∧ (fderiv ℝ c.sectionMap b).index = 0 := by
  obtain ⟨ε, hε, hregular⟩ := exists_uniform_smallWeight_block_stationaryRegularity ht0 ht
  refine ⟨ε, hε, fun δ hδ hδε input output u hu ↦ ?_⟩
  have he := stationary_strip_endpoints u hu
  subst input
  obtain ⟨p, hp⟩ := (cornerChordEquiv t).surjective output
  change cornerChord p = output at hp
  subst output
  exact hregular δ hδ hδε p u hu

end JainFirst.Native.Slice.Block
