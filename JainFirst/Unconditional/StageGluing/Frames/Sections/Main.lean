module

public import JainFirst.Unconditional.StageGluing.Frames.Sections.Coefficient
public import JainFirst.Unconditional.StageGluing.Nonlinear.Interfaces
public import JainFirst.Pairwise.OrdinaryStagePreglueError
import all JainFirst.Pairwise.OrdinaryStagePreglueBackground

/-!
# Package N0c: uniformly framed coefficient sections (`UniformFramedCoefficientSections`)

For the selected member `P`, its weight `δ` (`StageWeight`, only `0 < δ` is used), every stage `s`,
axes `a` with the stage Hamiltonian and every bound `Λ`, one radius `r₀ > 0` (chosen from the graph,
`a` and `Λ` only: `exists_uniformFrameConstants`) works for every original-construction preglue of
every chord triple, broken pair and neck `R`, and every rotation transport `T` of its straightened
core whose true jet is bounded by `Λ` on the closed strip:

* the restored preglue is built on the given construction certificate `h`, the given axes `a` and
  the given transport `T` (`exists_uniformFramedRestoredPreglue`);
* its coefficient section has tube radius exactly `r₀` and background equal to the true jet of
  `(core, T)` on the closed strip (`exists_framedCoefficientSection`);
* its offset is the weighted physical residual of the literal preglue, in `L⁴` because the preglue
  residual vanishes off `|s| ≤ 1` (`FullPhysicalPreglue`, both constructions: height and base) and
  the centre coefficient is continuous (`exists_offset_of_physical`).

The frozen statement `UniformFramedCoefficientSections` (`Nonlinear/Interfaces.lean`) follows with no
further hypothesis (`uniformFramedCoefficientSections`).
-/

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageGluing.Frames.Sections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Nonlinear

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-- **The offset of any coefficient section at a full physical preglue.** The weighted centre
residual `e^{δ|s|} F(background, 0)` is continuous and vanishes almost everywhere off the compact
window `[-1, 1] × [0, 1]` (the preglue residual vanishes for `|s| > 1` and the centre frame is an
isometry), so it is an `L⁴` element. -/
theorem exists_offset_of_physical {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {A : StripData (sphereProductForm (Dart E))} {s : Finset E}
    {input middle output : mixedStageChord G A s}
    {u : Strip A middle output} {v : Strip A input middle} {R : ℝ}
    {m : C(ChordInterval × ChordInterval, Dart E → UnitSphere)}
    (hm : FullPhysicalPreglue G u v R m) {axes : Dart E → Vec3}
    {T : StripProductTransport ((FullPhysicalPreglue.core G hm).straightened axes)} {δ : ℝ}
    (C : CoefficientSection G φ axes (FullPhysicalPreglue.core G hm) T A δ) :
    ∃ offset : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4,
      (offset : ℝ × ℝ → Dart E → EuclideanSpace ℝ (Fin 2)) =ᵐ[volume.restrict Floer.openStrip]
        fun z ↦ Real.exp (δ * |z.1|) • mixedStageCompatibleCoreSpatialZerothResidual G φ axes
          (FullPhysicalPreglue.core G hm) A.complexStructure (C.background z, 0) := by
  let f (z : ℝ × ℝ) : Dart E → EuclideanSpace ℝ (Fin 2) :=
    Real.exp (δ * |z.1|) • mixedStageCompatibleCoreSpatialZerothResidual G φ axes
      (FullPhysicalPreglue.core G hm) A.complexStructure (C.background z, 0)
  have hExp : Continuous (fun z : ℝ × ℝ ↦ Real.exp (δ * |z.1|)) := by fun_prop
  have hCont : Continuous f := hExp.smul C.continuous_centreResidual
  let K : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc 0 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKm : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hKμ : (volume.restrict Floer.openStrip) K ≠ (⊤ : ℝ≥0∞) := by
    rw [Measure.restrict_apply hKm]
    exact ((measure_mono inter_subset_left).trans_lt hK.measure_lt_top).ne
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hCont.continuousOn
  let e : StripLp (E := ℝ) 4 := indicatorConstLp 4 hKm hKμ (1 : ℝ)
  have hBound : ∀ᵐ z ∂(volume.restrict Floer.openStrip), ‖f z‖ ≤ max M 0 * ‖e z‖ := by
    filter_upwards [indicatorConstLp_coeFn (p := 4) (hs := hKm) (hμs := hKμ) (c := (1 : ℝ)),
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hez hz
    change ‖f z‖ ≤ max M 0 * ‖(indicatorConstLp 4 hKm hKμ (1 : ℝ) : ℝ × ℝ → ℝ) z‖
    rw [hez]
    by_cases hzK : z ∈ K
    · rw [indicator_of_mem hzK, norm_one, mul_one]
      exact (hM z hzK).trans (le_max_left _ _)
    · rw [indicator_of_notMem hzK, norm_zero, mul_zero]
      have hOut : 1 < |z.1| := by
        by_contra hle
        exact hzK ⟨abs_le.mp (le_of_not_gt hle), Ioo_subset_Icc_self hz⟩
      have hZero := hm.2.2.2.2.2.2.2 z hz hOut
      change stripResidual A m z = 0 at hZero
      change ‖Real.exp (δ * |z.1|) • mixedStageCompatibleCoreSpatialZerothResidual G φ axes
        (FullPhysicalPreglue.core G hm) A.complexStructure (C.background z, 0)‖ ≤ 0
      rw [norm_smul, C.centreResidual_norm hz]
      change ‖Real.exp (δ * |z.1|)‖ * ‖(show Dart E → EuclideanSpace ℝ (Fin 2) from
        stripResidual A m z)‖ ≤ 0
      rw [hZero, norm_zero, mul_zero]
  obtain ⟨offset, hOffset, -⟩ := C.exists_offset_of_ae_norm_bound e hBound
  exact ⟨offset, hOffset⟩

/-- **Sharper form of N0c.** For the selected member `P`, its weight, a stage `s`, axes `a` with the
stage Hamiltonian and a bound `Λ`, there is `r₀ > 0` such that for every original-construction
preglue `m` (certificate `h`, any chords, pair and neck `R`) and every rotation transport `T` of its
straightened core whose true jet is bounded by `Λ` on the closed strip, the restored preglue built on
`h`, the axes `a` and the transport `T` exists, with a coefficient section of tube radius exactly `r₀`
whose background is the true jet of `(core, T)` on the closed strip, the offset being the weighted
physical residual; it is framed by `(a, Λ, r₀)`. -/
theorem exists_uniformFramedRestoredPreglue {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (s : Finset E) (a : Dart E → Vec3) (Λ : ℝ)
    (hH : (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian) :
    ∃ r₀ > (0 : ℝ),
      ∀ (input middle output : mixedStageChord G (P.data s) s)
        (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle) (R : ℝ)
        (m : C(ChordInterval × ChordInterval, Dart E → UnitSphere))
        (h : OriginalConstruction G φ P s input middle output u v R m)
        (T : StripProductTransport
          ((FullPhysicalPreglue.core G (h.physical G φ P)).straightened a)),
        (∀ z ∈ Floer.closedStrip,
          ‖mixedStageCompatibleCoreSpatialJetAt G a
            (FullPhysicalPreglue.core G (h.physical G φ P)) T z‖ ≤ Λ) →
        ∃ (C : CoefficientSection G φ a (FullPhysicalPreglue.core G (h.physical G φ P)) T
              (P.data s) δ)
          (offset : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4)
          (hOffset : (offset : ℝ × ℝ → Dart E → EuclideanSpace ℝ (Fin 2)) =ᵐ[volume.restrict
              Floer.openStrip] fun z ↦ Real.exp (δ * |z.1|) •
                mixedStageCompatibleCoreSpatialZerothResidual G φ a
                  (FullPhysicalPreglue.core G (h.physical G φ P)) (P.data s).complexStructure
                  (C.background z, 0)),
          C.tube.radius = r₀ ∧
          (∀ z ∈ Floer.closedStrip, C.background z =
            mixedStageCompatibleCoreSpatialJetAt G a
              (FullPhysicalPreglue.core G (h.physical G φ P)) T z) ∧
          UniformlyFramed G φ a Λ r₀
            (⟨m, h, a, T, C, offset, hOffset⟩ : RestoredPreglue G φ P u v R δ) := by
  obtain ⟨r, hr, C, hC, U, hU, hKU, hUr, hquant⟩ := exists_uniformFrameConstants G φ a Λ
  refine ⟨r, hr, fun input middle output u v R m h T hT ↦ ?_⟩
  obtain ⟨Cs, hRad⟩ := exists_framedCoefficientSection G φ a
    (FullPhysicalPreglue.core G (h.physical G φ P)) T (P.data s) δ hH hw.1.le hr hC hU hKU hUr
    hquant hT
  obtain ⟨offset, hOffset⟩ := exists_offset_of_physical (h.physical G φ P) Cs
  refine ⟨Cs, offset, hOffset, hRad, Cs.background_eq, rfl, hRad.ge, fun z hz ↦ ?_⟩
  change ‖Cs.background z‖ ≤ Λ
  rw [Cs.background_eq z hz]
  exact hT z hz

/-- **Package N0c (`UniformFramedCoefficientSections`), exactly the frozen statement.** -/
theorem uniformFramedCoefficientSections {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    UniformFramedCoefficientSections G φ := by
  intro axes ε F aL P δ hw s a Λ hH
  obtain ⟨r₀, hr₀, hB⟩ := exists_uniformFramedRestoredPreglue G φ P hw s a Λ hH
  refine ⟨r₀, hr₀, fun input middle output u v R m h T hT ↦ ?_⟩
  obtain ⟨C, offset, hOffset, -, -, hFramed⟩ := hB input middle output u v R m h T hT
  exact ⟨⟨m, h, a, T, C, offset, hOffset⟩, rfl, hFramed⟩

end JainFirst.Unconditional.StageGluing.Frames.Sections
