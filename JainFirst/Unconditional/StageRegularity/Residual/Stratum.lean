module

public import JainFirst.Unconditional.StageRegularity.Residual.Carrier
public import JainFirst.Unconditional.StageRegularity.Residual.FixedSlice
public import JainFirst.Unconditional.StageRegularity.Readout.WeightedReadout
public import JainFirst.Unconditional.StagePerturbation.ConsumerFit
public import JainFirst.Unconditional.OrdinaryStage.Selection
public import JainFirst.Native.StripAnalysis.RelativeSardSmalePullback
public import JainFirst.Analysis.SeparableHilbertParameters
import all JainFirst.Native.SmoothAmbientHilbertParameters
import all JainFirst.Floer.Strip

/-!
# Residual regularity of the height stages (package R)

Mixed-stage analogue of `RoundGraphRelativeChordStratum.lean`
(`residual_roundGraphRelative_regularChordStratum`) and `RoundGraphRelativeResidual.lean`
(`residual_roundGraphRelative_regularPairs`), the countable Sard–Smale step.

* `residual_mixedStage_regularChordStratum`: on one chord stratum — a stage `s` and two chords
  `i₀`, `o₀` of the reference `mixedStageRoundData a`, carried to every parameter `p` by the chord
  equivalence `heightStagePerturbation_chordEquiv` — the carrier of all pairs (parameter,
  nonstationary strip of `fam.data p` from `i₀` to `o₀`) gets the second-countable weighted ambient
  jet topology (`exists_mixedStagePhysicalWeightedCarrier`, with the end-jet rate of each
  parameter); at every point the joint centre, read through the weighted readout
  (`WeightedReadout`), gives a nowhere dense local bad set (`exists_nativeRelative_badParameterNeighborhood`,
  the fixed-parameter slice `MixedJointCenter.fderiv_fixedSpatial`); countably many of them cover
  the carrier (`residual_nativeRelative_good_of_local`).
* `residualRegular_of_weightedReadout`: the countable intersection over the finitely many strata
  (stages `s : Finset E`, chords finite by `genericHeightAxes_finite`) gives `ResidualRegular`.
* `residualRegular : ResidualRegular G φ`, from the proved `weightedReadout`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.StagePerturbation
open JainFirst.Unconditional.SelectedEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "Point" => (ℝ × ℝ)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **One chord stratum.** For the height-stage family `fam`, a stage `s` and two chords `i₀`,
`o₀` of the reference datum, given common smooth end profiles `ends`, for every parameter a rate
above `δ` with all-order exponential decay of every strip from `i₀` to `o₀` toward `ends`, and a
joint centre at every nonstationary strip, a residual set of parameters `p` has a regular witness
at every nonstationary strip of `fam.data p` from `i₀` to `o₀`. -/
theorem residual_mixedStage_regularChordStratum {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hW : WeightedReadout G φ) (a : Dart E → Vec3) {U : Set (Dart E → UnitSphere)}
    (fam : HeightStagePerturbation a U) (s : Finset E)
    (i₀ o₀ : mixedStageChord G (mixedStageRoundData a) s) {δ : ℝ} (hδ : 0 < δ)
    (ends : Bool → Point → (Dart E → Vec3))
    (hEnds : ∀ out, ContDiffOn ℝ ∞ (ends out) Floer.closedStrip)
    (hDecay : ∀ p : HilbertParameters, ∃ rate : ℝ, δ < rate ∧
      ∀ (u : Strip (fam.data p) (heightStagePerturbation_chordEquiv G fam p s i₀)
          (heightStagePerturbation_chordEquiv G fam p s o₀)) (out : Bool) (k : ℕ),
        ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ w ∈ Floer.closedStrip,
          (if out then w.1 ≤ -R else R ≤ w.1) →
          ‖iteratedFDerivWithin ℝ k (sphereProductInclusion (Dart E) ∘ stripMap u.map - ends out)
            Floer.closedStrip w‖ ≤ C * Real.exp (-rate * |w.1|))
    (hCenters : ∀ (p : HilbertParameters)
      (u : Strip (fam.data p) (heightStagePerturbation_chordEquiv G fam p s i₀)
        (heightStagePerturbation_chordEquiv G fam p s o₀)),
      u.Nonstationary → Nonempty (MixedJointCenter G φ a fam p u δ)) :
    ∀ᶠ p in residual HilbertParameters,
      ∀ u : Strip (fam.data p) (heightStagePerturbation_chordEquiv G fam p s i₀)
        (heightStagePerturbation_chordEquiv G fam p s o₀),
      u.Nonstationary → Nonempty (MixedStripRegular G φ a fam p u δ) := by
  classical
  let chord (p : HilbertParameters) := heightStagePerturbation_chordEquiv G fam p s
  let Carrier := Σ p : HilbertParameters,
    {u : Strip (fam.data p) (chord p i₀) (chord p o₀) // u.Nonstationary}
  let _ : SecondCountableTopology HilbertParameters := secondCountableTopology_hilbertParameters
  let param (z : Carrier) := z.1
  let maps (z : Carrier) := MixedStageCompatibleCoreMap.ofStrip G z.2.val
  obtain ⟨ref, hRef, hMem, hCarrier⟩ := exists_mixedStagePhysicalWeightedCarrier G param maps
    ends hEnds (fun z ↦ by
      obtain ⟨rate, hr, hD⟩ := hDecay z.1
      exact ⟨rate, hr, hD z.2.val⟩)
  let weighted (z : Carrier) :=
    (hMem z).toLp (ambientStripJet (sphereProductInclusion (Dart E)) ref δ (maps z).map)
  let _ : TopologicalSpace Carrier :=
    TopologicalSpace.induced (fun z ↦ (param z, weighted z)) inferInstance
  have hTopo : SecondCountableTopology Carrier := hCarrier.1
  let _ : SecondCountableTopology Carrier := hTopo
  have hParam : Continuous param := hCarrier.2.1
  have hWeight : Continuous weighted := hCarrier.2.2
  let Good (z : Carrier) := Nonempty (MixedStripRegular G φ a fam z.1 z.2.val δ)
  have hLocal : ∀ z₀ : Carrier, ∃ N ∈ 𝓝 z₀, ∃ bad : Set HilbertParameters,
      IsNowhereDense bad ∧ ∀ z ∈ N, ¬ Good z → param z ∈ bad := by
    intro z₀
    obtain ⟨C⟩ := hCenters z₀.1 z₀.2.val z₀.2.property
    obtain ⟨read, hRead₀, hRead, hNear⟩ := hW a maps z₀ C.transport hδ.le C.tube C.tube_literal
      C.background C.background_jet ref hRef hMem hWeight.continuousAt
    have hR : ∀ᶠ z in 𝓝 z₀, read z ∈ C.region :=
      hRead (C.region_open.mem_nhds (by rw [hRead₀]; exact C.zero_mem))
    have hZero : ∀ᶠ z in 𝓝 z₀, C.equation (read z, param z) = 0 := by
      filter_upwards [hR, hNear] with z hz hNearZ
      apply Lp.ext
      filter_upwards [C.equation_literal _ ⟨hz, hNearZ.1⟩ (param z),
        Lp.coeFn_zero (Dart E → EuclideanSpace ℝ (Fin 2)) 4
          (volume.restrict Floer.openStrip : Measure Point),
        ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with w hw h₀ hwS
      rw [hw, h₀]
      have he : stripResidual (fam.data (param z)) (C.tube.map (read z)) w = 0 := by
        have hMap : C.tube.map (read z) = z.2.val.map := hNearZ.2
        rw [hMap]
        exact z.2.val.equation w hwS
      rw [he, map_zero, smul_zero, Pi.zero_apply]
    have hSmooth := C.equation_smooth.contDiffAt
      ((C.region_open.prod isOpen_univ).mem_nhds
        (show (read z₀, param z₀) ∈ C.region ×ˢ univ from ⟨hR.self_of_nhds, mem_univ _⟩))
    let W := StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ a (maps z₀) C.transport) 4
    let _ : CompleteSpace W := Submodule.topologicalClosure.completeSpace _
    apply exists_nativeRelative_badParameterNeighborhood param read C.equation 0 Good z₀
      hParam.continuousAt hRead hZero.self_of_nhds hSmooth
      (by rw [hRead₀]; exact C.left_fredholm) (by rw [hRead₀]; exact C.derivative_onto) hZero
    filter_upwards [hR, hNear, hZero] with z hRegion hNearZ hZeroZ
    intro hSurj
    refine ⟨⟨rfl, z₀.1, chord z₀.1 i₀, chord z₀.1 o₀, rfl, rfl, z₀.2.val, C,
      read z, hNearZ.1, hRegion, hNearZ.2, hZeroZ, ?_⟩⟩
    rw [← C.fderiv_fixedSpatial z.1 hRegion]
    exact hSurj
  filter_upwards [(residual_nativeRelative_good_of_local param Good hLocal).1] with p hp u hu
  exact hp ⟨p, ⟨u, hu⟩⟩ rfl

/-- **Package R, from the readout.** The weighted readout implies `ResidualRegular`: the
countable (finite) intersection over the stages `s` and the reference chord pairs `(i₀, o₀)` of
the residual sets of the chord strata. The end profiles of a stratum are the reference chords; the
end jets of `AmbientEndJets` (one rate above `δ` per parameter and chord pair) are its decay
hypothesis; the joint centres are its centre hypothesis. -/
theorem residualRegular_of_weightedReadout {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (hW : WeightedReadout G φ) :
    ResidualRegular G φ := by
  classical
  intro a ha U fam _ δ hδ hJets hCentres
  let chord (p : HilbertParameters) (s : Finset E) := heightStagePerturbation_chordEquiv G fam p s
  let Q (p : HilbertParameters) := ∀ (s : Finset E)
    (i₀ o₀ : mixedStageChord G (mixedStageRoundData a) s), HeightStage G s →
    ∀ u : Strip (fam.data p) (chord p s i₀) (chord p s o₀), u.Nonstationary →
      Nonempty (MixedStripRegular G φ a fam p u δ)
  have hGeneric : ∀ᶠ p in residual HilbertParameters, Q p := by
    change ∀ᶠ p in residual HilbertParameters, ∀ (s : Finset E) (i₀ o₀ : _), _
    rw [eventually_countable_forall]
    intro s
    have _ : Finite (mixedStageChord G (mixedStageRoundData a) s) :=
      genericHeightAxes_finite G φ ha s
    rw [eventually_countable_forall]
    intro i₀
    rw [eventually_countable_forall]
    intro o₀
    by_cases hs : HeightStage G s
    · let ends (out : Bool) (w : Point) :=
        sphereProductInclusion (Dart E) ((if out then o₀ else i₀).val (chordParameter w.2))
      have hStratum := residual_mixedStage_regularChordStratum G φ hW a fam s i₀ o₀ hδ ends
        (fun out ↦ contDiffOn_mixedStageChordAmbient G a (if out then o₀ else i₀))
        (fun p ↦ by
          obtain ⟨rate, hRate, hAmb⟩ := hJets p s hs (chord p s i₀) (chord p s o₀)
          refine ⟨rate, hRate, fun u out k ↦ ?_⟩
          obtain ⟨C₀, R₀, hC₀, hR₀, hb⟩ := hAmb u out k
          refine ⟨C₀, R₀, hC₀, hR₀, fun w hw hR ↦ ?_⟩
          have hSame : (if out then chord p s o₀ else chord p s i₀).val =
              (if out then o₀ else i₀).val := by
            cases out <;> rfl
          have hb' := hb w.1 w.2 hw hR
          rw [hSame] at hb'
          exact hb')
        (fun p u hu ↦ hCentres p s hs (chord p s i₀) (chord p s o₀) u hu)
      filter_upwards [hStratum] with p hp _ u hu
      exact hp u hu
    · exact Eventually.of_forall fun p hs' ↦ absurd hs' hs
  filter_upwards [hGeneric] with p hp
  intro s hs A hA i o u hu
  subst hA
  obtain ⟨i₀, rfl⟩ := (chord p s).surjective i
  obtain ⟨o₀, rfl⟩ := (chord p s).surjective o
  exact hp s i₀ o₀ hs u hu

/-- **Package R.** `ResidualRegular G φ` holds, with no hypothesis beyond the graph data: the
readout is the proved `weightedReadout`. -/
theorem residualRegular {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : ResidualRegular G φ :=
  residualRegular_of_weightedReadout G φ (weightedReadout G φ)

end JainFirst.Unconditional.StageRegularity
