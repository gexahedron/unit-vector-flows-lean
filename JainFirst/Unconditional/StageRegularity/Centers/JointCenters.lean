module

public import JainFirst.Unconditional.StageRegularity.Interfaces
public import JainFirst.Unconditional.StageRegularity.Joint.Section
public import JainFirst.Unconditional.StageRegularity.Universal.AtVisit
public import JainFirst.Unconditional.StageRegularity.Universal.JointOnto
public import JainFirst.Unconditional.StageRegularity.Frame.ConjugacyCentred
public import JainFirst.Unconditional.StagePerturbation.Family
public import JainFirst.Unconditional.OrdinaryStage.Selection
public import JainFirst.Pairwise.MixedStageCompatibleCoreEndProfiles
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialFeatureTail
public import JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting

/-!
# Joint centres at every nonstationary strip of a height stage (package C)

Mixed-stage port of `exists_roundGraphRelativeJointCenters`
(`Floer/V4/PairExistence/RoundGraphRelativeJointCenterExistence.lean`), step by step:

1. **Transport.** The certified rotation transport of the straightened compatible core
   (`exists_stripProductTransport_certified`, `MixedStageCompatibleCoreMap.straightened_smooth`).
2. **Jet background with compact range**
   (`exists_mixedStageCompatibleCore_certifiedJetBackground`): the common end charts of the actual
   tails (`exists_mixedStageCompatibleCore_uniform_C1`, from the generic axes and the round chord
   ends of the datum), read on the straightened core (`straightened_ofStrip_eq`), give the
   background by `exists_mixedStageCompatibleCoreSpatialJetBackground_of_chart_tails` — the same
   construction as inside `exists_mixedStageCompatibleCore_uniform_fredholm_spatialSectionCharts`;
   the template's `exists_roundGraphRelativePair_uniform_spatialJetBackground`.
3. **Joint section** in state and parameter: `JointSectionExists` (package J).
4. **Fredholm state derivative at the centre** (`isFredholm_spatialLinearization_of_fredholmAt`):
   the witness of `MixedStageCompatibleCoreFredholmAt` at the family datum is a completed physical
   section with Fredholm linearization (`exists_completedPhysicalSection_of_fredholmAt`); the frame
   conjugacy (`FrameConjugacy`, package T, with `m₀ = core v`, the new tube and the centre `b = 0`)
   conjugates its linearization to the derivative of the section of the new tube at `0`, which is
   that tube's spatial linearization (`spatialSection_hasFDerivAt_zero`). This replaces the template's
   separate `exists_roundGraphRelativePair_uniform_fredholm_on_spatialSectionChart`: no weight
   interval beyond the hypothesis of `JointCentersExist` is introduced.
5. **Onto full derivative**: universal surjectivity at a visit (`UniversalAtVisit`, package U),
   through `jointSection_fredholm_onto_of_universalAtVisit`, with the visits `RequiredVisits`.

* `jointCentersExist_of : JointSectionExists → UniversalAtVisit → FrameConjugacy → JointCentersExist`
  (the implication form of the plan).
* `jointCentersExist : JointCentersExist G φ` (outright, from `jointSectionExists`,
  `universalAtVisit`, `frameConjugacy`).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StagePerturbation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters
local notation "Wb" => BoundaryCoordinates (Module.finrank ℝ (V → Fin 3 → ℝ))
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Certified transport and jet background with compact range** at an arbitrary strip `v` of a
datum `A` with the height Hamiltonian and round chord ends at every stage, for generic axes: the
background is the true jet of the straightened compatible core in the transport on the closed strip,
and the closure of its range lies over the (compact) feature image. Same construction as in the
compatible-core Fredholm theorem; the end charts come from `exists_mixedStageCompatibleCore_uniform_C1`. -/
theorem exists_mixedStageCompatibleCore_certifiedJetBackground {a : D → Vec3}
    (ha : GenericHeightAxes G φ a) {A : StripData σ}
    (hH : A.hamiltonian = (mixedStageRoundData a).hamiltonian)
    (hRound : ∀ stage : Finset E, MixedStageCompatibleCoreRoundEnds G A stage)
    {s : Finset E} {i o : mixedStageChord G A s} (v : Strip A i o) :
    ∃ T : StripProductTransport ((core v).straightened a),
      (∀ d, SphereStripCertifiedTails (stripSphereCoordinate ((core v).straightened a) d)
        (T.coords d).matrix) ∧
      ∃ bg : Point →ᵇ Jets,
        (∀ w ∈ Floer.closedStrip, bg w = mixedStageCompatibleCoreSpatialJetAt G a (core v) T w) ∧
        closure (range bg) ⊆
          Prod.fst ⁻¹' range (mixedStageCompatibleCoreSpatialFeatures G a (core v) T) := by
  obtain ⟨γ, hγ, hC1⟩ := exists_mixedStageCompatibleCore_uniform_C1 G φ a hH
    (genericHeightAxes_nondegenerate G φ ha) (genericHeightAxes_finite G φ ha) hRound
  have hκ : 0 < γ / 2 := half_pos hγ
  have hκγ : γ / 2 < γ := half_lt_self hγ
  have hw : (core v).straightened a = chordFlowStraightenedMap hω v :=
    MixedStageCompatibleCoreMap.straightened_ofStrip_eq a hH v
  have hw' : (core v).straightened a = (chordFlowStraightenedStrip hσ v).map := hw
  have hStrip : Floer.closedStrip = Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1) := by
    ext z
    exact ⟨fun hz ↦ ⟨mem_univ _, hz⟩, fun hz ↦ hz.2⟩
  obtain ⟨T, hCert⟩ := exists_stripProductTransport_certified ((core v).straightened a)
    ((core v).straightened_smooth a)
  have hEnds (positive : Bool) : ∃ (x : Pt) (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Wb) Pt Wb ∞),
      (∀ t, (core v).straightened a ((if positive = true then chordFinish else chordStart), t) = x) ∧
      x ∈ ψ.source ∧ ψ x = 0 ∧
      ∃ C > (0 : ℝ), ∀ᶠ r in (if positive = true then (atTop : Filter ℝ) else atBot),
        ∀ t ∈ Icc (0 : ℝ) 1,
          stripMap ((core v).straightened a) (r, t) ∈ ψ.source ∧
          ‖ψ (stripMap ((core v).straightened a) (r, t))‖ +
            ‖fderivWithin ℝ (ψ ∘ stripMap ((core v).straightened a)) Floer.closedStrip (r, t)‖ ≤
            C * Real.exp (-(γ / 2) * |r|) := by
    cases positive
    · obtain ⟨ψ, hx, h0, hP⟩ := hC1 s o true
      obtain ⟨B, hB, hb⟩ := hP i v (γ / 2) hκ hκγ
      refine ⟨o.val chordStart, ψ, ?_, hx, h0, B, hB, ?_⟩
      · rw [hw]
        exact chordFlowStraightenedMap_atOutput hω v
      · rw [hw', hStrip]
        exact hb
    · obtain ⟨ψ, hx, h0, hP⟩ := hC1 s i false
      obtain ⟨B, hB, hb⟩ := hP o v (γ / 2) hκ hκγ
      refine ⟨i.val chordStart, ψ, ?_, hx, h0, B, hB, ?_⟩
      · rw [hw]
        exact chordFlowStraightenedMap_atInput hω v
      · rw [hw', hStrip]
        exact hb
  obtain ⟨bg, -, hCompact, hJet⟩ :=
    exists_mixedStageCompatibleCoreSpatialJetBackground_of_chart_tails G a (core v) T
      (subset_univ _) hCert hκ hEnds
  exact ⟨T, hCert, bg, hJet, hCompact⟩

/-- **Fredholm state derivative of a centred chart, by conjugacy.** If the strip `v` of a datum `A`
with the height Hamiltonian has the compatible-core Fredholm section at the weight `δ`, then the
spatial linearization of **any** centred tube of `v` (canonical compact tube, true jet background,
coefficient domain, smooth coefficients of `A`) is Fredholm: the witness is a completed physical
section with Fredholm linearization (`exists_completedPhysicalSection_of_fredholmAt`), and the frame
conjugacy at the centre `b = 0` conjugates it to the derivative of the new section at `0`, which is
the new spatial linearization. -/
theorem isFredholm_spatialLinearization_of_fredholmAt (hT : FrameConjugacy G φ) (a : D → Vec3)
    {A : StripData σ} (hH : A.hamiltonian = (mixedStageRoundData a).hamiltonian)
    {s : Finset E} {i o : mixedStageChord G A s} (v : Strip A i o) {δ : ℝ} (hδ : 0 < δ)
    (hFred : MixedStageCompatibleCoreFredholmAt G φ a v δ)
    (T : StripProductTransport ((core v).straightened a)) (bg : Point →ᵇ Jets)
    (hJet : ∀ w ∈ Floer.closedStrip, bg w = mixedStageCompatibleCoreSpatialJetAt G a (core v) T w)
    (S : SpatialStripTube Iₛ (M := Pt) δ (mixedStageCompatibleCoreSpatialPlanes G φ a (core v) T))
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ a (core v) T)
    (hMap : S.map 0 = v.map) (W : Set Jets) (hW : IsOpen W)
    (hDom : W ×ˢ ball (0 : Fibre) S.radius ⊆
      roundGraphSpatialPrimary ⁻¹' mixedStageCompatibleCoreSpatialCoefficientDomain G φ a (core v))
    (hg : ContDiffOn ℝ ∞
      (mixedStageCompatibleCoreSpatialPrincipal G φ a (core v) A.complexStructure)
      (W ×ˢ ball (0 : Fibre) S.radius))
    (hf : ContDiffOn ℝ ∞
      (mixedStageCompatibleCoreSpatialZerothResidual G φ a (core v) A.complexStructure)
      (W ×ˢ ball (0 : Fibre) S.radius))
    (hBg : bg ∈ boundedCompositionDomain W) :
    (S.spatialLinearization bg W hW _ _ hg hf).IsFredholm := by
  obtain ⟨C, hC, -, -⟩ := exists_completedPhysicalSection_of_fredholmAt G φ a v hFred
  obtain ⟨e, t, he⟩ := hT a A hH (core v) v hδ T bg hJet S hTube W hW hDom hg hf hBg 0
    S.zero_mem_core hMap C
  have hD := (S.spatialSection_hasFDerivAt_zero bg W hW _ _ hg hf hBg).fderiv
  rw [hD] at he
  have h1 : (C.linearization.comp e.toContinuousLinearMap).IsFredholm :=
    ContinuousLinearMap.isFredholm_comp_equiv.mpr hC
  rw [he] at h1
  exact ContinuousLinearMap.isFredholm_equiv_comp.mp h1

/-- **Package C, implication form.** The joint section (`JointSectionExists`), universal
surjectivity at a visit (`UniversalAtVisit`) and the frame conjugacy (`FrameConjugacy`) give a joint
centre at every nonstationary strip of every height stage of every family datum, at every weight at
which the family data have the compatible-core Fredholm sections. -/
theorem jointCentersExist_of (hJ : JointSectionExists G φ) (hUV : UniversalAtVisit G φ)
    (hT : FrameConjugacy G φ) : JointCentersExist G φ := by
  intro a ha U fam hU δ hδ hFred p₀ s hs hReq i o v hv
  obtain ⟨T, -, bg, hJet, hCompact⟩ := exists_mixedStageCompatibleCore_certifiedJetBackground G φ ha
    (fam.sameHamiltonian p₀) (fun st ↦ fam.ends_round G hU.2 p₀ st) v
  obtain ⟨S, W, hW, hg, hf, hBg, hTube, hMap, hDom, hReal, R, C, hR, h0, hRS, hC, hz, -, hState,
    hRes, dP, hdP, hdPae⟩ := hJ a fam hU p₀ v T δ hδ bg hJet hCompact
  have hF₀ := isFredholm_spatialLinearization_of_fredholmAt G φ hT a (fam.sameHamiltonian p₀) v hδ
    (hFred p₀ s hs i o v) T bg hJet S hTube hMap W hW hDom (hg p₀) (hf p₀) hBg
  obtain ⟨hLeft, hOnto⟩ := jointSection_fredholm_onto_of_universalAtVisit G φ hUV a fam hU p₀ hReq
    v hv T S hTube hMap bg hJet W hW (hg p₀) (hf p₀) hBg hF₀ hR h0 C hC hState dP hdP hdPae
  exact ⟨⟨T, bg, hJet, S, hTube, hMap, W, hW, hBg, hDom, hg, hf, hReal, R, hR, h0, hRS, C, hC,
    hRes, hz, hLeft, hOnto⟩⟩

/-- **Package C.** `JointCentersExist` holds, with no further hypothesis: packages J, U and T are
proved (`jointSectionExists`, `universalAtVisit`, `frameConjugacy`). -/
theorem jointCentersExist : JointCentersExist G φ :=
  jointCentersExist_of G φ (jointSectionExists G φ) (universalAtVisit G φ) (frameConjugacy G φ)

end JainFirst.Unconditional.StageRegularity
