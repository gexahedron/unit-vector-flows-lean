module

public import JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.Section
public import JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.AtVisit
public import JainFirst.Unconditional.CylindricalEndData.FalseEnd.Adapter
public import JainFirst.Unconditional.StageRegularity.Centers.JointCenters
public import JainFirst.Unconditional.StageRegularity.Joint.Partials
public import JainFirst.Unconditional.StageRegularity.Frame.ConjugacyCentred

/-!
# Package C': joint centres at every nonstationary strip over an `ActiveHeightFamily` (agent `fja`)

Re-typing of `StageRegularity/Universal/JointOnto.lean:57` and `StageRegularity/Centers/JointCenters.lean:183` from
`HeightStagePerturbation` to `ActiveHeightFamily`, at one stage `s` of any kind (no `HeightStage` guard; the
Fredholm hypothesis is used at `s` only). Statement `ActiveJointCentersExist` (`FalseEnd/Interfaces.lean:287`).

Reused as they are (stated for an arbitrary datum, not for the family): the certified transport and jet background
`exists_mixedStageCompatibleCore_certifiedJetBackground` (`JointCenters.lean:90`), the Fredholm state derivative by
conjugacy `isFredholm_spatialLinearization_of_fredholmAt` (`JointCenters.lean:150`), the frame conjugacy
`frameConjugacy` (`Frame/ConjugacyCentred.lean:176`), the partials `fderiv_eq_coprod_of_partials`
(`Joint/Partials.lean:29`), and the round chord ends of the family `activeEndsRound` (package AR, `Adapter.lean`)
in place of `HeightStagePerturbation.ends_round`.

* `Centres.jointSection_fredholm_onto` — copy of `jointSection_fredholm_onto_of_universalAtVisit`;
* `activeJointCentersExist_of : ActiveJointSectionExists → ActiveUniversalAtVisit → FrameConjugacy →
  ActiveJointCentersExist` — copy of `jointCentersExist_of`;
* `activeJointCentersExist : ActiveJointCentersExist G φ` — **package C', no hypothesis**.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.CylindricalEndData.FalseEnd

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StagePerturbation JainFirst.Unconditional.StageRegularity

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
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Λ" => HilbertParameters
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Copy of `jointSection_fredholm_onto_of_universalAtVisit` (**joint derivative onto at a visited centre**) over an
`ActiveHeightFamily`: given `ActiveUniversalAtVisit`, a nonstationary strip `v` of the family datum `fam.data p₀` of a
stage with the required visits, a centred tube `S` of its compatible core with the true jet background and Fredholm
spatial linearization, and a joint section `C` with state partial `S.spatialLinearization …` at `0` and parameter
partial `dParam` (weighted parameter value) at `p₀`: the full derivative of `C` at `(0, p₀)` has Fredholm left
partial and is onto. -/
theorem Centres.jointSection_fredholm_onto (hUV : ActiveUniversalAtVisit G φ)
    (a : D → Vec3) {U : Set Pt} (fam : ActiveHeightFamily a U) (hU : FrozenCollars G a U)
    (p₀ : Λ) {s : Finset E} (hReq : RequiredVisits G a U (fam.data p₀) s)
    {i o : mixedStageChord G (fam.data p₀) s} (v : Strip (fam.data p₀) i o)
    (hv : v.Nonstationary)
    (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G v).straightened a)) {δ : ℝ}
    (S : SpatialStripTube Iₛ (M := Pt) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ a (MixedStageCompatibleCoreMap.ofStrip G v) T))
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ a
      (MixedStageCompatibleCoreMap.ofStrip G v) T)
    (hMap : S.map 0 = v.map) (bg : Point →ᵇ Jets)
    (hJet : ∀ w ∈ Floer.closedStrip,
      bg w = mixedStageCompatibleCoreSpatialJetAt G a (MixedStageCompatibleCoreMap.ofStrip G v) T w)
    (W : Set Jets) (hW : IsOpen W)
    (hg : ContDiffOn ℝ ∞
      (mixedStageCompatibleCoreSpatialPrincipal G φ a (MixedStageCompatibleCoreMap.ofStrip G v)
        (fam.data p₀).complexStructure)
      (W ×ˢ ball (0 : Fibre) S.radius))
    (hf : ContDiffOn ℝ ∞
      (mixedStageCompatibleCoreSpatialZerothResidual G φ a (MixedStageCompatibleCoreMap.ofStrip G v)
        (fam.data p₀).complexStructure)
      (W ×ˢ ball (0 : Fibre) S.radius))
    (hBg : bg ∈ boundedCompositionDomain W)
    (hFred : (S.spatialLinearization bg W hW _ _ hg hf).IsFredholm)
    {R : Set (StripW1p δ
      (mixedStageCompatibleCoreSpatialPlanes G φ a (MixedStageCompatibleCoreMap.ofStrip G v) T) 4)}
    (hR : IsOpen R) (h0 : 0 ∈ R)
    (C : StripW1p δ
        (mixedStageCompatibleCoreSpatialPlanes G φ a (MixedStageCompatibleCoreMap.ofStrip G v) T) 4 ×
        Λ → StripLp (E := Fibre) 4)
    (hC : ContDiffOn ℝ ∞ C (R ×ˢ univ))
    (hState : HasFDerivAt (fun b ↦ C (b, p₀)) (S.spatialLinearization bg W hW _ _ hg hf) 0)
    (dParam : Λ →L[ℝ] StripLp (E := Fibre) 4) (hdP : HasFDerivAt (fun p ↦ C (0, p)) dParam p₀)
    (hParam : ∀ q : Λ, dParam q =ᵐ[μ] fun w ↦
      Real.exp (δ * |w.1|) • roundGraphRelativeParameterValue S fam.data p₀ q w) :
    ((fderiv ℝ C (0, p₀)).comp (ContinuousLinearMap.inl ℝ (StripW1p δ
      (mixedStageCompatibleCoreSpatialPlanes G φ a (MixedStageCompatibleCoreMap.ofStrip G v) T) 4)
      Λ)).IsFredholm ∧
      Surjective (fderiv ℝ C (0, p₀)) := by
  obtain ⟨Vis, hVis, hVisne, hFree⟩ := hReq i o v hv
  obtain ⟨hFull, hInl, -⟩ := fderiv_eq_coprod_of_partials C hR h0 p₀ hC hState hdP
  refine ⟨?_, ?_⟩
  · rw [hInl]
    exact hFred
  · rw [hFull.fderiv]
    exact hUV a fam hU p₀ v T S hTube hMap bg hJet W hW hg hf hBg hFred dParam hParam Vis hVis
      hVisne hFree

/-- Copy of `jointCentersExist_of` (**package C', implication form**): the joint section (`ActiveJointSectionExists`),
universal surjectivity at a visit (`ActiveUniversalAtVisit`) and the frame conjugacy (`FrameConjugacy`) give a joint
centre at every nonstationary strip of the stage `s` (any stage) of every family datum with the required visits, at
every weight at which the family data at `s` have the compatible-core Fredholm sections. -/
theorem activeJointCentersExist_of (hJ : ActiveJointSectionExists G φ) (hUV : ActiveUniversalAtVisit G φ)
    (hT : FrameConjugacy G φ) : ActiveJointCentersExist G φ := by
  intro a ha U fam hU δ hδ s hFred p₀ hReq i o v hv
  obtain ⟨T, -, bg, hJet, hCompact⟩ := exists_mixedStageCompatibleCore_certifiedJetBackground G φ ha
    (fam.sameHamiltonian p₀) (fun st ↦ activeEndsRound G a fam hU p₀ st) v
  obtain ⟨S, W, hW, hg, hf, hBg, hTube, hMap, hDom, hReal, R, C, hR, h0, hRS, hC, hz, -, hState,
    hRes, dP, hdP, hdPae⟩ := hJ a fam hU p₀ v T δ hδ bg hJet hCompact
  have hF₀ := isFredholm_spatialLinearization_of_fredholmAt G φ hT a (fam.sameHamiltonian p₀) v hδ
    (hFred p₀ i o v) T bg hJet S hTube hMap W hW hDom (hg p₀) (hf p₀) hBg
  obtain ⟨hLeft, hOnto⟩ := Centres.jointSection_fredholm_onto G φ hUV a fam hU p₀ hReq
    v hv T S hTube hMap bg hJet W hW (hg p₀) (hf p₀) hBg hF₀ hR h0 C hC hState dP hdP hdPae
  exact ⟨⟨T, bg, hJet, S, hTube, hMap, W, hW, hBg, hDom, hg, hf, hReal, R, hR, h0, hRS, C, hC,
    hRes, hz, hLeft, hOnto⟩⟩

/-- **Package C'.** `ActiveJointCentersExist` holds, with no further hypothesis: J' (`activeJointSectionExists`),
U' (`activeUniversalAtVisit`) and the frame conjugacy (`frameConjugacy`) are proved. -/
theorem activeJointCentersExist : ActiveJointCentersExist G φ :=
  activeJointCentersExist_of G φ (activeJointSectionExists G φ) (activeUniversalAtVisit G φ)
    (frameConjugacy G φ)

end JainFirst.Unconditional.CylindricalEndData.FalseEnd
