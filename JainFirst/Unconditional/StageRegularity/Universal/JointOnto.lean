module

public import JainFirst.Unconditional.StageRegularity.Interfaces
public import JainFirst.Unconditional.StageRegularity.Joint.Partials

/-!
# The full derivative of a joint section at a visited centre is onto (for package C)

The step of the template `exists_roundGraphRelativeJointCenters`
(`RoundGraphRelativeJointCenterExistence.lean`) that turns the universal surjectivity of the two
partial derivatives into the fields `left_fredholm` and `derivative_onto` of a joint centre, stated
from the bare statement `UniversalAtVisit` and the required visits of the stage
(`RequiredVisits`, retained by the perturbation family for every member): for any joint section
`C`, smooth on `R ×ˢ univ`, whose state partial at `(0, p₀)` is the spatial linearization of a
centred tube and whose parameter partial is given by the weighted parameter value, the full
derivative at `(0, p₀)` has Fredholm left partial and is onto.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.StagePerturbation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Λ" => HilbertParameters
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Joint derivative onto at a visited centre.** Given `UniversalAtVisit`, a nonstationary strip
`v` of the family datum `fam.data p₀` of a stage with the required visits, a centred tube `S` of
its compatible core with the true jet background and Fredholm spatial linearization, and a joint
section `C` (smooth on `R ×ˢ univ`, `0 ∈ R` open) with state partial `S.spatialLinearization …`
at `0` and parameter partial `dParam` (weighted parameter value) at `p₀`: the full derivative of
`C` at `(0, p₀)` has Fredholm left partial and is onto. These are the fields `left_fredholm` and
`derivative_onto` of `MixedJointCenter`. -/
theorem jointSection_fredholm_onto_of_universalAtVisit (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (hUV : UniversalAtVisit G φ)
    (a : D → Vec3) {U : Set Pt} (fam : HeightStagePerturbation a U) (hU : FrozenCollars G a U)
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

end JainFirst.Unconditional.StageRegularity
