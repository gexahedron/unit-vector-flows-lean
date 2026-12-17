module

public import JainFirst.Unconditional.CylindricalEndData.Boundary.Structures
public import JainFirst.Unconditional.CylindricalEndData.Escape.Interfaces
public import JainFirst.Unconditional.StageRegularity.Interfaces
public import JainFirst.Pairwise.NativeCylindricalEndsLagrangian
public import JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity

/-!
# Statements: residual regularity of the false ends (agent `fer`)

Blueprint action `cylindrical-test-curves--false-end-residual-regularity`: "For the retained end family `Q` over
the escape collar, with the manuscript boundary structures, and the retained weight `δ`: for every stage `s`
(including `∅` and the full stage), residually many parameters `p` make every nonstationary strip of the end
equation `Q(p)` at the index `(s, false)`, between the vertex brane and the stage brane, regular in a realized
chart." Route: consults 021 and 022 (way 2), `blueprint/evidence/cylindrical-end-regularity-decision.md`.
Plan: `research/agents/cyl_end_data/false_end/survey/PLAN.md`.

**Statements only; nothing here is proved and nothing is assumed.** `Assembly.lean` proves the action from the
package statements below with proved theorems only.

## Objects

* Manuscript structures (`Boundary/`): `Jref = J₀` (`productStructure_compatible`), `upper = manuscriptUpper hR edge`
  (`J₀` at every false index). The seed of `(s, false)` is `mixedStageRoundData a` (`falseSeedRound`), the base
  coefficient of every end family at `(s, false)` is `0` (`falseBaseCoefficientZero`).
* `ActiveHeightFamily a U`: the field list of `StagePerturbation.HeightStagePerturbation` with the global field
  `coverage` (`[0,1] × sphere ⊆ interior support`) replaced by **support inclusion at active points**
  (`active_support`: where the cutoff is nonzero the ambient point lies in the interior of the support). The
  literal family `p ↦ Q.data p (s, false)` of an end family is one (package I): `active_support` from
  `cutoff_active`/`cutoff_support`; it does not have `coverage` (its support is only a neighbourhood of the
  closure of the permitted region), so it is **not** a `HeightStagePerturbation`.
* `ActiveJointCenter`, `ActiveStripRegular`, `StageRegularAt`: `MixedJointCenter`, `MixedStripRegular`, `RegularAt`
  of `StageRegularity/Interfaces.lean` with the family type replaced, and with **no stage restriction** (one stage
  `s : Finset E`, any; `HeightStage` excluded `∅` and the full stage only because the class `OrdinaryStageFamily`
  carries other Hamiltonians there).

## Statements

* The weight: `FalseEndWeight Q δ` is the shape of `SelectedWeight.StageWeight` for the end members at the false
  indices, at every stage: `0 < δ`, `HeightChordPairAdmissible` and `MixedStageCompatibleCoreFredholmAt` for every
  chord pair and strip of `Q.data p (s, false)`. This is what `end-family-weight-cap` (Open) has to supply at the
  retained `δ`; `FalseEndWeightCap` (provable now, package W) is a cap depending on the height alone below which
  it holds, to be composed by `min` into that node's cap.
* The action `FalseEndResidualRegularity` and its retained form `RetainedFalseEndRegularity`.
* Packages: J', U', C', R' (the analytic packages of `mixed-regularity` over `ActiveHeightFamily`, all stages),
  X (realized chart from a regular witness), E' (end jets of a datum), W' (weight cap of a datum), I (the false
  family), FC (frozen collars from the end collar), FV (visits from the end visits), AR (round chord ends),
  T (chord/brane transport to the end chords and the end brane).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.CylindricalEndData.FalseEnd

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block.F3
open JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StagePerturbation
open JainFirst.Unconditional.SelectedEndJets JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
open JainFirst.Unconditional.CylindricalEndData.Escape

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-! ## The generalized height family (no global coverage) -/

/-- The fields of `HeightStagePerturbation a U` with `coverage` replaced by `active_support`: a relative Hilbert
family of strip data with the height Hamiltonian of `mixedStageRoundData a`, Cayley chart about `J₀` with no base
coefficient, cutoff active exactly on the free target of the collar `U`, round at `p = 0` and off the free target;
at every point where the cutoff is nonzero, the ambient point lies in the interior of the support. -/
structure ActiveHeightFamily {E : Type} [Fintype E] (a : Dart E → Vec3)
    (U : Set (Dart E → UnitSphere)) where
  support : Compacts (ℝ × (Dart E → Vec3))
  cutoff : ℝ × (Dart E → Vec3) → ℝ
  radius : ℝ
  data : HilbertParameters → StripData (sphereProductForm (Dart E))
  active_support : ∀ q : ℝ × (Dart E → UnitSphere),
    cutoff (q.1, sphereProductInclusion (Dart E) q.2) ≠ 0 →
      (q.1, sphereProductInclusion (Dart E) q.2) ∈ interior (support : Set (ℝ × (Dart E → Vec3)))
  smoothCutoff : ContDiff ℝ ∞ cutoff
  radius_pos : 0 < radius
  cutoff_support : ∀ q : ℝ × (Dart E → UnitSphere),
    cutoff (q.1, sphereProductInclusion (Dart E) q.2) ≠ 0 ↔
      q ∈ chordFlowFreeTarget (mixedStageRoundData a) U
  sameHamiltonian : ∀ p, (data p).hamiltonian = (mixedStageRoundData a).hamiltonian
  jointSmooth : JointStripComplexSmooth (fun p ↦ (data p).complexStructure)
  coefficient : ∀ q : HilbertParameters × (ℝ × (Dart E → UnitSphere)),
    (fun C : TangentSpace (sphereProductModel (Dart E)) q.2.2 →L[ℝ]
        TangentSpace (sphereProductModel (Dart E)) q.2.2 ↦
      C.toLinearMap ∈
          ((sphereProductForm_isSymplectic (Dart E)).isNondegenerate.symplecticFormAt
            q.2.2).compatibleCayleyBall
          ((potentialProductStructure (Dart E)).almostComplexStructureAt q.2.2) ∧
        (data q.1).complexStructure.tangentEndomorphism q.2 =
          (potentialProductStructure (Dart E)).toEndomorphism q.2.2 * (1 + C) *
            Ring.inverse (1 - C))
      (nativeRelativeHilbertCoefficient (sphereProductForm (Dart E))
        (potentialProductStructure (Dart E)) (sphereProductInclusion (Dart E))
        (sphereProductNormalize (Dart E)) support cutoff
        ((OpenPartialHomeomorph.univBall (0 : HilbertParameters) radius) q.1) q.2)
  zero_round : ∀ q : ℝ × (Dart E → UnitSphere),
    (data 0).complexStructure.tangentEndomorphism q =
      (potentialProductStructure (Dart E)).toEndomorphism q.2
  frozen : ∀ (p : HilbertParameters) (q : ℝ × (Dart E → UnitSphere)),
    q ∉ chordFlowFreeTarget (mixedStageRoundData a) U →
      (data p).complexStructure.tangentEndomorphism q =
        (potentialProductStructure (Dart E)).toEndomorphism q.2

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## Joint centres and regular witnesses over the generalized family (every stage) -/

/-- `MixedJointCenter` (`StageRegularity/Interfaces.lean:183`) over `fam : ActiveHeightFamily a U`, at a strip `v`
of `fam.data p₀` of **any** stage `s`. -/
structure ActiveJointCenter (a : D → Vec3) {U : Set Pt} (fam : ActiveHeightFamily a U)
    (p₀ : Λ) {s : Finset E} {i o : mixedStageChord G (fam.data p₀) s}
    (v : Strip (fam.data p₀) i o) (δ : ℝ) where
  transport : StripProductTransport ((core v).straightened a)
  background : Point →ᵇ Jets
  background_jet : ∀ w ∈ Floer.closedStrip,
    background w = mixedStageCompatibleCoreSpatialJetAt G a (core v) transport w
  tube : SpatialStripTube Iₛ (M := Pt) δ (mixedStageCompatibleCoreSpatialPlanes G φ a (core v) transport)
  tube_literal : tube.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ a (core v) transport
  tube_center : tube.map 0 = v.map
  features : Set Jets
  features_open : IsOpen features
  background_mem : background ∈ boundedCompositionDomain features
  domain : features ×ˢ ball (0 : Fibre) tube.radius ⊆
    roundGraphSpatialPrimary ⁻¹' mixedStageCompatibleCoreSpatialCoefficientDomain G φ a (core v)
  gSmooth : ∀ p : Λ, ContDiffOn ℝ ∞
    (mixedStageCompatibleCoreSpatialPrincipal G φ a (core v) (fam.data p).complexStructure)
    (features ×ˢ ball (0 : Fibre) tube.radius)
  fSmooth : ∀ p : Λ, ContDiffOn ℝ ∞
    (mixedStageCompatibleCoreSpatialZerothResidual G φ a (core v) (fam.data p).complexStructure)
    (features ×ˢ ball (0 : Fibre) tube.radius)
  section_realized :
    (tube.spatialSectionChart background features features_open
      (mixedStageCompatibleCoreSpatialPrincipal G φ a (core v) (fam.data p₀).complexStructure)
      (mixedStageCompatibleCoreSpatialZerothResidual G φ a (core v) (fam.data p₀).complexStructure)
      (gSmooth p₀) (fSmooth p₀) (fam.data p₀) i o).SectionRealized (fam.data p₀) i o B₀
        (nativeStageBrane s)
  region : Set (StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ a (core v) transport) 4)
  region_open : IsOpen region
  zero_mem : 0 ∈ region
  region_subset : region ⊆ tube.region
  equation : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ a (core v) transport) 4 × Λ →
    StripLp (E := Fibre) 4
  equation_smooth : ContDiffOn ℝ ∞ equation (region ×ˢ univ)
  equation_literal : ∀ b ∈ region ∩ tube.core, ∀ p : Λ, equation (b, p) =ᵐ[μ] fun w ↦
    Real.exp (δ * |w.1|) • tube.frame b w (stripResidual (fam.data p) (tube.map b) w)
  equation_zero : equation (0, p₀) = 0
  left_fredholm :
    ((fderiv ℝ equation (0, p₀)).comp (ContinuousLinearMap.inl ℝ
      (StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ a (core v) transport) 4) Λ)).IsFredholm
  derivative_onto : Surjective (fderiv ℝ equation (0, p₀))

/-- `MixedStripRegular` (`StageRegularity/Interfaces.lean:230`) over the generalized family. -/
structure ActiveStripRegular (a : D → Vec3) {U : Set Pt} (fam : ActiveHeightFamily a U)
    (p : Λ) {A : StripData σ} {s : Finset E} {i o : mixedStageChord G A s} (u : Strip A i o)
    (δ : ℝ) where
  data_eq : A = fam.data p
  referenceParameter : Λ
  referenceInput : mixedStageChord G (fam.data referenceParameter) s
  referenceOutput : mixedStageChord G (fam.data referenceParameter) s
  input_map : referenceInput.val = i.val
  output_map : referenceOutput.val = o.val
  reference : Strip (fam.data referenceParameter) referenceInput referenceOutput
  chart : ActiveJointCenter G φ a fam referenceParameter reference δ
  coordinate : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ a (core reference)
    chart.transport) 4
  coordinate_core : coordinate ∈ chart.tube.core
  coordinate_region : coordinate ∈ chart.region
  actual_map : chart.tube.map coordinate = u.map
  equation_zero : chart.equation (coordinate, p) = 0
  derivative_onto : Surjective (fderiv ℝ
    (chart.tube.spatialSection chart.background chart.features chart.features_open
      (mixedStageCompatibleCoreSpatialPrincipal G φ a (core reference) (fam.data p).complexStructure)
      (mixedStageCompatibleCoreSpatialZerothResidual G φ a (core reference)
        (fam.data p).complexStructure)
      (chart.gSmooth p) (chart.fSmooth p)) coordinate)

/-- `RegularAt` at **one** stage `s` (any stage): every nonstationary strip of `fam.data p` at `s` has a regular
witness at the weight `δ`. -/
def StageRegularAt {a : D → Vec3} {U : Set Pt} (fam : ActiveHeightFamily a U) (p : Λ) (s : Finset E)
    (δ : ℝ) : Prop :=
  ∀ A : StripData σ, A = fam.data p →
    ∀ (i o : mixedStageChord G A s) (u : Strip A i o), u.Nonstationary →
      Nonempty (ActiveStripRegular G φ a fam p u δ)

/-! ## The analytic packages over the generalized family (every stage) -/

/-- **Package J'.** `StageRegularity.JointSectionExists` (`Interfaces.lean:270`) over `ActiveHeightFamily`. -/
def ActiveJointSectionExists : Prop :=
  ∀ (a : D → Vec3) {U : Set Pt} (fam : ActiveHeightFamily a U), FrozenCollars G a U →
    ∀ (p₀ : Λ) {s : Finset E} {i o : mixedStageChord G (fam.data p₀) s}
      (v : Strip (fam.data p₀) i o) (T : StripProductTransport ((core v).straightened a))
      (δ : ℝ), 0 < δ → ∀ bg : Point →ᵇ Jets,
      (∀ w ∈ Floer.closedStrip, bg w = mixedStageCompatibleCoreSpatialJetAt G a (core v) T w) →
      closure (range bg) ⊆
        Prod.fst ⁻¹' range (mixedStageCompatibleCoreSpatialFeatures G a (core v) T) →
      ∃ (S : SpatialStripTube Iₛ (M := Pt) δ (mixedStageCompatibleCoreSpatialPlanes G φ a (core v) T))
        (W : Set Jets) (hW : IsOpen W)
        (hg : ∀ p : Λ, ContDiffOn ℝ ∞
          (mixedStageCompatibleCoreSpatialPrincipal G φ a (core v) (fam.data p).complexStructure)
          (W ×ˢ ball (0 : Fibre) S.radius))
        (hf : ∀ p : Λ, ContDiffOn ℝ ∞
          (mixedStageCompatibleCoreSpatialZerothResidual G φ a (core v) (fam.data p).complexStructure)
          (W ×ˢ ball (0 : Fibre) S.radius)),
        bg ∈ boundedCompositionDomain W ∧
        S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ a (core v) T ∧
        S.map 0 = v.map ∧
        W ×ˢ ball (0 : Fibre) S.radius ⊆
          roundGraphSpatialPrimary ⁻¹' mixedStageCompatibleCoreSpatialCoefficientDomain G φ a (core v) ∧
        (S.spatialSectionChart bg W hW _ _ (hg p₀) (hf p₀) (fam.data p₀) i o).SectionRealized
          (fam.data p₀) i o B₀ (nativeStageBrane s) ∧
        ∃ (R : Set (StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ a (core v) T) 4))
          (C : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ a (core v) T) 4 × Λ →
            StripLp (E := Fibre) 4),
          IsOpen R ∧ 0 ∈ R ∧ R ⊆ S.region ∧ ContDiffOn ℝ ∞ C (R ×ˢ univ) ∧ C (0, p₀) = 0 ∧
          (∀ b ∈ R, C (b, p₀) =
            (S.spatialSectionChart bg W hW _ _ (hg p₀) (hf p₀) (fam.data p₀) i o).sectionMap b) ∧
          HasFDerivAt (fun b ↦ C (b, p₀)) (S.spatialLinearization bg W hW _ _ (hg p₀) (hf p₀)) 0 ∧
          (∀ b ∈ R ∩ S.core, ∀ p : Λ, C (b, p) =ᵐ[μ] fun w ↦
            Real.exp (δ * |w.1|) • S.frame b w (stripResidual (fam.data p) (S.map b) w)) ∧
          ∃ dParam : Λ →L[ℝ] StripLp (E := Fibre) 4,
            HasFDerivAt (fun p ↦ C (0, p)) dParam p₀ ∧
            ∀ q : Λ, dParam q =ᵐ[μ] fun w ↦
              Real.exp (δ * |w.1|) • roundGraphRelativeParameterValue S fam.data p₀ q w

/-- **Package U'.** `StageRegularity.UniversalAtVisit` (`Interfaces.lean:312`) over `ActiveHeightFamily`: the only
change in the proof (`Universal/AtVisit.lean:168`) is that the visit point lies in the interior of the support by
`active_support` at the nonzero cutoff, instead of by the global `coverage`. -/
def ActiveUniversalAtVisit : Prop :=
  ∀ (a : D → Vec3) {U : Set Pt} (fam : ActiveHeightFamily a U), FrozenCollars G a U →
    ∀ (p₀ : Λ) {s : Finset E} {i o : mixedStageChord G (fam.data p₀) s}
      (v : Strip (fam.data p₀) i o) (T : StripProductTransport ((core v).straightened a)) {δ : ℝ}
      (S : SpatialStripTube Iₛ (M := Pt) δ (mixedStageCompatibleCoreSpatialPlanes G φ a (core v) T)),
      S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ a (core v) T → S.map 0 = v.map →
      ∀ bg : Point →ᵇ Jets,
      (∀ w ∈ Floer.closedStrip, bg w = mixedStageCompatibleCoreSpatialJetAt G a (core v) T w) →
      ∀ (W : Set Jets) (hW : IsOpen W)
        (hg : ContDiffOn ℝ ∞
          (mixedStageCompatibleCoreSpatialPrincipal G φ a (core v) (fam.data p₀).complexStructure)
          (W ×ˢ ball (0 : Fibre) S.radius))
        (hf : ContDiffOn ℝ ∞
          (mixedStageCompatibleCoreSpatialZerothResidual G φ a (core v) (fam.data p₀).complexStructure)
          (W ×ˢ ball (0 : Fibre) S.radius)),
        bg ∈ boundedCompositionDomain W →
        (S.spatialLinearization bg W hW _ _ hg hf).IsFredholm →
        ∀ dParam : Λ →L[ℝ] StripLp (E := Fibre) 4,
        (∀ q : Λ, dParam q =ᵐ[μ] fun w ↦
          Real.exp (δ * |w.1|) • roundGraphRelativeParameterValue S fam.data p₀ q w) →
        ∀ Vis : Set Point, IsOpen Vis → Vis.Nonempty →
        (∀ w ∈ Vis, w ∈ Floer.openStrip ∧
          (w.2, stripMap v.map w) ∈ chordFlowFreeTarget (mixedStageRoundData a) U ∧
          stripTimeDerivative (fam.data p₀) v.map w ≠ 0 ∧
          (𝓝 (w.2, stripMap v.map w)).comap (fun z ↦ (z.2, stripMap v.map z)) ≤ 𝓝 w) →
        Surjective ((S.spatialLinearization bg W hW _ _ hg hf).coprod dParam)

/-- **Package C'.** `StageRegularity.JointCentersExist` (`Interfaces.lean:396`) over `ActiveHeightFamily`, at one
stage `s` of **any** kind (the guard `HeightStage G s` is dropped; the Fredholm hypothesis is needed at `s` only). -/
def ActiveJointCentersExist : Prop :=
  ∀ a : D → Vec3, GenericHeightAxes G φ a → ∀ {U : Set Pt} (fam : ActiveHeightFamily a U),
    FrozenCollars G a U → ∀ δ : ℝ, 0 < δ → ∀ s : Finset E,
    (∀ (p : Λ) (i o : mixedStageChord G (fam.data p) s) (v : Strip (fam.data p) i o),
      MixedStageCompatibleCoreFredholmAt G φ a v δ) →
    ∀ p₀ : Λ, RequiredVisits G a U (fam.data p₀) s →
      ∀ (i o : mixedStageChord G (fam.data p₀) s) (v : Strip (fam.data p₀) i o), v.Nonstationary →
        Nonempty (ActiveJointCenter G φ a fam p₀ v δ)

/-- **Package R'.** `StageRegularity.ResidualRegular` (`Interfaces.lean:409`) over `ActiveHeightFamily`, at one
stage `s` of any kind (one chord stratum family of `residual_mixedStage_regularChordStratum`). -/
def ActiveResidualRegular : Prop :=
  ∀ a : D → Vec3, GenericHeightAxes G φ a → ∀ {U : Set Pt} (fam : ActiveHeightFamily a U),
    ∀ δ : ℝ, 0 < δ → ∀ s : Finset E,
    (∀ (p : Λ) (i o : mixedStageChord G (fam.data p) s),
      ∃ rate : ℝ, δ < rate ∧ AmbientEndJets G (fam.data p) s i o rate) →
    (∀ (p : Λ) (i o : mixedStageChord G (fam.data p) s) (v : Strip (fam.data p) i o),
      v.Nonstationary → Nonempty (ActiveJointCenter G φ a fam p v δ)) →
    ∀ᶠ p in residual Λ, StageRegularAt G φ fam p s δ

/-- **Package X (realized chart).** A regular witness gives `ActualStripStateRegular` with the vertex brane and the
stage brane: the chart is the witness's joint-centre chart re-sectioned at the parameter `p`
(`StripSectionChart.withRelativeSection_realized`), its derivative at the coordinate is that of the spatial section
of `p` (`MixedJointCenter.fderiv_fixedSpatial`, copied). No chart transfer is needed. -/
def ActiveRegularRealized : Prop :=
  ∀ (a : D → Vec3) {U : Set Pt} (fam : ActiveHeightFamily a U) (p : Λ) {A : StripData σ}
    {s : Finset E} {i o : mixedStageChord G A s} (u : Strip A i o) (δ : ℝ),
    ActiveStripRegular G φ a fam p u δ → ActualStripStateRegular B₀ (nativeStageBrane s) δ u

/-- **Package AR (round chord ends).** `HeightStagePerturbation.ends_round` (`StagePerturbation/Family.lean:142`) over
`ActiveHeightFamily`: with frozen collars every datum of the family is round on an open neighbourhood of every chord
graph of every stage. -/
def ActiveEndsRound : Prop :=
  ∀ (a : D → Vec3) {U : Set Pt} (fam : ActiveHeightFamily a U), FrozenCollars G a U →
    ∀ (p : Λ) (stage : Finset E), MixedStageCompatibleCoreRoundEnds G (fam.data p) stage

/-- **Package E' (end jets of a datum).** `SelectedEndJets.pairEndJets_of_heightStage` for an arbitrary datum with
the height Hamiltonian and round chord ends (not a member of the class), at **any** stage, from the admissibility
of `δ` for the chord pair. -/
def DatumEndJets : Prop :=
  ∀ a : D → Vec3, GenericHeightAxes G φ a → ∀ A : StripData σ,
    A.hamiltonian = (mixedStageRoundData a).hamiltonian →
    (∀ stage : Finset E, MixedStageCompatibleCoreRoundEnds G A stage) →
    ∀ (s : Finset E) (i o : mixedStageChord G A s) (δ : ℝ), 0 < δ →
      HeightChordPairAdmissible G φ A s i o δ → ∃ rate : ℝ, δ < rate ∧ AmbientEndJets G A s i o rate

/-- **Package W' (weight cap of a datum).** `SelectedWeight.heightWeightCap_exists` for arbitrary data with the
height Hamiltonian and round chord ends, at **any** stage: one cap from the axes alone. -/
def DatumWeightCap : Prop :=
  ∀ a : D → Vec3, GenericHeightAxes G φ a → ∃ ε > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < ε →
    ∀ A : StripData σ, A.hamiltonian = (mixedStageRoundData a).hamiltonian →
    (∀ stage : Finset E, MixedStageCompatibleCoreRoundEnds G A stage) →
    ∀ (s : Finset E) (i o : mixedStageChord G A s),
      HeightChordPairAdmissible G φ A s i o δ ∧
        ∀ u : Strip A i o, MixedStageCompatibleCoreFredholmAt G φ a u δ

/-! ## The end family at the false indices (manuscript structures) -/

section EndFamily

variable (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "hJ₀" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "P" => originalHeightData hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
local notation "IV" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

/-- **The weight at the false indices** (the shape of `StageWeight` for the end members, every stage): `δ > 0`,
admissible for every chord pair of every `Q.data p (s, false)` (`HeightChordPairAdmissible`: realized end gap,
invertible end models, member-uniform C¹ end decay above `δ`), and every strip has the realized Fredholm section of
the compatible-core theorem at `δ`. This is what `end-family-weight-cap` supplies at the retained `δ`. -/
def FalseEndWeight (a : D → Vec3) (U : Set Pt) (Q : EndFamily hJ₀ Up hUp a U) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ (p : Λ) (s : Finset E) (i o : mixedStageChord G (Q.data p (s, false)) s),
    HeightChordPairAdmissible G φ (Q.data p (s, false)) s i o δ ∧
      ∀ u : Strip (Q.data p (s, false)) i o, MixedStageCompatibleCoreFredholmAt G φ a u δ

/-- **Regularity of the false end `(s, false)` of the member `Q(p)`** at the weight `δ`: every nonstationary strip
of `Q.data p (s, false)` between end chords of the index (vertex brane to `range (nativeTraceEndStageParam … (s,
false))`) is regular in a realized chart with the vertex brane and the end stage brane (the conclusion shape of
`CylindricalRegularity.EndDataRegular`). -/
def FalseEndRegular (a : D → Vec3) (U : Set Pt) (Q : EndFamily hJ₀ Up hUp a U) (p : Λ) (s : Finset E)
    (δ : ℝ) : Prop :=
  ∀ (x y : EndChord G edge hR (Q.data p (s, false)) (s, false))
    (u : Strip (Q.data p (s, false)) x y), u.Nonstationary →
    ActualStripStateRegular B₀ (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (s, false)) δ u

/-- **The action `cylindrical-test-curves--false-end-residual-regularity`.** At a height `a` with the endpoint
nondegeneracy of the false seeds (the false part of the retained `hEnd`), for every collar `U` of the chord starts
of all end indices (`EndCollar`), every end family `Q` over `U` at the manuscript structures whose false members
have the visits of the escape collar (`EndVisits`), and every weight `δ` with `FalseEndWeight`: for every stage
`s` (including `∅` and the full stage), residually many parameters `p` make the false end `(s, false)` of `Q(p)`
regular at `δ` (`FalseEndRegular`). A new selection inside `Q`; no member of `mixed-regularity` is used. -/
def FalseEndResidualRegularity : Prop :=
  ∀ (a : D → Vec3)
    (_hEnd : ∀ s : Finset E,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel s) (P a (s, false))
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge (s, false)))
    (U : Set Pt), EndCollar G edge hJ₀ Up hUp hR a U →
    ∀ Q : EndFamily hJ₀ Up hUp a U,
      (∀ (p : Λ) (s : Finset E), EndVisits G edge hJ₀ Up hUp hR a U (Q.data p (s, false)) (s, false)) →
      ∀ δ : ℝ, FalseEndWeight G φ edge hR a U Q δ →
        ∀ s : Finset E, ∀ᶠ p in residual Λ, FalseEndRegular G φ edge hR a U Q p s δ

/-- **Package W (the false part of the weight cap).** At a height with the false endpoint nondegeneracy there is one
cap `ε > 0`, depending on the height alone, below which every weight is a `FalseEndWeight` of every end family over
every collar of the chord starts. To be composed by `min` into the cap of `end-family-weight-cap`. -/
def FalseEndWeightCap : Prop :=
  ∀ (a : D → Vec3)
    (_hEnd : ∀ s : Finset E,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel s) (P a (s, false))
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge (s, false))),
    ∃ ε > (0 : ℝ), ∀ (U : Set Pt), EndCollar G edge hJ₀ Up hUp hR a U →
      ∀ (Q : EndFamily hJ₀ Up hUp a U) (δ : ℝ), 0 < δ → δ < ε → FalseEndWeight G φ edge hR a U Q δ

/-- **Retained form.** At the retained height, collar and end family of `retainedEscapeCollar` (manuscript
structures): the retained data, a cap below which every weight is a false-end weight of the retained `Q`, and for
every such weight and every stage the residual regularity of the false ends of `Q`. -/
def RetainedFalseEndRegularity : Prop :=
  ∃ a : D → Vec3,
    (∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) (P a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)) ∧
    (∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i)) ∧
    ∃ N : Set Pt, N ∈ 𝓝ˢ (endChordStarts G edge hJ₀ Up hUp hR a) ∧
      ∃ U ⊆ N, EndCollar G edge hJ₀ Up hUp hR a U ∧ CollarEscapes G edge hJ₀ Up hUp hR a U ∧
        ∃ Q : EndFamily hJ₀ Up hUp a U, EndMembers G φ edge hJ₀ Up hUp hR a U Q ∧
          (∃ ε > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < ε → FalseEndWeight G φ edge hR a U Q δ) ∧
          ∀ δ : ℝ, FalseEndWeight G φ edge hR a U Q δ →
            ∀ s : Finset E, ∀ᶠ p in residual Λ, FalseEndRegular G φ edge hR a U Q p s δ

/-- **Package I (the false family).** For every end family over the manuscript structures and every stage `s`, the
literal family `p ↦ Q.data p (s, false)` is an `ActiveHeightFamily` (support, cutoff and radius of the index;
base coefficient `0` by `falseBaseCoefficientZero`; seed `mixedStageRoundData a` by `falseSeedRound`;
`active_support` from `cutoff_active` and `cutoff_support`). -/
def FalseFamilies : Prop :=
  ∀ (a : D → Vec3) (U : Set Pt) (Q : EndFamily hJ₀ Up hUp a U) (s : Finset E),
    ∃ fam : ActiveHeightFamily a U, ∀ p : Λ, fam.data p = Q.data p (s, false)

/-- **Package FC (frozen collars).** A collar of the chord starts of all end indices contains the chord starts of
the reference `mixedStageRoundData a` at every stage: the false seeds are that reference and the false end chords
are the stage chords (`range (nativeStageParam s) = edgeStage s`). -/
def FalseCollars : Prop :=
  ∀ (a : D → Vec3) (U : Set Pt), EndCollar G edge hJ₀ Up hUp hR a U → FrozenCollars G a U

/-- **Package FV (visits).** The end visits of a datum at a false index are the required visits of its stage
(`endFreeRegion a U = chordFlowFreeTarget (mixedStageRoundData a) U`, chord types transported). -/
def FalseVisits : Prop :=
  ∀ (a : D → Vec3) (U : Set Pt) (A : StripData σ) (s : Finset E),
    EndVisits G edge hJ₀ Up hUp hR a U A (s, false) → RequiredVisits G a U A s

/-- **Package T (transport to the end chords and the end brane).** Regularity of every nonstationary strip between
stage chords with the stage brane is regularity of every nonstationary strip between the end chords of `(s, false)`
with the end brane `nativeTraceEndStageBrane … (s, false)` (the same brane: `(s, false)` keeps `nativeStageParam s`). -/
def FalseChordTransport : Prop :=
  ∀ (A : StripData σ) (s : Finset E) (δ : ℝ),
    (∀ (i o : mixedStageChord G A s) (u : Strip A i o), u.Nonstationary →
      ActualStripStateRegular B₀ (nativeStageBrane s) δ u) →
    ∀ (x y : EndChord G edge hR A (s, false)) (u : Strip A x y), u.Nonstationary →
      ActualStripStateRegular B₀ (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (s, false)) δ u

end EndFamily

end JainFirst.Unconditional.CylindricalEndData.FalseEnd
