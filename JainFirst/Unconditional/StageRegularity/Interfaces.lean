module

public import JainFirst.Unconditional.SelectedSection.Main
public import JainFirst.Unconditional.StagePerturbation.Interfaces
public import JainFirst.Unconditional.SelectedEndJets.Interfaces
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeJointSection
public import JainFirst.Native.StripAnalysis.AmbientWeightedTopology

/-!
# Selected member with onto stage derivatives: statements (no proofs)

Blueprint action `mixed-regularity` ("Select a member with onto stage derivatives"): there is a
member `P` of the class `OrdinaryStageFamily G φ a F aL` of node `ordinary-stage-data` such that
every relevant all-index ordinary strip of `P` has surjective actual state derivative.

## The action (`MixedRegularity`)

* Order of choices: generic axes `a` → cap `ε(a)` (`HeightWeightCap`) → local selector at the cap
  (weight `δ < ε(a)`, packet `F`, `aL`) → collar `U` and family `fam` (from `a` alone, action
  `mixed-regularity--admissible-perturbation-region`) → regular parameter `p` (depends on `δ`) →
  member `P = perturbedMember P₀ fam hU p`. `MixedRegularity` is stated for **every** weight `δ`
  that is a weight of every member (`∀ P, StageWeight G φ P δ`, the conclusion of
  `SelectedWeightOrder`), so it holds at the retained weight; `MixedRegularityOrder` composes it
  with the selector order.
* "Surjective actual state derivative" is `Surjective (selectedSection G φ P hw hs u).linearization`
  for the retained section `Cᵤ` of node `mixed-regularity--selected-physical-section`, never a
  re-extracted witness (finding M2 of the section referee).
* Strips: `MixedRegularity` treats every nonstationary strip, no index restriction, between any
  two chords of every stage `s ≠ ∅` (the full stage with disjoint final supports has no chords,
  `StageWeight`). Stationary strips are regular for every member (`StationaryRetainedRegular`,
  proved in `Stationary/Main.lean`); the action for every strip is `MixedRegularityAll`
  (`Main/AllStrips.lean`), and its residual form with the explicit member is in
  `Main/ResidualMember.lean`.
* Base stage `∅`: no clause. `selectedSection` does not exist there; the base stage is fixed by the
  class and is the same for every member. When the selector hypothesis `R` of the order forms is
  instantiated with the local selector, its conclusion at the same `δ` is carried along (that
  instantiation is not compiled here). Native product regularity of `P(∅)` is recorded as
  `BaseStageNativeRegular`: not provable from the proved inputs, not part of this action, and
  owned by the separate blueprint action `mixed-regularity--base-stage`.

## Packages (see `research/agents/mixed_regularity/survey/PLAN.md`)

* `MixedJointCenter`, `MixedStripRegular`, `RegularAt`: the mixed-stage analogues of
  `RoundGraphRelativeJointCenter` and `RoundGraphRelativeStripRegular`
  (`Floer/V4/PairExistence/RoundGraphRelativeJointCenter.lean`, `…ChordStratum.lean`).
* `JointSectionExists` (template `RoundGraphRelativeJointSection.lean`), `UniversalAtVisit`
  (template `RoundGraphRelativeUniversalAtCenter.lean`), `FrameConjugacy` (template
  `RoundGraphRelativeCenteredRegularity.lean` and `…FrameMaps.lean`, upgraded to an isomorphism),
  `WeightedReadout` (template `RoundGraphWeightedReadout.lean`), `JointCentersExist` (template
  `RoundGraphRelativeJointCenterExistence.lean`), `ResidualRegular` (templates
  `RoundGraphRelativeChordStratum.lean`, `RoundGraphRelativeResidual.lean`).

Every `def … : Prop` is a statement. The assembly `MixedRegularity` from the package statements is
compiled in `Assembly.lean`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StagePerturbation
open JainFirst.Unconditional.SelectedEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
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
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## The action -/

/-- Regularity of the retained sections of the member `P` at the weight `δ`: for every stage
`s ≠ ∅`, every chord pair and every **nonstationary** strip `u` of `P(s)` (no index restriction),
the linearization of the retained completed physical section `Cᵤ = selectedSection G φ P hw hs u`
is onto its target `L⁴`. -/
def RetainedRegular {a : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) : Prop :=
  ∀ (s : Finset E) (hs : s ≠ ∅) (i o : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) i o), u.Nonstationary →
      Surjective (selectedSection G φ P hw hs u).linearization

/-- **Action `mixed-regularity`.** For generic axes `a`, every local packet `(F, aL)`, every weight
`δ` that is a weight of every member of `𝒫(a, F, aL)` (the conclusion of `SelectedWeightOrder`,
in particular the retained weight) and every member `P₀` (supplying the base stage, which the class
fixes, and the full stage), there is a member `P` of the same class, equal to `P₀` at the stages
that are not height stages, whose retained sections are regular at `δ` (`RetainedRegular`). The
member is chosen after `δ`. -/
def MixedRegularity : Prop :=
  ∀ a : D → Vec3, GenericHeightAxes G φ a →
    ∀ {εL : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters)
      (δ : ℝ), (∀ P : OrdinaryStageFamily G φ a F aL, StageWeight G φ P δ) →
      ∀ P₀ : OrdinaryStageFamily G φ a F aL,
        ∃ P : OrdinaryStageFamily G φ a F aL,
          (∀ s : Finset E, ¬ HeightStage G s → P.data s = P₀.data s) ∧
          ∀ hw : StageWeight G φ P δ, RetainedRegular G φ P hw

/-- The action in the order of choices of `SelectedWeightOrder`: axes → cap → local selection at
the cap (weight `δ < ε`, packet `F`, `aL`, the selector's whole conclusion `R`, which carries the
base stage's per-factor regularity at the same `δ`) → every member has weight `δ` → for every
member `P₀` a regular member `P` agreeing with `P₀` off the height stages. -/
def MixedRegularityOrder : Prop :=
  ∀ a : D → Vec3, GenericHeightAxes G φ a → ∃ ε : ℝ, HeightWeightCap G φ a ε ∧
    ∀ {εL : ℝ} (R : ℝ → ℝ → TrineAmbient.TrineKleinHilbertHeightFamily εL →
        HilbertParameters → Prop),
      (∀ β : ℝ, 0 < β → ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
        ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters),
          R rate δ F aL) →
      ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < ε ∧
        ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters),
          R rate δ F aL ∧ (∀ P : OrdinaryStageFamily G φ a F aL, StageWeight G φ P δ) ∧
          ∀ P₀ : OrdinaryStageFamily G φ a F aL,
            ∃ P : OrdinaryStageFamily G φ a F aL,
              (∀ s : Finset E, ¬ HeightStage G s → P.data s = P₀.data s) ∧
              ∀ hw : StageWeight G φ P δ, RetainedRegular G φ P hw

/-! ## Recorded, not part of the action -/

/-- **Stationary clause of the action** (proved as `stationaryRetainedRegular` in
`Stationary/Main.lean` and combined with `MixedRegularity` in `Main/AllStrips.lean`). The retained
section of every *stationary* strip of every stage `s ≠ ∅` of every member is regular. It is member
independent (the structure is round near the chord graphs). The existing
`exists_mixedStageStationaryRegularity` proves invertibility in a different (chord-flow) chart of
the reference datum, not for `Cᵤ`. -/
def StationaryRetainedRegular : Prop :=
  ∀ (a : D → Vec3) {εL : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
    (aL : HilbertParameters) (P : OrdinaryStageFamily G φ a F aL) (δ : ℝ)
    (hw : StageWeight G φ P δ) (s : Finset E) (hs : s ≠ ∅) (i o : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) i o), ¬ u.Nonstationary →
      Surjective (selectedSection G φ P hw hs u).linearization

/-- **Not part of the action; not provable from the proved inputs.** Native regularity of the base
stage `P(∅)` (the vertex product of the local datum) at the weight `δ`, in the shape of the
stationary-free part of `PairRegularityAcceptance`: every nonstationary strip of `P(∅)` is the
centre of a realized native section chart with onto derivative. It would need product
nondegeneracy, a product end gap above `δ` (`BaseStageNativeAdmissible`, unproved), a product
section and the product transfer of the local regularity. It is owned by the separate blueprint
action `mixed-regularity--base-stage` (where `P(∅)` is a continuation endpoint). -/
def BaseStageNativeRegular (a : D → Vec3) {εL : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters) (δ : ℝ) :
    Prop :=
  ∀ (P : OrdinaryStageFamily G φ a F aL) (i o : mixedStageChord G (P.data ∅) ∅)
    (u : Strip (P.data ∅) i o), u.Nonstationary →
      ∃ c : StripSectionChart (I := Iₛ) (M := Pt) (P.data ∅) i o 4 δ,
        c.SectionRealized (P.data ∅) i o B₀ (nativeStageBrane ∅) ∧
        ∃ b ∈ c.core, c.map b = u.map ∧ c.sectionMap b = 0 ∧
          Surjective (fderiv ℝ c.sectionMap b)

/-! ## Mixed-stage joint centres and regular witnesses -/

/-- The mixed-stage analogue of `RoundGraphRelativeJointCenter`: at a strip `v` of the family datum
`fam.data p₀` of a stage `s`, an actual centred spatial tube `Tᵥ` on the moving trace planes of a
rotation transport of the straightened compatible core, the true jet background, an open feature
domain on which the coefficient maps of **every** parameter are smooth, the realized section
chart at `p₀`, and the joint section `equation` in state and parameter: smooth on
`region × Λ`, equal on the dense core to the weighted original residual of `fam.data p` for every
parameter `p`, zero at `(0, p₀)`, with Fredholm state partial derivative and onto full derivative at
`(0, p₀)`. -/
structure MixedJointCenter (a : D → Vec3) {U : Set Pt} (fam : HeightStagePerturbation a U)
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

/-- The mixed-stage analogue of `RoundGraphRelativeStripRegular`, for a strip `u` of any datum `A`
equal to the family datum `fam.data p` (so that it applies to the data of family members without
casts): a joint centre at a reference strip of the same stage with the same chord maps, an
off-centre state of its smooth core representing `u`, where the joint section at the parameter `p`
vanishes and the state derivative of the parameter-`p` section is onto. -/
structure MixedStripRegular (a : D → Vec3) {U : Set Pt} (fam : HeightStagePerturbation a U)
    (p : Λ) {A : StripData σ} {s : Finset E} {i o : mixedStageChord G A s} (u : Strip A i o)
    (δ : ℝ) where
  data_eq : A = fam.data p
  referenceParameter : Λ
  referenceInput : mixedStageChord G (fam.data referenceParameter) s
  referenceOutput : mixedStageChord G (fam.data referenceParameter) s
  input_map : referenceInput.val = i.val
  output_map : referenceOutput.val = o.val
  reference : Strip (fam.data referenceParameter) referenceInput referenceOutput
  chart : MixedJointCenter G φ a fam referenceParameter reference δ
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

/-- Every nonstationary strip of every height stage of the family datum at `p` (read through any
datum equal to `fam.data p`) has a regular witness at the weight `δ`. -/
def RegularAt {a : D → Vec3} {U : Set Pt} (fam : HeightStagePerturbation a U) (p : Λ) (δ : ℝ) :
    Prop :=
  ∀ s : Finset E, HeightStage G s → ∀ A : StripData σ, A = fam.data p →
    ∀ (i o : mixedStageChord G A s) (u : Strip A i o), u.Nonstationary →
      Nonempty (MixedStripRegular G φ a fam p u δ)

/-! ## Package statements -/

/-- **Package J (joint section).** Mixed analogue of
`exists_roundGraph_relativeJointSection_of_jetBackground`: from a jet background with compact
range at a strip `v` of the family datum `fam.data p₀`, an actual centred tube, an open feature
domain on which the coefficient maps of every parameter are smooth, the realized chart at `p₀`, and
the joint section `C` in state and parameter, with its state derivative at the centre the
spatial linearization and its parameter derivative the weighted parameter value of the tube. -/
def JointSectionExists : Prop :=
  ∀ (a : D → Vec3) {U : Set Pt} (fam : HeightStagePerturbation a U), FrozenCollars G a U →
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

/-- **Package U (universal surjectivity at a visit).** Mixed analogue of
`surjective_roundGraphRelativeJoint_partials`: at a strip `v` of `fam.data p₀` with a Fredholm
state linearization in a centred tube and a parameter derivative given by the weighted parameter
value, an open nonempty set of visits (open strip, free target, nonzero Hamiltonian-adjusted
time derivative, time–target injectivity) makes the combined derivative onto. -/
def UniversalAtVisit : Prop :=
  ∀ (a : D → Vec3) {U : Set Pt} (fam : HeightStagePerturbation a U), FrozenCollars G a U →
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

/-- **Package T (frame conjugacy, the identification with `Cᵤ`).** Mixed analogue of
`RoundGraphRelativeStripRegular.centered_derivative_onto` with `…exists_frameMaps`, upgraded to an
isomorphism. For a datum `A` with the height Hamiltonian, a tube `S₀` on the moving planes of any
compatible core `m₀` of the same stage (canonical compact tube, true jet background, coefficient
domain and smoothness for the coefficients of `A`) and a state `b` of its smooth core representing
the strip `u` of `A`, the derivative at `b` of the `A`-section in `S₀` and the linearization of
**any** completed physical section `C` of `u` are conjugate by continuous linear isomorphisms of
the weighted domains and of `L⁴`. With `b = 0` and `m₀ = core u` it compares two centred charts. -/
def FrameConjugacy : Prop :=
  ∀ (a : D → Vec3) (A : StripData σ), A.hamiltonian = (mixedStageRoundData a).hamiltonian →
    ∀ {s : Finset E} (m₀ : MixedStageCompatibleCoreMap G s) {i o : mixedStageChord G A s}
      (u : Strip A i o) {δ : ℝ}, 0 < δ →
    ∀ (T₀ : StripProductTransport (m₀.straightened a)) (bg₀ : Point →ᵇ Jets),
      (∀ w ∈ Floer.closedStrip, bg₀ w = mixedStageCompatibleCoreSpatialJetAt G a m₀ T₀ w) →
    ∀ S₀ : SpatialStripTube Iₛ (M := Pt) δ (mixedStageCompatibleCoreSpatialPlanes G φ a m₀ T₀),
      S₀.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ a m₀ T₀ →
    ∀ (W₀ : Set Jets) (hW₀ : IsOpen W₀),
      W₀ ×ˢ ball (0 : Fibre) S₀.radius ⊆
        roundGraphSpatialPrimary ⁻¹' mixedStageCompatibleCoreSpatialCoefficientDomain G φ a m₀ →
    ∀ (hg₀ : ContDiffOn ℝ ∞ (mixedStageCompatibleCoreSpatialPrincipal G φ a m₀ A.complexStructure)
        (W₀ ×ˢ ball (0 : Fibre) S₀.radius))
      (hf₀ : ContDiffOn ℝ ∞ (mixedStageCompatibleCoreSpatialZerothResidual G φ a m₀ A.complexStructure)
        (W₀ ×ˢ ball (0 : Fibre) S₀.radius)),
      bg₀ ∈ boundedCompositionDomain W₀ →
    ∀ b ∈ S₀.core, S₀.map b = u.map →
    ∀ C : CompletedPhysicalSection G φ a u δ,
      ∃ (e : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ a m₀ T₀) 4 ≃L[ℝ]
          StripW1p δ C.planes 4)
        (t : StripLp (E := Fibre) 4 ≃L[ℝ] StripLp (E := Fibre) 4),
        C.linearization.comp e.toContinuousLinearMap =
          t.toContinuousLinearMap.comp (fderiv ℝ (S₀.spatialSection bg₀ W₀ hW₀ _ _ hg₀ hf₀) b)

/-- **Package W (weighted readout).** Mixed analogue of `exists_roundGraphSpatial_weightedReadout`:
compatible cores whose weighted ambient jets (against one `C¹` reference) are continuous at `z₀` are
read, near `z₀`, as states of the smooth core of a centred tube at `maps z₀`, continuously at `z₀`
and with the literal maps. -/
def WeightedReadout : Prop :=
  ∀ (a : D → Vec3) {Z : Type} [TopologicalSpace Z] {s : Finset E}
    (maps : Z → MixedStageCompatibleCoreMap G s) (z₀ : Z)
    (T : StripProductTransport ((maps z₀).straightened a)) {δ : ℝ}, 0 ≤ δ →
    ∀ S : SpatialStripTube Iₛ (M := Pt) δ (mixedStageCompatibleCoreSpatialPlanes G φ a (maps z₀) T),
      S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ a (maps z₀) T →
    ∀ bg : Point →ᵇ Jets,
      (∀ w ∈ Floer.closedStrip, bg w = mixedStageCompatibleCoreSpatialJetAt G a (maps z₀) T w) →
    ∀ ref : Point → (D → Vec3), ContDiffOn ℝ 1 ref Floer.closedStrip →
    ∀ hMem : ∀ z, MemLp (ambientStripJet (sphereProductInclusion D) ref δ (maps z).map) 4 μ,
      ContinuousAt (fun z ↦ (hMem z).toLp
        (ambientStripJet (sphereProductInclusion D) ref δ (maps z).map)) z₀ →
      ∃ read : Z → StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ a (maps z₀) T) 4,
        read z₀ = 0 ∧ ContinuousAt read z₀ ∧
          ∀ᶠ z in 𝓝 z₀, read z ∈ S.core ∧ S.map (read z) = (maps z).map

/-- **Package C (joint centres).** Mixed analogue of `exists_roundGraphRelativeJointCenters`, at a
weight `δ` at which every strip of every height stage of every family datum has the realized
Fredholm section of the compatible-core theorem (supplied by `StageWeight` of the members): every
nonstationary strip of a height stage of `fam.data p₀` whose stage has the required visits is the
centre of a mixed joint centre. -/
def JointCentersExist : Prop :=
  ∀ a : D → Vec3, GenericHeightAxes G φ a → ∀ {U : Set Pt} (fam : HeightStagePerturbation a U),
    FrozenCollars G a U → ∀ δ : ℝ, 0 < δ →
    (∀ (p : Λ) (s : Finset E), HeightStage G s → ∀ (i o : mixedStageChord G (fam.data p) s)
      (v : Strip (fam.data p) i o), MixedStageCompatibleCoreFredholmAt G φ a v δ) →
    ∀ (p₀ : Λ) (s : Finset E), HeightStage G s → RequiredVisits G a U (fam.data p₀) s →
      ∀ (i o : mixedStageChord G (fam.data p₀) s) (v : Strip (fam.data p₀) i o), v.Nonstationary →
        Nonempty (MixedJointCenter G φ a fam p₀ v δ)

/-- **Package R (residual selection).** Mixed analogue of `residual_roundGraphRelative_regularPairs`:
given end jets above `δ` toward the original chords for every chord pair of every height stage of
every family datum, and joint centres at every nonstationary strip, a residual set of parameters
`p` has regular witnesses for every nonstationary strip of every height stage (`RegularAt`). -/
def ResidualRegular : Prop :=
  ∀ a : D → Vec3, GenericHeightAxes G φ a → ∀ {U : Set Pt} (fam : HeightStagePerturbation a U),
    FrozenCollars G a U → ∀ δ : ℝ, 0 < δ →
    (∀ (p : Λ) (s : Finset E), HeightStage G s → ∀ i o : mixedStageChord G (fam.data p) s,
      ∃ rate : ℝ, δ < rate ∧ AmbientEndJets G (fam.data p) s i o rate) →
    (∀ (p : Λ) (s : Finset E), HeightStage G s → ∀ (i o : mixedStageChord G (fam.data p) s)
      (v : Strip (fam.data p) i o), v.Nonstationary →
        Nonempty (MixedJointCenter G φ a fam p v δ)) →
    ∀ᶠ p in residual Λ, RegularAt G φ fam p δ

end JainFirst.Unconditional.StageRegularity
