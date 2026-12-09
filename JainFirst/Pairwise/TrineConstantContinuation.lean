module

public import JainFirst.Pairwise.TrineConstantRegularity
public import JainFirst.Floer.ContinuationCore
import all JainFirst.Pairwise.TrineConstantSection
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! The exact index-zero constant-chord operator for fixed-local continuation data.

The continuation datum may depend on both length and time away from the tube.
On the tube its Hamiltonian vector field and complex structure are the prescribed ones.
The actual nonlinear geometric continuation residual is read by the same completed
section, so this is not an index assertion about an assumed model operator.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

/-- The expression in the actual native continuation equation. -/
def trineContinuationResidual (A : ContinuationData trineProductForm)
    (u : C(ChordInterval × ChordInterval, TrineProduct)) (w : Point) :
    TangentSpace I₃ (stripMap u w) :=
  mfderiv IP I₃ (stripMap u) w (1, 0) +
    A.complexStructure.tangentEndomorphism (w, stripMap u w)
      (continuationTimeDerivative A u w)

variable (other input : Bool) (ε δ : ℝ) (hδ : 0 ≤ δ)

local notation "T" => trineConstantSpatialStripTube other input δ hδ
local notation "c" => trineConstantSectionChart other input ε δ hδ
local notation "D" => trineConstantLinearization other input ε δ hδ
local notation "x" => globalArcChord other ε input

/-- Fixed-local continuation permits arbitrary length/time dependence outside
this tube. On the whole open tube it fixes the actual Hamiltonian vector field
and complex structure, which are the coefficients of the nonlinear equation. -/
def TrineConstantContinuationFixed (A : ContinuationData trineProductForm) : Prop :=
  (∀ (w : Point) (v : Fibre), v ∈ ball 0 (T).radius →
    trineProductForm.hamiltonianVectorField (fun p ↦ A.hamiltonian (w, p)) ((T).tube (w, v)) =
      trineProductForm.hamiltonianVectorField
        (fun p ↦ (globalData ε).hamiltonian (w.2, p)) ((T).tube (w, v))) ∧
  ∀ (w : Point) (v : Fibre), v ∈ ball 0 (T).radius →
    ∀ a : TangentSpace I₃ ((T).tube (w, v)),
      A.complexStructure.tangentEndomorphism (w, (T).tube (w, v)) a =
        (globalData ε).complexStructure.tangentEndomorphism (w.2, (T).tube (w, v)) a

/-- The ordinary prescribed datum is an actual member of the fixed-local
continuation class. Hence the class has no extra existence premise. -/
theorem trineConstantContinuationFixed_ofStripData :
    TrineConstantContinuationFixed other input ε δ hδ
      (ContinuationData.ofStripData (globalData ε)) := by
  constructor
  · intro w v hv
    rfl
  · intro w v hv a
    simp only [ContinuationData.ofStripData,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp,
      ContMDiffAlmostComplexStructureFamily.ofContMDiff,
      ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk]

/-- On every map in the completed chart region, fixed-local continuation has
literally the same geometric residual as the prescribed ordinary datum. -/
theorem trineConstantContinuationResidual_eq
    (A : ContinuationData trineProductForm)
    (hA : TrineConstantContinuationFixed other input ε δ hδ A)
    (b : StripW1p δ trineArcPlanes 4) (hb : b ∈ (T).region)
    (w : Point) (hw : w ∈ Floer.closedStrip) :
    trineContinuationResidual A ((T).map b) w =
      stripResidual (globalData ε) ((T).map b) w := by
  have hH : trineProductForm.hamiltonianVectorField (fun p ↦ A.hamiltonian (w, p))
      (stripMap ((T).map b) w) =
      trineProductForm.hamiltonianVectorField
        (fun p ↦ (globalData ε).hamiltonian (w.2, p)) (stripMap ((T).map b) w) := by
    rw [(T).stripMap_eq_tube hb hw]
    exact hA.1 w ((T).value b ⟨w, hw⟩) ((T).value_ball hb ⟨w, hw⟩)
  have hJ : ∀ a : TangentSpace I₃ (stripMap ((T).map b) w),
      A.complexStructure.tangentEndomorphism (w, stripMap ((T).map b) w) a =
        (globalData ε).complexStructure.tangentEndomorphism
          (w.2, stripMap ((T).map b) w) a := by
    rw [(T).stripMap_eq_tube hb hw]
    exact hA.2 w ((T).value b ⟨w, hw⟩) ((T).value_ball hb ⟨w, hw⟩)
  unfold trineContinuationResidual continuationTimeDerivative stripResidual stripTimeDerivative
  rw [hH, hJ]

/-- The genuine completed section reads the weighted residual for an actual
length-dependent continuation equation throughout its dense smooth core. -/
theorem trineConstantContinuationSection_core_residual
    (A : ContinuationData trineProductForm)
    (hA : TrineConstantContinuationFixed other input ε δ hδ A)
    (b : StripW1p δ trineArcPlanes 4) (hb : b ∈ (c).core) :
    (c).sectionMap b =ᵐ[μ] fun w ↦
      Real.exp (δ * |w.1|) • (T).frame b w (trineContinuationResidual A ((T).map b) w) := by
  have hopen : IsOpen (Floer.openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
  filter_upwards [trineConstantSectionChart_core_residual other input ε δ hδ b hb,
    ae_restrict_mem hopen.measurableSet] with w he hw
  rw [trineConstantContinuationResidual_eq other input ε δ hδ A hA b
    ((T).core_subset_region hb) w ⟨hw.1.le, hw.2.le⟩]
  exact he

/-- The stationary chord strip solves every fixed-local continuation equation,
with the actual finite-energy and end conditions. -/
def trineConstantContinuationStrip (A : ContinuationData trineProductForm)
    (hA : TrineConstantContinuationFixed other input ε δ hδ A) :
    ContinuationStrip A (fun _ ↦ globalTrine) (fun _ ↦ globalEquators) (x).val (x).val where
  map := (chordStationaryStrip (globalData ε) x).map
  atOutput := (chordStationaryStrip (globalData ε) x).atOutput
  atInput := (chordStationaryStrip (globalData ε) x).atInput
  atLower := (chordStationaryStrip (globalData ε) x).atLower
  atUpper := (chordStationaryStrip (globalData ε) x).atUpper
  smooth := (chordStationaryStrip (globalData ε) x).smooth
  equation w hw := by
    change trineContinuationResidual A _ w = 0
    rw [← trineConstantSpatialStripTube_map_zero other input δ hδ ε]
    rw [trineConstantContinuationResidual_eq other input ε δ hδ A hA 0
      (T).zero_mem_region w ⟨hw.1.le, hw.2.le⟩,
      trineConstantSpatialStripTube_map_zero other input δ hδ ε]
    exact (chordStationaryStrip (globalData ε) x).equation w hw
  finiteEnergy := by
    refine (integrableOn_zero : IntegrableOn (fun _ : Point ↦ (0 : ℝ)) openStrip).congr_fun
      (fun w hw ↦ ?_) (isOpen_Ioo.preimage continuous_snd).measurableSet
    symm
    have hds : mfderiv IP I₃
        (stripMap (chordStationaryStrip (globalData ε) x).map) w (1, 0) = 0 :=
      (chordStationaryMap_derivatives (globalData ε) x w hw).1
    change trineProductForm.eval₂ _ (mfderiv IP I₃
      (stripMap (chordStationaryStrip (globalData ε) x).map) w (1, 0)) _ = 0
    rw [hds]
    exact SmoothBundleForm.eval₂_zero_left _ _ _

/-- Every fixed-local continuation datum has the same actual native nonlinear
constant-chord section, bounded inverse and index zero. The weight threshold
is independent of the datum's arbitrary length/time dependence outside the tube. -/
theorem trineConstantContinuation_acceptance
    (hε : 0 < ε) (hπ : 2 * ε ≤ Real.pi) (hsmall : δ < ε)
    (A : ContinuationData trineProductForm)
    (hA : TrineConstantContinuationFixed other input ε δ hδ A) :
    (c).map 0 = (trineConstantContinuationStrip other input ε δ hδ A hA).map ∧
      (c).sectionMap 0 = 0 ∧ HasFDerivAt (c).sectionMap (D) 0 ∧
      (∀ b ∈ (c).core, (c).sectionMap b =ᵐ[μ] fun w ↦
        Real.exp (δ * |w.1|) • (T).frame b w (trineContinuationResidual A ((c).map b) w)) ∧
      (D).IsInvertible ∧ (D).IsFredholm ∧ Surjective (D) ∧ (D).index = 0 := by
  obtain ⟨hInv, hIndex⟩ := trineConstantLinearization_regular other input ε δ hδ hε hπ hsmall
  exact ⟨trineConstantSectionChart_map_zero other input ε δ hδ,
    trineConstantSectionChart_sectionMap_zero other input ε δ hδ,
    trineConstantSectionChart_hasFDerivAt_zero other input ε δ hδ,
    trineConstantContinuationSection_core_residual other input ε δ hδ A hA,
    hInv, hInv.isFredholm, hInv.bijective.surjective, hIndex⟩

end JainFirst.Pairwise.TrineAmbient
