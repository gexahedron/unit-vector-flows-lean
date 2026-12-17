module

public import JainFirst.Pairwise.NativeSelectedStageFixedIndexEnergyEuclidean
public import JainFirst.Pairwise.NativeSelectedStageEnergyDegree
public import JainFirst.Pairwise.MixedStageSelectedEnergyDegree
public import JainFirst.Pairwise.MixedStageRelativeClosedClassIndex
public import JainFirst.Unconditional.SelectedSection.ConsumerFit
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Pairwise.MixedStageRelativeCoreTransportCertificate
import all JainFirst.NativeInterface.V2.Application

/-!
# Equal retained native Fredholm index gives equal original physical energy

For every ordinary-stage member and every one of its retained stage weights,
the actual derivative of its already retained physical section has the native
relative index difference. The comparison uses the same section frames, moving
planes, weighted domains and round-model comparisons; it never chooses another
section or a smaller weight. The end inverse interval is extended around the
given weight, using the inverses already in `StageWeight`.

The actual determinant Maslov and original graph degrees then identify the
physical energy difference with pi times that same Fredholm index difference.
The full disjoint stage is vacuous because its original chord carrier is empty.
The protected base stage is outside this proper-stage statement.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold Metric Set TauCeti
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise

open Floer Floer.V4 Floer.V4.StripProductTransport NativeInterface.V2 Analysis Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal)
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Fibre" => Dt → EuclideanSpace ℝ (Fin 2)
local notation "σ" => sphereProductForm Dt
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic Dt)
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u
local notation "U" axes:max u:max => MixedStageCompatibleCoreMap.straightened
  (MixedStageCompatibleCoreMap.ofStrip G u) axes
local notation "TPlane" axes:max u:max T:max =>
  mixedStageCompatibleCoreSpatialPlanes G φ axes (core u) T

local instance nativeSelectedStageFixedIndexEnergyExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

private theorem nativeSelectedStage_heightStage_of_chord
    {axes : Dt → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (family : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ family δ) {stage : Finset E} (hs : stage ≠ ∅)
    (i : mixedStageChord G (family.data stage) stage) : HeightStage G stage := by
  refine ⟨hs, ?_⟩
  rintro ⟨rfl, hd⟩
  exact (@IsEmpty.false _ (hw.2.2 hd) i).elim

/-- The literal derivatives of the same retained sections have the actual
signed native determinant Maslov difference, on their unchanged weight-δ
domains. The frames used here are precisely their retained `.frame` fields. -/
theorem nativeSelectedStage_selectedSection_index_sub_eq_maslov
    {axes : Dt → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (family : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ family δ) {stage : Finset E} (hs : stage ≠ ∅)
    {i o : mixedStageChord G (family.data stage) stage} (u v : Strip (family.data stage) i o) :
    (selectedSection G φ family hw hs u).linearization.index -
        (selectedSection G φ family hw hs v).linearization.index =
      mixedStageClosedDeterminantMaslov G φ (mixedStageClosedStripDifference G u v) := by
  classical
  have hHeight := nativeSelectedStage_heightStage_of_chord G φ family hw hs i
  obtain ⟨edge, _hedge⟩ := Finset.nonempty_iff_ne_empty.mpr hs
  let : Nonempty E := ⟨edge⟩
  let : Nonempty Dt := inferInstance
  let A := family.data stage
  have hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian := family.height stage hHeight
  let C := selectedSection G φ family hw hs u
  let D := selectedSection G φ family hw hs v
  have hC : C.FredholmRound := selectedSection_fredholm G φ family hw hs u
  have hD : D.FredholmRound := selectedSection_fredholm G φ family hw hs v
  let aEnd (positive : Bool) := (if positive then i else o).val chordStart
  have hEnd (q : Strip A i o) (positive : Bool) (t : ChordInterval) :
      (U axes q) (if positive then chordFinish else chordStart, t) = aEnd positive := by
    rw [MixedStageCompatibleCoreMap.straightened_ofStrip_eq axes hH q]
    cases positive
    · exact chordFlowStraightenedMap_atOutput hω q t
    · exact chordFlowStraightenedMap_atInput hω q t
  have hT := C.frame.certifiedTails_of_constantEnds aEnd (hEnd u)
  have hS := D.frame.certifiedTails_of_constantEnds aEnd (hEnd v)
  obtain ⟨ε, hδε, κ, hκ, c, ψ, hModel⟩ :=
    exists_nativeSelectedStageFixedIndexEnergy_euclidean G φ family hw hHeight i o
  obtain ⟨n, e, hu, hn, he, heΩ, hΩ₀, hComp₀, hLag₀, hQLag₀, hProj₀, _, _, hC₀⟩ :=
    hModel u C.frame hT
  obtain ⟨k, f, hv, hk, hf, hfΩ, hΩ₁, hComp₁, hLag₁, hQLag₁, hProj₁, hTrans, hInv, hC₁⟩ :=
    hModel v D.frame hS
  have hkn : k = n := by omega
  subst k
  let Je := stripEuclideanPrincipal (n + 1)
  have he' (x : Fibre) : e (modelStructure (u := U axes u) x) = Je (e x) :=
    (he x).trans (AlmostComplexStructure.ofComplexModule_apply _).symm
  have hf' (x : Fibre) : f (modelStructure (u := U axes v) x) = Je (f x) :=
    (hf x).trans (AlmostComplexStructure.ofComplexModule_apply _).symm
  have hs₀ := stripConstantPrincipal_properties_of_constantFibreEquiv e
    (modelStructure (u := U axes u)) Je he' δ (TPlane axes u C.frame) 4
  have hs₁ := stripConstantPrincipal_properties_of_constantFibreEquiv f
    (modelStructure (u := U axes v)) Je hf' δ (TPlane axes v D.frame) 4
  let P₀ := fun b s ↦ ((TPlane axes u C.frame) b s).map e.toLinearMap
  let P₁ := fun b s ↦ ((TPlane axes v D.frame) b s).map f.toLinearMap
  let Q₀ := fun d b ↦ ((c d).planes b 0).map
    (mixedStageRelativeEndpointModel G axes u C.frame e d (ψ d) (hu d)).toLinearMap
  let Q₁ := fun d b ↦ ((c d).planes b 0).map
    (mixedStageRelativeEndpointModel G axes v D.frame f d (ψ d) (hv d)).toLinearMap
  let Ω₀ := (modelSymplecticForm (U axes u)).transport e.toLinearEquiv
  let Ω₁ := (modelSymplecticForm (U axes v)).transport f.toLinearEquiv
  have hF₀ := hC.2.2
  have hF₁ := hD.2.2
  have hJu := mixedStageCompatibleCoreSpatialReferenceComplex_matrix G axes (core u)
  have hJv := mixedStageCompatibleCoreSpatialReferenceComplex_matrix G axes (core v)
  change (stripConstantPrincipal
    (mixedStageCompatibleCoreSpatialReferenceComplex G axes (core u)).toLinearMap.toContinuousLinearMap
    δ (TPlane axes u C.frame) 4).IsFredholm at hF₀
  change (stripConstantPrincipal
    (mixedStageCompatibleCoreSpatialReferenceComplex G axes (core v)).toLinearMap.toContinuousLinearMap
    δ (TPlane axes v D.frame) 4).IsFredholm at hF₁
  rw [hJu] at hF₀
  rw [hJv] at hF₁
  have M₀ : StripEuclideanEndModel Ω₀ δ P₀ Q₀ :=
    ⟨hLag₀, hProj₀, κ, hκ, hC₀, hs₀.1.mp hF₀⟩
  have M₁ : StripEuclideanEndModel Ω₁ δ P₁ Q₁ :=
    ⟨hLag₁, hProj₁, κ, hκ, hC₁, hs₁.1.mp hF₁⟩
  let raw (d b : Bool) := (c d).planes b 0
  have hSign := mixedStageRelativeEuclidean_index_eq_native G φ axes u v C.frame D.frame
    e f he hf heΩ hfΩ hH hT hS ψ hu hv raw Ω₀ Ω₁ hΩ₀ hΩ₁ hComp₀ hComp₁ hw.1.le hδε
    M₀ M₁ hQLag₀ hQLag₁ hTrans hInv
  have hRoundSign : C.roundModel.index - D.roundModel.index =
      mixedStageClosedDeterminantMaslov G φ (mixedStageClosedStripDifference G u v) := by
    dsimp only [CompletedPhysicalSection.roundModel]
    rw [hJu, hJv]
    exact (congrArg₂ (fun x y : ℤ ↦ x - y) hs₀.2.1.symm hs₁.2.1.symm).trans hSign
  exact (congrArg₂ (fun x y : ℤ ↦ x - y) hC.2.1 hD.2.1).trans hRoundSign

/-- Original physical energy difference is pi times the Fredholm index
difference of the unchanged retained section linearizations. -/
theorem nativeSelectedStage_energy_sub_eq_pi_mul_selectedSection_index_sub
    {axes : Dt → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (family : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ family δ) {stage : Finset E} (hs : stage ≠ ∅)
    {i o : mixedStageChord G (family.data stage) stage} (u v : Strip (family.data stage) i o) :
    u.energy - v.energy = Real.pi *
      (((selectedSection G φ family hw hs u).linearization.index -
        (selectedSection G φ family hw hs v).linearization.index : ℤ) : ℝ) := by
  have hHeight := nativeSelectedStage_heightStage_of_chord G φ family hw hs i
  have hnd := genericHeightAxes_nondegenerate G φ family.axes_generic
  have hEnergy := GraphCoefficients.SelectedEnergyDegree.mixedStage_energy_sub_eq_two_pi_mul_graphDegree
    G φ (mixedStageCompatibleCore_nondegenerate G φ axes (family.height stage hHeight) stage
      (hnd stage)) u v
  have hDegree := (nativeSelectedStage_selectedSection_index_sub_eq_maslov G φ family hw hs u v).trans
    (nativeSelectedStage_closedMaslov_eq_two_sum_graphDegree G φ u v)
  have hCast :
      (((selectedSection G φ family hw hs u).linearization.index -
        (selectedSection G φ family hw hs v).linearization.index : ℤ) : ℝ) =
      2 * ((∑ e : E, GraphCoefficients.polygonDegrees G φ
        (mixedStagePairClassMap G stage (u.polygonClass - v.polygonClass)) e : ℤ) : ℝ) := by
    exact_mod_cast hDegree
  rw [hEnergy, hCast]
  ring

/-- Two same-ended original strips with equal actual retained Fredholm
indices have equal original physical energies, at the same retained weight. -/
theorem nativeSelectedStage_fixedIndex_energy_eq
    {axes : Dt → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (family : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ family δ) {stage : Finset E} (hs : stage ≠ ∅)
    {i o : mixedStageChord G (family.data stage) stage} (u v : Strip (family.data stage) i o)
    (hIndex : (selectedSection G φ family hw hs u).linearization.index =
      (selectedSection G φ family hw hs v).linearization.index) : u.energy = v.energy := by
  have h := nativeSelectedStage_energy_sub_eq_pi_mul_selectedSection_index_sub G φ family hw hs u v
  rw [hIndex, sub_self, Int.cast_zero, mul_zero] at h
  exact sub_eq_zero.mp h

/-- The same conclusion for the derivative of the retained nonlinear chart
itself. Its index is identified by its actual `HasFDerivAt` witness, without
choosing another chart or assuming chart-index invariance. -/
theorem nativeSelectedStage_chart_fixedIndex_energy_eq
    {axes : Dt → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (family : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ family δ) {stage : Finset E} (hs : stage ≠ ∅)
    {i o : mixedStageChord G (family.data stage) stage} (u v : Strip (family.data stage) i o)
    (hIndex : (fderiv ℝ (selectedSection G φ family hw hs u).chart.sectionMap 0).index =
      (fderiv ℝ (selectedSection G φ family hw hs v).chart.sectionMap 0).index) : u.energy = v.energy := by
  apply nativeSelectedStage_fixedIndex_energy_eq G φ family hw hs u v
  have hDu : fderiv ℝ (selectedSection G φ family hw hs u).chart.sectionMap 0 =
      (selectedSection G φ family hw hs u).linearization :=
    (selectedSection G φ family hw hs u).hasFDerivAt.fderiv
  have hDv : fderiv ℝ (selectedSection G φ family hw hs v).chart.sectionMap 0 =
      (selectedSection G φ family hw hs v).linearization :=
    (selectedSection G φ family hw hs v).hasFDerivAt.fderiv
  rw [hDu, hDv] at hIndex
  exact hIndex

end JainFirst.Pairwise
