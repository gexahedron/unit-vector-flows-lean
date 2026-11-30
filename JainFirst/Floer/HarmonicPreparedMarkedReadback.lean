module

public import JainFirst.Floer.HarmonicPreparedFloerGeometry
public import JainFirst.Floer.AffineHarmonicNormalization
public import JainFirst.Floer.AffineMarkedHamiltonianProfiles
public import JainFirst.Floer.AffineStructurePlateaus
import all JainFirst.Floer.AffinePreparedHamiltonians
import all JainFirst.Floer.AffinePreparedPairStructures
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.AffineNeckHamiltonian
import all JainFirst.Floer.HarmonicPreparedFloerGeometry
import all JainFirst.Floer.PolygonDataTransport
import all JainFirst.Floer.StablePerturbationDescent
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.NativeInterface.V2.StableNormalization

/-! Marked descent reads back exactly as the harmonic prepared fields on the original representative. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  {n : ℕ} (d : PolygonDomain n) (hn : 2 ≤ n)

local notation "D" => Subtype.val (stableNormalizedDomain hn d)
local notation "f" => stableNormalizer hn d
local notation "R" => harmonicAffineEndRadii d hn
local notation "S" => harmonicAffineEndRadii D hn
local notation "A" => stableNormalizationAffine d hn

/-- The complex argument of the cutoff is unchanged under normalization,
so the exact weight law is independent of the chosen smooth bump base. -/
theorem stableNormalizer_harmonicCap_eq (i : Fin n) {z : ℂ} (hz : z ∈ d.surface) :
    (S).cap i ((f).toFun z) = (R).cap i z := by
  have hRadius : (S).input i = (A).scale * (R).input i := by
    simpa only [Equiv.refl_apply] using harmonicAffineEndRadii_input_of_affine_equiv d D hn hn
      (Equiv.refl _) (A).scale_pos (stableNormalizationAffine_finiteCoordinate d hn) i
  have hVector := stableNormalizer_markedDisplacement_vector d hn i hz
  unfold AffineEndRadii.cap
  rw [hRadius,hVector]
  change AffineEndRadii.capBump (((A).scale * (R).input i)⁻¹ •
    ((A).scale • (outputHalfPlaneCoordinate d z - (finiteCoordinate d i : ℂ)))) = _
  have hScale : ((A).scale * (R).input i)⁻¹ * (A).scale = ((R).input i)⁻¹ := by
    field_simp [(A).scale_pos.ne',((R).input_pos i).ne']
  rw [smul_smul,hScale]

private theorem stableNormalizer_neckTime_eq (i : Fin n) {z : ℂ} (hz : z ∈ d.surface) :
    affineNeckTime D i ((f).toFun z) = affineNeckTime d i z := by
  apply UnaryStrip.unaryTime_automorphism (affineNeckDomain d i) (affineNeckDomain D i) (f)
    ?_ (surface_subset_affineNeck d i hz)
  intro j
  fin_cases j
  · change (f).toFun ((affineNeckDomain d i).puncture 0) = (affineNeckDomain D i).puncture 0
    rw [affineNeckDomain_output,affineNeckDomain_output]
    exact stableNormalizer_puncture hn d 0
  · change (f).toFun ((affineNeckDomain d i).puncture 1) = (affineNeckDomain D i).puncture 1
    rw [affineNeckDomain_input,affineNeckDomain_input]
    exact stableNormalizer_puncture hn d i.succ

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
theorem stableNormalizer_preparedForm_pullback (P : Fin (n + 1) → StripData form)
    {z : ℂ} (hz : z ∈ d.surface) (x : M) :
    ((S).preparedForm P ((f).toFun z) x).comp (fderivWithin ℝ (f).toFun closedDisc z) =
      (R).preparedForm P z x := by
  ext w
  let df := fderivWithin ℝ (f).toFun closedDisc z w
  have hCov (Q : StripData form) (i : Fin n) :
      affineNeckCovector Q.hamiltonian D i ((f).toFun z) x df =
        affineNeckCovector Q.hamiltonian d i z x w :=
    congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L w)
      (affineNeckCovector_pullback_of_marked Q.hamiltonian d D i i (f) (stableNormalizer_puncture hn d 0)
        (stableNormalizer_puncture hn d i.succ) hz x)
  change (S).preparedForm P ((f).toFun z) x df = (R).preparedForm P z x w
  simp only [AffineEndRadii.preparedForm, add_apply, sum_apply, sub_apply, smul_apply,
    stableNormalizer_harmonicCap_eq d hn _ hz, hCov]

set_option maxHeartbeats 800000 in
theorem stableNormalizer_preparedStructure_eq (P : Fin (n + 1) → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    {z : ℂ} (hz : z ∈ d.surface) :
    (S).preparedStructure P hJ ((f).toFun z) = (R).preparedStructure P hJ z := by
  have hW (i : Fin (n + 1)) : (S).structureWeight i ((f).toFun z) = (R).structureWeight i z := by
    cases i using Fin.cases
    all_goals simp only [AffineEndRadii.structureWeight, Fin.cases_zero, Fin.cases_succ,
      stableNormalizer_harmonicCap_eq d hn _ hz]
  have hP (i : Fin (n + 1)) :
      AffineEndRadii.pairAt (d := D) (hn := (by decide : (1 : ℕ) ≤ 2).trans hn) P i ((f).toFun z) =
        AffineEndRadii.pairAt (d := d) (hn := (by decide : (1 : ℕ) ≤ 2).trans hn) P i z := by
    simp only [AffineEndRadii.pairAt, stableNormalizer_neckTime_eq d hn _ hz]
  apply SmoothAlmostComplexStructure.ext_almostComplexStructureAt
  intro x
  apply (hJ.compatibleAt x).eq_of_cayley_eq
    (((S).preparedStructure_compatible P hJ ((f).toFun z)).compatibleAt x).tames
    (((R).preparedStructure_compatible P hJ z).compatibleAt x).tames
  simp only [AffineEndRadii.preparedStructure, compatibleStructureBlend_cayley, hW, hP]

variable (P : O → O → StripData form) (X : Fin (n + 1) → O)
  (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)

local notation "F" => harmonicPreparedStablePolygonData P J hJ hn X d
local notation "Q" => pathStripData P X

/-- The stable base field is the direct harmonic covector on its actual marked surface. -/
theorem harmonicPreparedStablePolygonData_form {z : ℂ} (hz : z ∈ d.surface) (x : M) :
    (F).hamiltonianForm z x = (R).preparedForm Q z x := by
  ext w
  rw [harmonicPreparedStablePolygonData, descendStablePolygonData, PolygonData.pullback_form_apply,
    harmonicPreparedNormalizedPolygonData, AffineEndRadii.polygonDataWithPairStructures_form,
    AffineEndRadii.polygonData_form]
  exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L w) (stableNormalizer_preparedForm_pullback d hn Q hz x)

theorem harmonicPreparedStablePolygonData_structure {z : ℂ} (hz : z ∈ d.surface) :
    (F).complexStructure z = (R).preparedStructure Q hJ z := by
  rw [harmonicPreparedStablePolygonData, descendStablePolygonData, PolygonData.pullback_complexStructure,
    harmonicPreparedNormalizedPolygonData]
  exact stableNormalizer_preparedStructure_eq d hn Q J hJ hz

/-- The descended chart agrees on the entire closed strip with the
direct harmonic chart of the original marked polygon. -/
theorem harmonicPreparedStablePolygonData_chart (i : Fin (n + 1)) {q : ℝ × ℝ} (hq : q ∈ closedStrip) :
    ((F).endChart i).toFun q = ((R).chart i).toFun q := by
  rw [harmonicPreparedStablePolygonData, descendStablePolygonData, PolygonData.pullback_endChart_apply,
    harmonicPreparedNormalizedPolygonData, AffineEndRadii.polygonDataWithPairStructures_chart,
    ← stableNormalizer_harmonicChart d hn i hq]
  apply (f).inverse.1
  rw [(R).chart_apply i hq]
  exact (outputFrame d).mapsTo_closed_inv (CayleyEnds.centeredStrip_closed_ne_one _ ((R).radius_pos i) hq).1

theorem harmonicPreparedStablePolygonData_hamiltonianPlateaus :
    (R).HamiltonianPlateaus (F) Q :=
  (R).hamiltonianPlateaus_of_preparedForm_eq (F) Q
    (fun _ hz x ↦ harmonicPreparedStablePolygonData_form d hn P X J hJ hz x)

theorem harmonicPreparedStablePolygonData_structurePlateaus :
    (R).StructurePlateaus (F) Q where
  input i {z} hz hCap := (harmonicPreparedStablePolygonData_structure d hn P X J hJ (z := z) hz).trans
    ((R).preparedStructure_input Q hJ i hCap)
  output {z} hz hExt := (harmonicPreparedStablePolygonData_structure d hn P X J hJ (z := z) hz).trans
    ((R).preparedStructure_exterior Q hJ (fun i ↦ ((R).outputExterior_away_inputCaps i hExt).le))

end JainFirst.NativeInterface.V2
