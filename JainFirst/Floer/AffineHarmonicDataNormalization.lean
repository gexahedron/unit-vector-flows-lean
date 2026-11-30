module

public import JainFirst.Floer.AffineHarmonicNormalization
public import JainFirst.Floer.AffineSelectedEndData
public import JainFirst.Floer.AffineMarkedHamiltonianProfiles
import all JainFirst.Floer.AffineNeckHamiltonian
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Floer.PolygonDataTransport
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.Disc
import all JainFirst.NativeInterface.V2.StableNormalization

/-! The actual selected harmonic data under stable marked normalization. -/

open Complex Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii

open Floer Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d e : Domain n} {hn : 1 ≤ n}

private theorem markedNeckTime (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i) (i : Fin n) {z : ℂ} (hz : z ∈ d.surface) :
    affineNeckTime e i (f.toFun z) = affineNeckTime d i z := by
  have hMark (j : Fin 2) : f.toFun ((affineNeckDomain d i).puncture j) = (affineNeckDomain e i).puncture j := by
    fin_cases j
    · change f.toFun ((affineNeckDomain d i).puncture 0) = (affineNeckDomain e i).puncture 0
      simpa only [affineNeckDomain_output] using hf 0
    · change f.toFun ((affineNeckDomain d i).puncture 1) = (affineNeckDomain e i).puncture 1
      simpa only [affineNeckDomain_input] using hf i.succ
  exact unaryTime_automorphism (affineNeckDomain d i) (affineNeckDomain e i) f hMark
    (surface_subset_affineNeck d i hz)

/-- A marked pullback preserves the entire prescribed compatible-structure plateaus. -/
theorem structurePlateaus_markedPullback (R : AffineEndRadii d hn) (S : AffineEndRadii e hn)
    (D : PolygonData e form) (P : Fin (n+1) → StripData form) (hD : S.StructurePlateaus D P)
    (f : DiscAutomorphism) (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i)
    (hInput : ∀ i z, z ∈ d.surface →
      ‖outputHalfPlaneCoordinate d z - (finiteCoordinate d i : ℂ)‖ ≤ R.input i →
      ‖outputHalfPlaneCoordinate e (f.toFun z) - (finiteCoordinate e i : ℂ)‖ ≤ S.input i)
    (hOutput : ∀ z, z ∈ d.surface →
      R.output ≤ ‖outputHalfPlaneCoordinate d z - (finiteCoordinate d ⟨0,hn⟩ : ℂ)‖ →
      S.output ≤ ‖outputHalfPlaneCoordinate e (f.toFun z) - (finiteCoordinate e ⟨0,hn⟩ : ℂ)‖) :
    R.StructurePlateaus (D.pullback f hf) P where
  input i := by
    intro z hz hC
    rw [D.pullback_complexStructure f hf, hD.input i (PolygonDomain.mapsTo_surface_of_punctures f hf hz)
      (hInput i z hz hC), markedNeckTime f hf i hz]
  output := by
    intro z hz hO
    rw [D.pullback_complexStructure f hf, hD.output (PolygonDomain.mapsTo_surface_of_punctures f hf hz)
      (hOutput z hz hO), markedNeckTime f hf ⟨0,hn⟩ hz]

end JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} (d : Domain n) (hn : 2 ≤ n) (D : PolygonData d form)

local notation "N" => stableNormalizer hn d
local notation "d'" => Subtype.val (stableNormalizedDomain hn d)
local notation "R" => harmonicAffineEndRadii d hn
local notation "S" => harmonicAffineEndRadii d' hn

/-- The pushed-forward fields with the exact globally selected harmonic charts. -/
def normalizeHarmonicData : PolygonData d' form :=
  (S).selectEndCharts (D.pullback (N).symm (stableNormalizer_inv_puncture hn d))

@[simp] theorem normalizeHarmonicData_chart (i : Fin (n+1)) :
    (normalizeHarmonicData d hn D).endChart i = (S).chart i := by
  rw [normalizeHarmonicData,AffineEndRadii.selectEndCharts_chart]

theorem normalizeHarmonicData_form (z : ℂ) (x : M) (v : ℂ) :
    (normalizeHarmonicData d hn D).hamiltonianForm z x v =
      D.hamiltonianForm ((N).invFun z) x (fderivWithin ℝ (N).invFun closedDisc z v) := by
  simp only [normalizeHarmonicData,AffineEndRadii.selectEndCharts_form,D.pullback_form_apply,
    DiscAutomorphism.symm]

theorem normalizeHarmonicData_structure (z : ℂ) :
    (normalizeHarmonicData d hn D).complexStructure z = D.complexStructure ((N).invFun z) := by
  simp only [normalizeHarmonicData,AffineEndRadii.selectEndCharts_structure,D.pullback_complexStructure,
    DiscAutomorphism.symm]

/-- Both full pair profiles survive on the actual marked normalization. -/
theorem normalizeHarmonicData_profiles (P : Fin (n+1) → StripData form)
    (hH : (R).HamiltonianPlateaus D P) (hJ : (R).StructurePlateaus D P) :
    (S).HamiltonianPlateaus (normalizeHarmonicData d hn D) P ∧
    (S).StructurePlateaus (normalizeHarmonicData d hn D) P := by
  let f := (N).symm
  let hM := stableNormalizer_inv_puncture hn d
  have hY {z : ℂ} (hz : z ∈ (d').surface) : f.toFun z ∈ d.surface :=
    PolygonDomain.mapsTo_surface_of_punctures f hM hz
  have hInput (i : Fin n) (z : ℂ) (hz : z ∈ (d').surface)
      (hC : ‖outputHalfPlaneCoordinate d' z - (finiteCoordinate d' i : ℂ)‖ ≤ (S).input i) :
      ‖outputHalfPlaneCoordinate d (f.toFun z) - (finiteCoordinate d i : ℂ)‖ ≤ (R).input i := by
    apply (stableNormalizer_harmonicInputCap_iff d hn i (hY hz)).mp
    change ‖outputHalfPlaneCoordinate d' ((N).toFun ((N).invFun z)) - (finiteCoordinate d' i : ℂ)‖ ≤ (S).input i
    rwa [(N).inverse.2 hz.1]
  let j : Fin n := ⟨0,(by decide : 1 ≤ 2).trans hn⟩
  have hOutput (z : ℂ) (hz : z ∈ (d').surface)
      (hO : (S).output ≤ ‖outputHalfPlaneCoordinate d' z - (finiteCoordinate d' j : ℂ)‖) :
      (R).output ≤ ‖outputHalfPlaneCoordinate d (f.toFun z) - (finiteCoordinate d j : ℂ)‖ := by
    apply (stableNormalizer_harmonicOutputExterior_iff d hn (hY hz)).mp
    change (S).output ≤ ‖outputHalfPlaneCoordinate d' ((N).toFun ((N).invFun z)) - (finiteCoordinate d' j : ℂ)‖
    rwa [(N).inverse.2 hz.1]
  have hH' := (S).hamiltonianPlateaus_markedPullback R D P hH f hM hInput hOutput
  have hJ' := (S).structurePlateaus_markedPullback R D P hJ f hM hInput hOutput
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro i z hz hC x
    simpa only [normalizeHarmonicData,AffineEndRadii.selectEndCharts_form] using hH'.input i hz hC x
  · intro z hz hO x
    simpa only [normalizeHarmonicData,AffineEndRadii.selectEndCharts_form] using hH'.output hz hO x
  · intro i z hz hC
    simpa only [normalizeHarmonicData,AffineEndRadii.selectEndCharts_structure] using hJ'.input i hz hC
  · intro z hz hO
    simpa only [normalizeHarmonicData,AffineEndRadii.selectEndCharts_structure] using hJ'.output hz hO

end JainFirst.NativeInterface.V2.MarkedAffineSplice

