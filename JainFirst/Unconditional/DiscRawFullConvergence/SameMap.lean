module

public import JainFirst.Unconditional.DiscRawFullConvergence.Assembly
public import JainFirst.Unconditional.DiscRawFullConvergence.Configuration
import all JainFirst.StripCompactnessRescaling

/-!
# Physical jets of the same recovered strips imply native full convergence

This bridge constructs the native configurations at the supplied marked
domain and reads them back as the whole original strips. It transports only
equal maps. In particular, neither native map convergence nor a new strip
sequence is an input.
-/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscRawFullConvergence

open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.DiscFaceBuildings
  JainFirst.Unconditional.PuncturedLevels JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L}
  {J : O → SmoothAlmostComplexStructure I M} {μ : ∀ a, DiscClass (L a) → ℤ}
  {a b : O} {z : D.Generators a b}

omit [IsManifold I ∞ M] in
/-- On a punctured strip, equal physical maps have equal within derivatives,
including at the boundary. This transports a supplied physical jet limit. -/
theorem stripJetConvergesOff_of_eqOn {Z : Finset ℂ}
    {F G : ℕ → ℂ → M} {f g : ℂ → M}
    (h : StripJetConvergesOff (I := I) Z F f)
    (hG : ∀ n, EqOn (G n) (F n) (complexStrip \ (Z : Set ℂ)))
    (hg : EqOn g f (complexStrip \ (Z : Set ℂ))) :
    StripJetConvergesOff (I := I) Z G g := by
  refine ⟨fun K hK hKS ↦ ?_, fun K hK hKS y hy k ↦ ?_⟩
  · exact ((h.1 K hK hKS).congr
      (Eventually.of_forall fun n p hp ↦ (hG n (hKS hp)).symm)).congr_right
        fun p hp ↦ (hg (hKS hp)).symm
  · have hfy : ∀ p ∈ K, f p ∈ (extChartAt I y).source := by
      intro p hp
      rw [← hg (hKS hp)]
      exact hy p hp
    have hconv := h.2 K hK hKS y hfy k
    refine (hconv.congr (Eventually.of_forall fun n p hp ↦ ?_)).congr_right fun p hp ↦ ?_
    · exact iteratedFDerivWithin_window_congr
        (fun t ht ↦ congrArg (extChartAt I y) (hG n ht).symm) (hKS hp) k
    · exact iteratedFDerivWithin_window_congr
        (fun t ht ↦ congrArg (extChartAt I y) (hg ht).symm) (hKS hp) k

/-- Native configurations of the literal supplied strip sequence, filled
at the same supplied marked domain for every physical scale. -/
def recoveredSequence (hI : DiscFaceInputs D J μ) (d : PolygonDomain 1)
    (g : ℕ → Strip (D.pairData a b) z z) (hE : ∀ n, 0 < (g n).energy) :
    ℕ → D.Configurations ![a, b] (unaryInputs D a b z) z :=
  fun n ↦ recoveredConfiguration D a b z (hI.markedStripData a b) d
    (hI.closed a) (hI.closed b) (g n) (hE n)

/-- The inverse native conversion is the whole original strip. -/
theorem recoveredSequence_strip (hI : DiscFaceInputs D J μ) (d : PolygonDomain 1)
    (g : ℕ → Strip (D.pairData a b) z z) (hE : ∀ n, 0 < (g n).energy) (n : ℕ) :
    (unaryConfigurationStrip D a b z z (hI.markedStripData a b)
      (recoveredSequence hI d g hE n)).val = g n :=
  (recoveredConfiguration_readback D a b z (hI.markedStripData a b) d
    (hI.closed a) (hI.closed b) (g n) (hE n)).2.2.1

/-- The original physical energy survives the native filling exactly. -/
theorem recoveredSequence_energy (hI : DiscFaceInputs D J μ) (d : PolygonDomain 1)
    (g : ℕ → Strip (D.pairData a b) z z) (hE : ∀ n, 0 < (g n).energy) (n : ℕ) :
    (recoveredSequence hI d g hE n).val.2.solution.energy = (g n).energy :=
  (recoveredConfiguration_readback D a b z (hI.markedStripData a b) d
    (hI.closed a) (hI.closed b) (g n) (hE n)).2.1

/-- The original full labelled class survives the native filling exactly. -/
theorem recoveredSequence_class (hI : DiscFaceInputs D J μ) (d : PolygonDomain 1)
    (g : ℕ → Strip (D.pairData a b) z z) (hE : ∀ n, 0 < (g n).energy) (n : ℕ) :
    D.configurationClass ![a, b] (unaryInputs D a b z) z (recoveredSequence hI d g hE n) =
      stripClassWithLabels D a b (g n) :=
  (recoveredConfiguration_readback D a b z (hI.markedStripData a b) d
    (hI.closed a) (hI.closed b) (g n) (hE n)).2.2.2

/-- The native root readout is the original physical map on the closed strip. -/
theorem recoveredSequence_level_readback (hI : DiscFaceInputs D J μ) (d : PolygonDomain 1)
    (g : ℕ → Strip (D.pairData a b) z z) (hE : ∀ n, 0 < (g n).energy) (n : ℕ)
    {p : ℂ} (hp : p ∈ complexStrip) :
    levelStripMap (recoveredSequence hI d g hE n).val.2.solution.toFun
      (recoveredSequence hI d g hE n).val.1 0 p = (g n).complexMap p := by
  have hr := (unaryConfigurationStrip_readback D a b z z (hI.markedStripData a b)
    (recoveredSequence hI d g hE n)).2.2.2
      (show (p.re, p.im) ∈ Floer.closedStrip from hp)
  rw [recoveredSequence_strip] at hr
  change _ = stripMap (g n).map (p.re, p.im)
  simpa only [levelStripMap, add_zero, Function.comp_apply] using hr.symm

/-- The root limit is exactly the stationary physical strip of the same
full chord. The stationary component is a filled polygon, not a positive
energy configuration. -/
theorem stationaryFill_level_readback (hI : DiscFaceInputs D J μ) (d : PolygonDomain 1)
    {p : ℂ} (hp : p ∈ complexStrip) :
    levelStripMap (stationaryFill D hI.markedStripData hI.closed z d).solution.toFun d 0 p =
      (chordStationaryStrip (D.pairData a b) z).complexMap p := by
  rw [levelStripMap, add_zero, stationaryFill_apply,
    unaryTime_fullStripChart d (show (p.re, p.im) ∈ Floer.closedStrip from hp)]
  rfl

/-- The same raw strip sequence converges to the assigned full face
building. The root and disc jet premises are about the original physical
maps `g`. The actual native configurations are constructed by
`recoveredSequence`, and their original-map, energy and class readbacks
are proved above. -/
theorem recoveredSequence_fullConverges_of_physicalJets
    (hI : DiscFaceInputs D J μ)
    (f : Floer.V2.StationaryBubbleAt D J μ a b z z)
    (d : PolygonDomain 1) {q : ℂ} (hq : q ∈ d.side (faceSideIndex f))
    (v : FaceRep f)
    (g : ℕ → Strip (D.pairData a b) z z) (hE : ∀ n, 0 < (g n).energy)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (hroot : StripJetConvergesOff (I := I) {stripCoordC d q}
      (fun n ↦ (g n).complexMap) (chordStationaryStrip (D.pairData a b) z).complexMap)
    (hdisc : PhysicalDiscJets (I := I)
      (fun n ζ ↦ (g n).complexMap
        (stripCoordC d q - ((2 * sideTime (faceUpper f) - 1 : ℝ) : ℂ) * (ε n : ℂ) * ζ))
      (faceHalfPlaneMap f v))
    (hequation : ∀ w, EquationConverges
      (fun n ↦ NativeInterface.oneForm
        (D.polygonData 1 ![a, b] (recoveredSequence hI d g hE n).val.1))
      (fun n p ↦ ((D.polygonData 1 ![a, b]
        (recoveredSequence hI d g hE n).val.1).complexStructure p).toEndomorphism)
      (((faceParametrized hI f d hq v).val.component w).oneForm D J)
      (fun p ↦ ((faceParametrized hI f d hq v).val.component w).structure D J (p : OnePoint ℂ))
      (physicalFaceGauges f (recoveredSequence hI d g hE) d q (fun _ ↦ 0) ε w)
      (smoothBuildingLocus D J (faceParametrized hI f d hq v) w))
    (henergy : ∀ᶠ n in atTop, (g n).energy = v.val.map.val.area form)
    (hclass : ∀ᶠ n in atTop, stripClassWithLabels D a b (g n) =
      JainFirst.PolygonClass.disc (X := TopCat.of M) L (faceFibre f).1 (faceFibre f).2.2.1.val) :
    FullConverges D J ![a, b] (unaryInputs D a b z) z
      (recoveredSequence hI d g hE) (faceBuildingAt hI f) := by
  apply PhysicalFaceSequence.fullConverges (hI := hI) (f := f) (d := d) (q := q)
    (hq := hq) (v := v) (u := recoveredSequence hI d g hE) (c := fun _ ↦ 0)
    (ε := ε) (hε := hε) (hε0 := hε0)
  refine ⟨?_, ?_, hequation, ?_, ?_⟩
  · exact stripJetConvergesOff_of_eqOn hroot
      (fun n p hp ↦ recoveredSequence_level_readback hI d g hE n hp.1)
      (fun p hp ↦ stationaryFill_level_readback hI d hp.1)
  · simpa only [recoveredSequence_strip, Strip.longitudinalShift_complexMap,
      Complex.ofReal_zero, add_zero] using hdisc
  · filter_upwards [henergy] with n hn
    exact (recoveredSequence_energy hI d g hE n).trans hn
  · filter_upwards [hclass] with n hn
    exact (recoveredSequence_class hI d g hE n).trans hn

end JainFirst.Unconditional.DiscRawFullConvergence
