module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.OneDiscOriginalClass
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.OneDiscOriginalChords
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.StationaryMarks
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.BubblesOnFullQuotient
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightedContribution
import all JainFirst.NativeInterface.V2.Boundary

/-! Read the actual stationary principal component of the original given
one-disc building. The principal is `A.principal`, which need not be the
root vertex. No outgoing-root correction or replacement face is used. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeGivenDiscBoundaryWeights

open JainFirst.Unconditional.Extraction

open Floer Floer.UnaryStrip Floer.SplitProduct JainFirst.NativeInterface.V2
open JainFirst.Unconditional.DesignatedDiscLimitClassification
open JainFirst.Unconditional.DesignatedBrokenPairLimits
open JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M O R : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CommRing R]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L}
  {J : O → SmoothAlmostComplexStructure I M}
  {B : ParametrizedBuilding D J} {a b k : O}
  {d : HolomorphicDisc I (L k) (J k)} {vDisc : Fin (B.val.edges+1)}

/-- The actual principal component has zero full signed class; it is not
identified with vertex zero of a rerooted disc-face carrier. -/
theorem principal_class_zero (A : NativeOneDiscShape B a b k d vDisc)
    (hData : UnaryMarkedStripData D) :
    (B.val.component A.principal).class D J = 0 := by
  have h := A.unchanged_integral_class
  rw [A.disc_component] at h
  change B.class D J = (B.val.component A.principal).class D J +
    JainFirst.PolygonClass.disc (X := TopCat.of M) L k d.val.relClass at h
  rw [A.class_eq_original_disc hData] at h
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

/-- The original class character on the literal stationary principal is one. -/
theorem principal_character_one (A : NativeOneDiscShape B a b k d vDisc)
    (hData : UnaryMarkedStripData D)
    (w : NativeInterface.RelativeClass L →+ Additive Rˣ) :
    nativeClassCoefficient w ((B.val.component A.principal).class D J) = 1 := by
  rw [principal_class_zero A hData]
  simp [nativeClassCoefficient]

/-- Convert the principal's very same raw filled unary polygon into its
stationary strip. All other stationary strips with these ends are equal to
this one, and its physical map is read on the original unary chart. -/
theorem exists_actual_stationary_principal_strip
    (A : NativeOneDiscShape B a b k d vDisc) (hData : UnaryMarkedStripData D) :
    ∃ v : Strip (D.pairData a b) A.strip.input A.strip.output,
      v.energy = 0 ∧ StationaryStrip (D.pairData a b) v ∧
      EqOn (stripMap v.map)
        (A.strip.filled.solution.toFun ∘ unaryFullStripChart A.strip.domain) closedStrip ∧
      ∀ v' : Strip (D.pairData a b) A.strip.input A.strip.output,
        StationaryStrip (D.pairData a b) v' → v' = v := by
  obtain ⟨v,he,hMap⟩ := original_raw_unary_strip hData A.strip.domain A.strip.filled
  have hz : v.energy = 0 := he.trans (A.strip.energy.symm.trans A.main_energy_zero)
  have hs : StationaryStrip (D.pairData a b) v :=
    (stationaryStrip_iff_not_nonstationary (D.pairData a b) v).2
      (v.not_nonstationary_of_energy_eq_zero hz)
  exact ⟨v,hz,hs,hMap,fun v' hv' ↦ stationaryStrip_unique _ v' v hv' hs⟩

/-- Full character multiplicativity uses the original principal and the
literal class of the original attached disc. -/
theorem original_building_weight_product (A : NativeOneDiscShape B a b k d vDisc)
    (w : NativeInterface.RelativeClass L →+ Additive Rˣ) :
    nativeClassCoefficient w (B.class D J) =
      nativeClassCoefficient w ((B.val.component A.principal).class D J) *
      nativeClassCoefficient w (JainFirst.PolygonClass.disc
        (X := TopCat.of M) L k d.val.relClass) := by
  rw [A.unchanged_integral_class, A.disc_component]
  exact nativeClassCoefficient_add w _ _

/-- The class clause of these very convergence gauges gives the identity
for every sufficiently late term of the original source sequence. -/
theorem original_source_weight_product
    {input output : D.Generators a b}
    {u : ℕ → D.Configurations ![a,b] (unaryInputs D a b input) output}
    (h : ParametrizedConverges D J ![a,b] (unaryInputs D a b input) output u B)
    (A : NativeOneDiscShape B a b k d vDisc)
    (w : NativeInterface.RelativeClass L →+ Additive Rˣ) :
    ∀ᶠ n in atTop,
      nativeClassCoefficient w
        (D.configurationClass ![a,b] (unaryInputs D a b input) output (u n)) =
      nativeClassCoefficient w ((B.val.component A.principal).class D J) *
      nativeClassCoefficient w (JainFirst.PolygonClass.disc
        (X := TopCat.of M) L k d.val.relClass) := by
  obtain ⟨r,-,-,-,-,-,-,-,-,-,-,hClass⟩ := h
  filter_upwards [hClass] with n hn
  exact (congrArg (nativeClassCoefficient w) hn).trans (original_building_weight_product A w)

end JainFirst.Unconditional.NativeGivenDiscBoundaryWeights
