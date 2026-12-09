module

public import JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Principal
public import JainFirst.Unconditional.DiscFaceBuildings.Main
public import JainFirst.Unconditional.DiscGaugeClauses.ConsumerFit
public import JainFirst.Unconditional.PuncturedLevels.MapClause
public import JainFirst.Unconditional.EquationPassage.ConsumerFit
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Floer.StripCore
import all JainFirst.StripCompactnessRescaling

/-!
# The same critical principal map in the canonical root gauges

The supplied critical profile itself supplies punctured principal convergence.
Its same subsequence, original shifts and stationary original chord are read
through the literal native unary configurations and stationary root filling.
The puncture is exactly the root node, so the existing all-spherical-chart
and smooth-clause transfers apply on the complete native root locus.
No target convergence, new limit map or new extraction is assumed.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeTrineCriticalNativeLimit

open Floer Floer.V4 Floer.UnaryStrip NativeInterface.V2 StripCompactness
open _root_.JainFirst.Pairwise.TrineAmbient
open Extraction PuncturedLevels DiscFaceBuildings DiscGaugeClauses

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {εF : ℝ} (F : TrineKleinHilbertHeightFamily εF)
  (aL : JainFirst.Analysis.HilbertParameters)

local notation "Dₜ" => NativeRetainedUnaryGeometry.Trine.geometry F aL
local notation "Jₜ" => NativeRetainedUnaryGeometry.Trine.boundaryStructure

/-- Root map and smooth clauses on the original node-free native locus.
The source is exactly `U ∘ P.subsequence ∘ τ`, and its root shifts are
exactly `P.shift ∘ τ`. All physical and spherical chart jets are derived
from this supplied profile; no further subsequence is selected. -/
theorem critical_rootClauses
    (z : (Dₜ).Generators false true)
    (U : ℕ → (Dₜ).Configurations ![false, true] (unaryInputs Dₜ false true z) z)
    (P : TrineHeightCriticalBoundaryProfile
      (fun n ↦ (NativeRetainedUnaryGeometry.Trine.toStrip F aL z z (U n)).val))
    {τ : ℕ → ℕ} (hτ : StrictMono τ) (d' : PolygonDomain 1)
    {comp : Fin 2 → BuildingComponent Dₜ Jₜ} {parent : Fin 1 → Fin 2}
    {link : Fin 1 → BuildingLink}
    (hcomp0 : comp 0 = .main 1 ![false, true] (unaryInputs Dₜ false true z) z d'
      (stationaryFill Dₜ (NativeRetainedUnaryGeometry.Trine.markedStripData F aL)
        NativeRetainedUnaryGeometry.Trine.label_closed z d'))
    (hlink : link 0 = .node
      (unaryFullStripChart d' (P.point.re, P.point.im) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ))
    (hvalid : (⟨1, comp, parent, link⟩ : FullBuildingData Dₜ Jₜ).Valid Dₜ Jₜ) :
    AllChartMapConverges (I := triangleModel)
      (fun n p ↦ p.elim ((U (P.subsequence (τ n))).val.2.solution.toFun 0)
        (U (P.subsequence (τ n))).val.2.solution.toFun)
      (((⟨⟨1, comp, parent, link⟩, hvalid⟩ : ParametrizedBuilding Dₜ Jₜ).val.component 0).map Dₜ Jₜ)
      (fun n ↦ levelGauge (U (P.subsequence (τ n))).val.1 d' (P.shift (τ n)))
      (buildingLocus Dₜ Jₜ ⟨⟨1, comp, parent, link⟩, hvalid⟩ 0) ∧
    SmoothClauseAt Dₜ Jₜ ⟨⟨1, comp, parent, link⟩, hvalid⟩ 0
      (fun n ↦ (U (P.subsequence (τ n))).val.2.solution.toFun)
      (fun n ↦ levelGauge (U (P.subsequence (τ n))).val.1 d' (P.shift (τ n))) := by
  let root := stationaryFill Dₜ (NativeRetainedUnaryGeometry.Trine.markedStripData F aL)
    NativeRetainedUnaryGeometry.Trine.label_closed z d'
  let U' := fun n ↦ U (P.subsequence (τ n))
  let shifts := fun n ↦ P.shift (τ n)
  have hSource (n : ℕ) :
      EqOn (levelStripMap (U' n).val.2.solution.toFun (U' n).val.1 (shifts n))
        (((P.shiftedSource ∘ τ) n).complexMap) (complexStrip \ ({P.point} : Finset ℂ)) := by
    have h := EquationPassage.levelStripMap_eqOn_shift Dₜ z z
      (NativeRetainedUnaryGeometry.Trine.markedStripData F aL false true) (U' n) (shifts n)
    intro q hq
    have hqS : q ∈ complexStrip := hq.1
    exact h hqS
  have hTarget : EqOn (levelStripMap root.solution.toFun d' 0)
      P.principalStrip.complexMap (complexStrip \ ({P.point} : Finset ℂ)) := by
    intro q hq
    have hqS : (q.re, q.im) ∈ Floer.closedStrip := hq.1
    change root.solution.toFun (unaryFullStripChart d' (q.re + 0, q.im)) =
      P.principalStrip.map (stripParameter q.re, chordParameter q.im)
    rw [add_zero, P.principalStrip_stationary]
    change (stationaryFill Dₜ (NativeRetainedUnaryGeometry.Trine.markedStripData F aL)
      NativeRetainedUnaryGeometry.Trine.label_closed z d').solution.toFun
        (unaryFullStripChart d' (q.re, q.im)) = z.val (chordParameter q.im)
    rw [stationaryFill_apply]
    change z.val (chordParameter (unaryStripCoordinate d'
      (unaryFullStripChart d' (q.re, q.im))).2) = z.val (chordParameter q.im)
    rw [unaryStripCoordinate_chart d' hqS]
  have hJets : StripJetConvergesOff (I := triangleModel) {P.point}
      (fun n ↦ levelStripMap (U' n).val.2.solution.toFun (U' n).val.1 (shifts n))
      (levelStripMap root.solution.toFun d' 0) :=
    principalJetBridge trineProductForm (F.data aL) globalTrine globalEquators z z
      (P.shiftedSource ∘ τ) {P.point} P.principalStrip.complexMap _ _
      (critical_principalLimit_subsequence P hτ) hSource hTarget
  have hAvoid : ∀ q ∈ d'.surface,
      (q : OnePoint ℂ) ∈ buildingLocus Dₜ Jₜ ⟨⟨1, comp, parent, link⟩, hvalid⟩ 0 →
        stripCoordC d' q ∉ ({P.point} : Finset ℂ) := by
    apply (stripCoord_avoid_buildingLocus_iff hcomp0 {P.point}).2
    intro q hq _
    have heq : q = P.point := by simpa using hq
    subst q
    exact ⟨0, (unaryFullStripChart d' (P.point.re, P.point.im) : OnePoint ℂ),
      ((1 : ℂ) : OnePoint ℂ), hlink,
      Or.inl ⟨parent_eq_zero_of_valid hvalid, rfl⟩⟩
  exact ⟨puncturedVertexMapClause Dₜ Jₜ ![false, true] (unaryInputs Dₜ false true z) z
      U' ⟨⟨1, comp, parent, link⟩, hvalid⟩ 0 ![false, true] (unaryInputs Dₜ false true z) z
      d' root hcomp0 shifts {P.point} hAvoid hJets,
    puncturedVertexSmoothClause Dₜ Jₜ ![false, true] (unaryInputs Dₜ false true z) z
      U' ⟨⟨1, comp, parent, link⟩, hvalid⟩ 0 ![false, true] (unaryInputs Dₜ false true z) z
      d' root hcomp0 shifts {P.point} hAvoid hJets⟩

end JainFirst.Unconditional.NativeTrineCriticalNativeLimit
