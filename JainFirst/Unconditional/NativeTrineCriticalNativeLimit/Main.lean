module

public import JainFirst.Unconditional.NativeTrineCriticalNativeLimit.FaceData
public import JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Root
public import JainFirst.Unconditional.NativeTrineCriticalNativeLimit.EquationDisc
public import JainFirst.Unconditional.NativeTrineCriticalNativeLimit.GaugeAnalytic
public import JainFirst.Unconditional.DiscLimits.Rerooting
public import JainFirst.Unconditional.DiscVertexMapClauses.Concrete
public import JainFirst.Pairwise.TrineHeightCriticalClassConservation
import all JainFirst.Unconditional.DiscFaceBuildings.Face
import all JainFirst.Unconditional.DiscFaceBuildings.Data
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.V2.Bubbling
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.Triangle
import all JainFirst.Unconditional.DiscGaugeClauses.Interfaces

/-!
# The native canonical disc limit of the SAME retained critical profile

The given P and literal first-disc witness w,d supply the source subsequence,
physical centres, scales and every analytic convergence clause. The complete
external-end witness is retained at those same gauges, with output zero at
root/end zero. This constructs one canonical face limit; it does not exhaust
arbitrary limits of the old root-preserving full-building carrier.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeTrineCriticalNativeLimit

open Floer Floer.V4 Floer.UnaryStrip StripCompactness NativeInterface.V2
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeRetainedUnaryGeometry DiscFaceBuildings DiscGaugeClauses DiscWindowData
open DiscVertexMapClauses DiscLimits PuncturedLevels Extraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters)

local notation "Dₜ" => Trine.geometry F aL
local notation "Jₜ" => Trine.boundaryStructure
local notation "μₜ" => Trine.boundaryMaslov
local notation "Lₜ" => stripLabels globalTrine globalEquators

variable {input output : (Trine.geometry F aL).Generators false true}
  (U : ℕ → (Trine.geometry F aL).Configurations ![false, true]
    (unaryInputs (Trine.geometry F aL) false true input) output)
  (P : TrineHeightCriticalBoundaryProfile
    (fun n ↦ (Trine.toStrip F aL input output (U n)).val))
  {upper : Bool}
  (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion upper P.point (2 * Real.pi))
  (d : HolomorphicDisc triangleModel (if upper then globalEquators else globalTrine)
    ((F.data aL).complexStructure.freezeSmooth (if upper then 1 else 0)))

/-- One actual canonical-face convergence, retaining the supplied profile,
first disc, exact gauges and complete root external-end assignment. -/
def CriticalNativeLimit
    (face : Floer.V2.StationaryBubbleAt Dₜ Jₜ μₜ false true input output)
    (representative : FaceRep face) : Prop :=
  faceUpper face = upper ∧
  representative.val.map.val.toFun = d.val.toFun ∧
  representative.val.map.val.area trineProductForm = d.val.area trineProductForm ∧
  PolygonClass.disc (X := TopCat.of TrineProduct) Lₜ (faceFibre face).1
    representative.val.map.val.relClass = (trineNativeBoundaryClosedClass upper d.val.relClass).val ∧
  (representative.val.mark 0 : ℂ) = 1 ∧
  ∃ node_mem : unaryFullStripChart canonicalDomain (P.point.re, P.point.im) ∈
      canonicalDomain.side (faceSideIndex face),
    let V : ℕ → (Dₜ).Configurations ![false, true]
      (unaryInputs Dₜ false true input) output := fun n ↦ U (P.subsequence (w.sub n))
    let bb := faceParametrized (trine_inputs F aL) face canonicalDomain node_mem representative
    let r := discBuildingGauges V canonicalDomain (fun n ↦ P.shift (w.sub n))
      (fun n ↦ P.shift (w.sub n) + (w.center n).re) (if upper then 1 else 0)
      (fun n ↦ Real.pi * w.scale n)
    ConvergesAlong Dₜ Jₜ ![false, true] (unaryInputs Dₜ false true input) output V bb r ∧
    CanonicalExternalEnds Dₜ Jₜ V bb r (fun i ↦ (0, i.val)) ∧
    (fun i : Fin 2 ↦ ((0 : Fin 2), i.val)) 0 = (0, 0)

/-- The given physical first disc produces the full native limit on its
own original subsequence. No convergence clause, limit producer, alternative
critical profile, further subsequence or new disc is a hypothesis. -/
theorem exists_criticalNativeLimit (hε : 0 < ε) (hπ : ε < Real.pi)
    (hd : w.component = Sum.inr d) :
    ∃ (face : Floer.V2.StationaryBubbleAt Dₜ Jₜ μₜ false true input output)
      (representative : FaceRep face), CriticalNativeLimit F aL U P w d face representative := by
  have hEnds := P.source_ends
  subst output
  have hArea : d.val.area trineProductForm = 2 * Real.pi := by
    have h := le_antisymm w.area_le (trinePhysicalFirstBubble_two_pi_le_area w)
    simpa only [hd, PhysicalFirstBubbleComponent.area] using h
  have hMaslov := (trineNativeBoundaryDisc_area_eq_two_pi_iff upper d.val).mp hArea
  have hNode : d.val 1 = input.val (sideEnd upper) := by
    cases upper <;> exact (P.physicalFirstDisc_marked_node w d hd).symm
  obtain ⟨f, v, hSide, hMap, hRepArea, hRepClass, hMark⟩ :=
    exists_literalFaceRepresentative F aL input upper d hNode hMaslov
  let q := unaryFullStripChart canonicalDomain (P.point.re, P.point.im)
  have hPoint : P.point.im = if upper then 1 else 0 := w.disc_point_im d hd
  have hq : q ∈ canonicalDomain.side (faceSideIndex f) := by
    change q ∈ canonicalDomain.side (sideIndex (faceUpper f))
    rw [hSide]
    dsimp only [q]
    rw [hPoint]
    cases upper
    · exact (unaryFullStripChart_sides canonicalDomain P.point.re).1
    · exact (unaryFullStripChart_sides canonicalDomain P.point.re).2
  let bb := faceParametrized (trine_inputs F aL) f canonicalDomain hq v
  have hEdges : bb.val.edges = 1 := by rfl
  have : NeZero bb.val.edges := ⟨by rw [hEdges]; decide⟩
  have h0 : bb.val.component 0 = .main 1 ![false, true]
      (unaryInputs Dₜ false true input) input canonicalDomain
      (stationaryFill Dₜ (Trine.markedStripData F aL) Trine.label_closed input canonicalDomain) :=
    discFaceData_component_zero Dₜ Jₜ _ _ input canonicalDomain q _ _
  have h1 : bb.val.component 1 = .disc (faceFibre f).1 v.val.map :=
    discFaceData_component_one Dₜ Jₜ _ _ input canonicalDomain q _ _
  have hLink : bb.val.link 0 = .node (q : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ) := rfl
  let V := fun n ↦ U (P.subsequence (w.sub n))
  let c := fun n ↦ P.shift (w.sub n)
  let σ := fun n ↦ P.shift (w.sub n) + (w.center n).re
  let scales := fun n ↦ Real.pi * w.scale n
  let t₀ : ℝ := if upper then 1 else 0
  let r := discBuildingGauges V canonicalDomain c σ t₀ scales
  have ht₀ : t₀ = 0 ∨ t₀ = 1 := by cases upper <;> simp [t₀]
  have hScales : ∀ n, 0 < scales n := fun n ↦ mul_pos Real.pi_pos (w.scale_pos n)
  have hScales0 : Tendsto scales atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul w.scale_tendsto_zero
  have hCentres : Tendsto (fun n ↦ σ n - c n) atTop (𝓝 P.point.re) := by
    simpa only [σ, c, add_sub_cancel_left, Function.comp_def] using
      (continuous_re.tendsto P.point).comp w.center_tendsto
  have hLinkSide : bb.val.link 0 = .node
      (unaryFullStripChart canonicalDomain (P.point.re, t₀) : OnePoint ℂ)
      ((1 : ℂ) : OnePoint ℂ) := by
    simpa only [q, t₀, hPoint] using hLink
  have hGauge := gaugeClauses_discBuilding V h0 h1 ht₀ hLinkSide bb.property
    c σ scales hScales hScales0 hCentres
  obtain ⟨hRootMap, hRootSmooth⟩ := critical_rootClauses F aL input U P w.strictMono
    canonicalDomain h0 hLink bb.property
  obtain ⟨hDiscMap, hDiscSmooth⟩ := discBuilding_discVertexClauses Dₜ Jₜ
    (Trine.markedStripData F aL false true) (fun n ↦ U (P.subsequence n)) P.shift
    isInducing_trineSpatialInclusion w hd hMap h1 hLink bb.property canonicalDomain
  have hMapAll : ∀ i, AllChartMapConverges (I := triangleModel)
      (fun n p ↦ p.elim ((V n).val.2.solution.toFun 0) (V n).val.2.solution.toFun)
      ((bb.val.component i).map Dₜ Jₜ) (r i) (buildingLocus Dₜ Jₜ bb i) := by
    refine Fin.forall_fin_two.2 ⟨hRootMap, hDiscMap⟩
  have hSmoothAll : ∀ i, SmoothClauseAt Dₜ Jₜ bb i
      (fun n ↦ (V n).val.2.solution.toFun) (r i) :=
    Fin.forall_fin_two.2 ⟨hRootSmooth, hDiscSmooth⟩
  have hEquation : ∀ i, EquationConverges (I := triangleModel)
      (fun n ↦ NativeInterface.oneForm ((Dₜ).polygonData 1 ![false, true] (V n).val.1))
      (fun n z ↦ (((Dₜ).polygonData 1 ![false, true] (V n).val.1).complexStructure z).toEndomorphism)
      ((bb.val.component i).oneForm Dₜ Jₜ)
      (fun z ↦ (bb.val.component i).structure Dₜ Jₜ (z : OnePoint ℂ))
      (r i) (smoothBuildingLocus Dₜ Jₜ bb i) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have hP := EquationPassage.unaryStripData_of_actualMarkedData Dₜ
        (Trine.markedStripData F aL false true)
      have hForm : (bb.val.component 0).oneForm Dₜ Jₜ =
          fun z v y ↦ NativeInterface.oneForm ((Dₜ).polygonData 1 ![false, true] canonicalDomain) z v y := by
        rw [h0]
        rfl
      have hStructure : (fun z : ℂ ↦ (bb.val.component 0).structure Dₜ Jₜ (z : OnePoint ℂ)) =
          fun z y ↦ (((Dₜ).polygonData 1 ![false, true] canonicalDomain).complexStructure z).toEndomorphism y := by
        rw [h0]
        rfl
      rw [hForm, hStructure]
      simpa only [r, discBuildingGauges_zero] using
        equationConverges_levelGauge_on (I := triangleModel) hP (fun n ↦ (V n).val.1) canonicalDomain c
          (smoothBuildingLocus Dₜ Jₜ bb 0) (smoothBuildingLocus_subset_main h0)
    · exact trine_equationConverges_boundaryWindow F aL V bb 1 h1
        (one_mem_nodeFlags_discBuilding bb.property hLink) σ scales hScales hScales0 ht₀
  have hTargetEnergy : bb.energy Dₜ Jₜ = 2 * Real.pi :=
    (faceParametrized_energy (trine_inputs F aL) f canonicalDomain hq v).trans
      (hRepArea.trans hArea)
  have hEnergy : Tendsto (fun n ↦ (V n).val.2.solution.energy) atTop (𝓝 (bb.energy Dₜ Jₜ)) := by
    rw [hTargetEnergy]
    have heq : (fun n ↦ (V n).val.2.solution.energy) = (fun _ : ℕ ↦ 2 * Real.pi) := by
      funext n
      exact (Trine.readback F aL input input (V n)).2.1.symm.trans
        (P.source_energy (P.subsequence (w.sub n)))
    rw [heq]
    exact tendsto_const_nhds
  have hTargetClass : bb.class Dₜ Jₜ = (trineNativeBoundaryClosedClass upper d.val.relClass).val :=
    (faceParametrized_class (trine_inputs F aL) f canonicalDomain hq v).trans
      (literalFaceRepresentative_fibre_class v hRepClass)
  have hClass : ∀ᶠ n in atTop,
      (Dₜ).configurationClass ![false, true] (unaryInputs Dₜ false true input) input (V n) =
        bb.class Dₜ Jₜ := by
    filter_upwards [P.physicalFirstDisc_source_class ε (F.height aL) hε hπ w d hd] with n hn
    exact (Trine.readback F aL input input (V n)).2.2.1.trans (hn.trans hTargetClass.symm)
  have hExternal := (canonicalExternalEnds_discBuilding V h0 h1 hLink bb.property c σ scales t₀).1
  refine ⟨f, v, hSide, hMap, hRepArea, hRepClass, hMark, hq, ?_, hExternal, rfl⟩
  exact ⟨hMapAll, hGauge.1, hSmoothAll, hGauge.2.1, hGauge.2.2.1, hGauge.2.2.2.1,
    ⟨fun i ↦ (0, i.val), hExternal⟩, hGauge.2.2.2.2.2, hEquation, hEnergy, hClass⟩

/-- The original one-arity carrier is literally the same supplied face.
This bridge only changes the published alias, without selecting any data. -/
@[no_expose] def originalStationaryBubbles
    (face : Floer.V2.StationaryBubbleAt Dₜ Jₜ μₜ false true input output) :
    Floer.V2.StationaryBubbles Dₜ Jₜ μₜ 1 ![false, true]
      (unaryInputs Dₜ false true input) output := by
  exact face

/-- The constructed limit is the one shared original canonical face
assignment, by the published equality of face representatives. -/
theorem CriticalNativeLimit.full_converges
    {face : Floer.V2.StationaryBubbleAt Dₜ Jₜ μₜ false true input output}
    {representative : FaceRep face}
    (C : CriticalNativeLimit F aL U P w d face representative) :
    FullConverges Dₜ Jₜ ![false, true] (unaryInputs Dₜ false true input) output
      (fun n ↦ U (P.subsequence (w.sub n)))
      (trineDiscFaceBuilding F aL 1 ![false, true] (unaryInputs Dₜ false true input) output (originalStationaryBubbles F aL face)) := by
  have hAlias : bubblesAt (originalStationaryBubbles F aL face) = face := by
    unfold bubblesAt originalStationaryBubbles
    rfl
  unfold trineDiscFaceBuilding
  rw [discFaceBuilding_one, hAlias]
  obtain ⟨_, _, _, _, _, hq, hAlong, _, _⟩ := C
  refine ⟨faceParametrized (trine_inputs F aL) face canonicalDomain hq representative,
    ?_, ?_⟩
  · exact faceData_mk (trine_inputs F aL) face canonicalDomain hq representative
  · exact (parametrizedConverges_iff_convergesAlong _ _).2 ⟨_, hAlong⟩

end JainFirst.Unconditional.NativeTrineCriticalNativeLimit
