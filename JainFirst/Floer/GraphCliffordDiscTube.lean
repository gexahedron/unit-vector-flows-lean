module

public import JainFirst.Floer.GraphDiscPiTube
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarTube
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscActiveInversionSphere
public import JainFirst.Floer.RoundDiscHamiltonianTransportTube
public import JainFirst.Floer.GraphStageDiscMarked
import all JainFirst.Floer.GraphDiscPiTube
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarTube
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscActiveInversionSphere
import all JainFirst.Floer.GraphStageDiscClass
import all JainFirst.Floer.GraphStageDiscMarked
import all JainFirst.Floer.RoundDiscProductConstantEquator

/-!
# Actual whole-graph Clifford hemisphere tubes

For every finite graph dart set, every active dart, both hemisphere
signs, and every original equator point, construct a literal native
finite-radius tube in the complete original dart tangent model. The
centre is identified with the existing graph-stage hemisphere insertion,
including its constant complement. There is no supplied product-tube or
completed-domain equivalence hypothesis.

This file concerns the normalized representatives at the empty graph
stage. It does not assert the missing whole-graph nonlinear endpoint or
the constant antidiagonal and trine factor applications.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped BigOperators ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 600000

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "D" => (Fin 0 → ℝ)
local notation "R" => roundTorusMovingHemisphereDiscReciprocalRotation
local notation "rot" => TiltedTorus.sphereRotation R
local notation "S" => OnePoint.homeomorphSphere

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation:max "W(" P ")" => RealCompactDiscW1p (p := (q : ℝ≥0∞)) P

/-- Choose the existing moving or constant native boundary plane. -/
def graphCliffordFactorPlanes : Bool → ℂ → Submodule ℝ F
  | false => roundDiscEquatorNativePlanes
  | true => roundTorusMovingHemisphereDiscNativePlanes

/-- The original factor neighbourhoods, without new selected radii. -/
def graphCliffordFactorRegion (hq : 2 < q) : (moving : Bool) → Set W(graphCliffordFactorPlanes moving)
  | false => roundDiscEquatorNativeRegion hq
  | true => roundTorusMovingHemisphereDiscNativeRegion hq

/-- The original represented smooth factor cores. -/
def graphCliffordFactorCore (hq : 2 < q) : (moving : Bool) → Set W(graphCliffordFactorPlanes moving)
  | false => roundDiscEquatorNativeCore hq
  | true => roundTorusMovingHemisphereDiscNativeCore hq

/-- The phase in the original hemisphere chart that puts its marked
point at the prescribed original equator point. -/
def graphCliffordHemispherePhase (k : Bool) (a : Circle) : Circle :=
  if k then a⁻¹ else a

/-- The unchanged physical sphere map, or its genuine reciprocal round
rotation for the other hemisphere. The inactive factors remain constant
at their own original equator points. -/
def graphCliffordFactorMap (hq : 2 < q) (k : Bool) (a : Circle) :
    (moving : Bool) → W(graphCliffordFactorPlanes moving) → ℂ → UnitSphere
  | false => roundDiscEquatorNativeMap hq a
  | true => fun x z ↦ if k then rot (roundTorusMovingHemisphereDiscNativeMap hq a⁻¹ x z)
      else roundTorusMovingHemisphereDiscNativeMap hq a x z

/-- Every chosen original factor supplies the actual native tube; the
outer hemisphere uses a literal smooth sphere rotation. -/
theorem graphCliffordFactor_tubularRealization (hq : 2 < q) (k : Bool) (a : Circle) (moving : Bool) :
    IsOpen (graphCliffordFactorRegion hq moving) ∧
      (0 : W(graphCliffordFactorPlanes moving)) ∈ graphCliffordFactorCore hq moving ∧
      graphCliffordFactorCore hq moving ⊆ graphCliffordFactorRegion hq moving ∧
      graphCliffordFactorRegion hq moving ⊆ closure (graphCliffordFactorCore hq moving) ∧
      TubularChartRealization (I := 𝓡 2) closedDisc μ (q : ℝ≥0∞) jet
        (ContinuousLinearMap.id ℝ _) W(graphCliffordFactorPlanes moving).subtypeL
        (fun _ ↦ (0 : D)) (graphCliffordFactorRegion hq moving)
        (graphCliffordFactorCore hq moving) (graphCliffordFactorMap hq k a moving) := by
  cases moving
  · exact roundDiscEquatorNative_tubularRealization hq a
  · cases k
    · exact roundTorusMovingHemisphereDiscNative_tubularRealization hq a
    · obtain ⟨hU, h0, hC, hD, hT⟩ :=
        roundTorusMovingHemisphereDiscNative_tubularRealization hq a⁻¹
      exact ⟨hU, h0, hC, hD, roundDiscHamiltonianTransport_tube rot hT⟩

private theorem inner_spherePoint (z : ℂ) :
    roundTorusMovingHemisphereDiscSpherePoint z = S ((hemisphereChart false).symm z) := by
  rw [show (hemisphereChart false).symm z = (z : OnePoint ℂ) from OnePoint.affineChart_symm_apply z]
  exact roundRiemannSphere_apply (z : OnePoint ℂ)

/-- The exact zero state is the original marked inner or outer
hemisphere, and its inactive factor is the original point. -/
theorem graphCliffordFactorMap_zero (hq : 2 < q) (k : Bool) (a : Circle) (moving : Bool) (z : ℂ) :
    graphCliffordFactorMap hq k a moving 0 z =
      if moving then S (EquatorDisc.standard k (graphCliffordHemispherePhase k a) z)
        else (roundDiscSphereEquatorPoint a).val := by
  cases moving
  · exact congrFun (roundDiscEquatorNativeMap_zero hq a) z
  · cases k
    · change roundTorusMovingHemisphereDiscNativeMap hq a 0 z =
        S (EquatorDisc.standard false a z)
      rw [roundTorusMovingHemisphereDiscNativeMap_zero]
      exact inner_spherePoint _
    · change rot (roundTorusMovingHemisphereDiscNativeMap hq a⁻¹ 0 z) =
        S (EquatorDisc.standard true a⁻¹ z)
      rw [roundTorusMovingHemisphereDiscNativeMap_zero]
      change rot (roundTorusMovingHemisphereDiscSpherePoint (((a⁻¹ : Circle) : ℂ) * z)) =
        S ((hemisphereChart true).symm (((a⁻¹ : Circle) : ℂ) * z))
      rw [inner_spherePoint,
        roundTorusMovingHemisphereDiscReciprocal_poleChart]

section WholeProduct

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The original finite sphere tangent family, with its one active
twist-two boundary plane and all constant real boundary planes. -/
def graphCliffordDiscPlanes (j : ι) : ℂ → Submodule ℝ (ι → F) :=
  graphDiscPiPlanes (fun i ↦ graphCliffordFactorPlanes (decide (i = j)))

/-- The actual closed-span native completion in the full original
indexed sphere model. -/
abbrev GraphCliffordDiscDomain (j : ι) := W(graphCliffordDiscPlanes j)

/-- The literal original full indexed physical map. -/
def graphCliffordDiscMap (hq : 2 < q) (j : ι) (k : Bool) (a : ι → Circle) :
    GraphCliffordDiscDomain (q := q) j → ℂ → ι → UnitSphere :=
  graphDiscPiMap (fun i ↦ graphCliffordFactorMap hq k (a i) (decide (i = j)))

/-- One actual finite-radius tube for the whole original indexed
Clifford branch, for every chosen active coordinate and hemisphere. -/
theorem exists_graphCliffordDiscTube (hq : 2 < q) (j : ι) (k : Bool) (a : ι → Circle) :
    ∃ U core : Set (GraphCliffordDiscDomain (q := q) j),
      IsOpen U ∧ 0 ∈ core ∧ core ⊆ U ∧ U ⊆ closure core ∧
      TubularChartRealization (I := sphereProductModel ι) closedDisc μ (q : ℝ≥0∞) jet
        (ContinuousLinearMap.id ℝ _) W(graphCliffordDiscPlanes j).subtypeL
        (fun _ ↦ (0 : D)) U core (graphCliffordDiscMap hq j k a) := by
  have : Nonempty ι := ⟨j⟩
  have h := fun i ↦ graphCliffordFactor_tubularRealization hq k (a i) (decide (i = j))
  obtain ⟨U, core, hU, h0, hC, hD, _, _, hT⟩ := exists_graphDiscPi_tubularRealization
    (fun i ↦ (h i).1) (fun i ↦ (h i).2.1) (fun i ↦ (h i).2.2.1)
    (fun i ↦ (h i).2.2.2.1) (fun i ↦ (h i).2.2.2.2)
  exact ⟨U, core, hU, h0, hC, hD, hT⟩

/-- The physical centre retains every original coordinate, including
the complete inactive complement; this is an equality of whole maps. -/
theorem graphCliffordDiscMap_zero (hq : 2 < q) (j : ι) (k : Bool) (a : ι → Circle) (z : ℂ) :
    graphCliffordDiscMap hq j k a 0 z =
      Function.update (fun i ↦ (roundDiscSphereEquatorPoint (a i)).val) j
        (S (EquatorDisc.standard k (graphCliffordHemispherePhase k (a j)) z)) := by
  funext i
  change graphCliffordFactorMap hq k (a i) (decide (i = j))
    (graphDiscPiDomainEquiv
      (fun i : ι ↦ graphCliffordFactorPlanes (decide (i = j))) 0 i) z = _
  rw [(graphDiscPiDomainEquiv
    (fun i : ι ↦ graphCliffordFactorPlanes (decide (i = j)))).map_zero]
  change graphCliffordFactorMap hq k (a i) (decide (i = j)) 0 z = _
  rw [graphCliffordFactorMap_zero]
  by_cases h : i = j
  · subst i
    simp
  · simp [h]

end WholeProduct

section OriginalGraph

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The unchanged full graph Clifford boundary point. -/
def graphCliffordOriginalPoint (a : Dart E → Circle) : edgeStage (∅ : Finset E) :=
  ⟨fun d ↦ (roundDiscSphereEquatorPoint (a d)).val, by
    intro e
    simp only [Finset.notMem_empty, ↓reduceIte]
    intro b
    exact (roundDiscSphereEquatorPoint (a (e,b))).property⟩

/-- The constructed full native tube is centred on the exact existing
hemisphere insertion in the original graph stage, without changing its
constant graph coordinates or replacing the full class by a degree. -/
theorem graphCliffordDiscMap_zero_originalInsertion (hq : 2 < q) (e : E) (b k : Bool)
    (a : Dart E → Circle) (z : ℂ) :
    graphCliffordDiscMap hq (e,b) k a 0 z =
      TopPair.Hom.fst (graphStageEquatorFactor (∅ : Finset E) e
        (Finset.notMem_empty e) b (graphCliffordOriginalPoint a))
        (EquatorDisc.standard k (graphCliffordHemispherePhase k (a (e,b))) z) := by
  rw [graphStageEquatorFactor_apply, graphCliffordDiscMap_zero]
  rfl

omit [Fintype E] [DecidableEq E] in
/-- Every original full Clifford boundary point has its original
coordinatewise phase presentation. -/
theorem graphCliffordOriginalPoint_surjective :
    Surjective (graphCliffordOriginalPoint (E := E)) := by
  intro p
  have h (d : Dart E) : ∃ a : Circle, (roundDiscSphereEquatorPoint a).val = p.val d := by
    have hp : p.val d ∈ roundDiscSphereEquator := by
      have h := p.property d.1
      simp only [Finset.notMem_empty, ↓reduceIte] at h
      exact h d.2
    obtain ⟨a, ha⟩ := surjective_roundDiscSphereEquatorPoint ⟨p.val d, hp⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  choose a ha using h
  exact ⟨a, Subtype.ext (funext ha)⟩

omit [Fintype E] [DecidableEq E] in
/-- The phase retained by the actual graph hemisphere section agrees
with the one used by the constructed whole native tube. -/
theorem graphCliffordOriginalPoint_phase (e : E) (b k : Bool) (a : Dart E → Circle) :
    graphStageBoundaryPhase (∅ : Finset E) e (Finset.notMem_empty e) b k
      (graphCliffordOriginalPoint a) = graphCliffordHemispherePhase k (a (e,b)) := by
  apply Subtype.ext
  change hemisphereChart k (OnePoint.homeomorphSphere.symm
    ((roundDiscSphereEquatorPoint (a (e,b))).val)) = _
  have he : (roundDiscSphereEquatorPoint (a (e,b))).val = S (a (e,b) : ℂ) :=
    roundRiemannSphere_apply (a (e,b) : ℂ)
  rw [he, OnePoint.homeomorphSphere.symm_apply_apply]
  cases k <;> simp [hemisphereChart, graphCliffordHemispherePhase]

/-- The complete zero map is the existing actual smooth holomorphic
graph standard disc, so its original full class and mark are retained. -/
theorem graphCliffordDiscMap_zero_standardDisc (hq : 2 < q) (e : E) (b k : Bool)
    (a : Dart E → Circle) :
    graphCliffordDiscMap hq (e,b) k a 0 =
      (graphStageRoundStandardDisc (∅ : Finset E) e (Finset.notMem_empty e) b k
        (graphCliffordOriginalPoint a)).val := by
  funext z
  rw [graphStageRoundStandardDisc_map, graphCliffordOriginalPoint_phase]
  exact graphCliffordDiscMap_zero_originalInsertion hq e b k a z

/-- At every original whole graph Clifford boundary point and in each
of its original hemisphere classes there is a literal completed native
tube centred on the prescribed actual marked standard disc. -/
theorem exists_graphCliffordDiscTube_at_originalPoint (hq : 2 < q)
    (e : E) (b k : Bool) (p : edgeStage (∅ : Finset E)) :
    ∃ (a : Dart E → Circle) (U core : Set (GraphCliffordDiscDomain (q := q) (e,b))),
      graphCliffordOriginalPoint a = p ∧
      IsOpen U ∧ 0 ∈ core ∧ core ⊆ U ∧ U ⊆ closure core ∧
      graphCliffordDiscMap hq (e,b) k a 0 =
        (graphStageRoundStandardDisc (∅ : Finset E) e (Finset.notMem_empty e) b k p).val ∧
      TubularChartRealization (I := sphereProductModel (Dart E)) closedDisc μ (q : ℝ≥0∞) jet
        (ContinuousLinearMap.id ℝ _) W(graphCliffordDiscPlanes (e,b)).subtypeL
        (fun _ ↦ (0 : D)) U core (graphCliffordDiscMap hq (e,b) k a) := by
  obtain ⟨a, rfl⟩ := graphCliffordOriginalPoint_surjective p
  obtain ⟨U, core, hU, h0, hC, hD, hT⟩ := exists_graphCliffordDiscTube hq (e,b) k a
  exact ⟨a, U, core, rfl, hU, h0, hC, hD,
    graphCliffordDiscMap_zero_standardDisc hq e b k a, hT⟩

end OriginalGraph

end JainFirst.NativeInterface.V2
