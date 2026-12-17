module

public import JainFirst.Pairwise.NativeStageDegreeArea
public import JainFirst.Floer.V4.Cards.PotentialGeometry
public import JainFirst.EquatorTorusDisc
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.Pairwise.NativeGraphDegrees
import all TauCeti.Topology.Category.TopPair

/-!
# Actual round-disc projections for every graph edge stage

The literal two-coordinate projection at an edge is itself an actual stage
with one edge. Its relative class and original integer degree are exactly
the projected class and degree of the full graph disc. At an unreplaced
edge, each actual sphere coordinate gives the original holomorphic equator
disc and its two hemisphere degrees. No determinant-Maslov identification
is assumed or defined here.
-/

public noncomputable section

open CategoryTheory Classical Filter Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer.V4

open JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {E : Type} [Fintype E]

/-- The actual one-edge stage obtained by retaining the replacement state
of a specified graph edge. -/
def graphStageSingleEdge (s : Finset E) (e : E) : Finset Unit :=
  if e ∈ s then {()} else ∅

/-- Read the two original sphere coordinates at one graph edge. -/
def graphStageEdgePair (s : Finset E) (e : E) :
    stagePair s ⟶ stagePair (graphStageSingleEdge s e) :=
  TopPair.ofSubsetMap
    (TopCat.ofHom ⟨fun p d ↦ p (e, d.2),
      continuous_pi fun d ↦ continuous_apply (e, d.2)⟩)
    (by
      let : DecidableEq Unit := Classical.decEq Unit
      intro p hp a
      cases a
      change (if () ∈ graphStageSingleEdge s e then
        (p (e,true) : Vec3) = -(p (e,false) : Vec3)
        else ∀ b, (p (e,b) : Vec3) 2 = 0)
      by_cases he : e ∈ s
      · simpa [graphStageSingleEdge, he] using hp e
      · simpa [graphStageSingleEdge, he] using hp e)

/-- The literal edge projection of a smooth disc has the original
one-edge boundary constraint. -/
def graphStageEdgeDisc (s : Finset E) (e : E)
    (u : Disc (sphereProductModel (Dart E)) (edgeStage s)) :
    Disc (sphereProductModel (Dart Unit)) (edgeStage (graphStageSingleEdge s e)) where
  toFun z d := u z (e, d.2)
  smooth := contMDiffOn_pi_iff.2 fun _ ↦ contMDiff_apply.comp_contMDiffOn u.smooth
  boundary z hz :=
    (TopPair.Hom.snd (graphStageEdgePair s e) ⟨u z, u.boundary hz⟩).property

/-- The edge projection preserves the actual fixed round holomorphic
equation, not merely its topological disc class. -/
def graphStageEdgeHolomorphicDisc (s : Finset E) (e : E)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s)
      (potentialProductStructure (Dart E))) :
    HolomorphicDisc (sphereProductModel (Dart Unit))
      (edgeStage (graphStageSingleEdge s e)) (potentialProductStructure (Dart Unit)) := by
  refine ⟨graphStageEdgeDisc s e u.val, potentialDisc_isHolomorphic_of_coordinates _ ?_⟩
  rw [← pi_self_model ℂ ℂ (Dart Unit)]
  apply mdifferentiableOn_pi_iff.2
  intro d z hz
  have h := (potentialDisc_coordinates_holomorphic u z hz).mdifferentiableAt
    (isOpen_ball.mem_nhds hz)
  have hd : MDifferentiableAt 𝓘(ℂ, Dart E → ℂ) 𝓘(ℂ, ℂ)
      (fun p : Dart E → OnePoint ℂ ↦ p (e, d.2))
      (potentialSphereCoordinates (Dart E) (u.val z)) := by
    rw [← pi_self_model ℂ ℂ (Dart E)]
    exact mdifferentiableAt_apply
  exact (hd.comp z h).mdifferentiableWithinAt

/-- Projection preserves the complete integral relative disc class. -/
theorem graphStageEdgeDisc_relClass (s : Finset E) (e : E)
    (u : Disc (sphereProductModel (Dart E)) (edgeStage s)) :
    (graphStageEdgeDisc s e u).relClass =
      TopPair.singularHomologyMap (graphStageEdgePair s e) Zₘ 2 u.relClass := by
  have hp : (graphStageEdgeDisc s e u).pairMap = u.pairMap ≫ graphStageEdgePair s e := by
    apply TopPair.hom_ext_of_fst
    exact TopCat.ext fun _ ↦ rfl
  rw [Disc.relClass, hp, TopPair.singularHomologyMap_comp]
  rfl

omit [Fintype E] in
private theorem singleEdge_mem (s : Finset E) (e : E) (he : e ∈ s) :
    () ∈ graphStageSingleEdge s e := by simp [graphStageSingleEdge, he]

omit [Fintype E] in
private theorem singleEdge_notMem (s : Finset E) (e : E) (he : e ∉ s) :
    () ∉ graphStageSingleEdge s e := by simp [graphStageSingleEdge, he]

omit [Fintype E] in
private theorem edgePair_diagonal (s : Finset E) (e : E) (he : e ∈ s) :
    graphStageEdgePair s e ≫ stageDiagonalPairMap (graphStageSingleEdge s e) ()
      (singleEdge_mem s e he) = stageDiagonalPairMap s e he := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro p
  rfl

omit [Fintype E] in
private theorem edgePair_pole (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool) :
    graphStageEdgePair s e ≫ stagePolePairMap (graphStageSingleEdge s e) ()
      (singleEdge_notMem s e he) b k = stagePolePairMap s e he b k := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro p
  rfl

omit [Fintype E] in
/-- The original one-edge degree is exactly the original graph-edge
degree after the actual pair projection. -/
theorem graphStageEdgePair_degree (s : Finset E) (e : E)
    (B : ↥((stagePair s).singularHomology Zₘ 2)) :
    stageDegrees (graphStageSingleEdge s e)
      (TopPair.singularHomologyMap (graphStageEdgePair s e) Zₘ 2 B) () =
        stageDegrees s B e := by
  classical
  let : DecidableEq Unit := Classical.decEq Unit
  by_cases he : e ∈ s
  · have hc := singleEdge_mem s e he
    have hd : stageDiagonalDegree (graphStageSingleEdge s e) () hc
        (TopPair.singularHomologyMap (graphStageEdgePair s e) Zₘ 2 B) =
          stageDiagonalDegree s e he B := by
      change (TopPair.singularHomologyMap (graphStageEdgePair s e) Zₘ 2 ≫
        TopPair.singularHomologyMap (stageDiagonalPairMap (graphStageSingleEdge s e) () hc)
          Zₘ 2 ≫ diagonalRelativeDegree) B = _
      rw [← Category.assoc, ← TopPair.singularHomologyMap_comp, edgePair_diagonal]
      rfl
    change ((if h : () ∈ graphStageSingleEdge s e then
        (2 : ℤ) • (stageDiagonalDegree (graphStageSingleEdge s e) () h).hom else
        (stagePoleDegree (graphStageSingleEdge s e) () h false false).hom +
          (stagePoleDegree (graphStageSingleEdge s e) () h false true).hom +
          (stagePoleDegree (graphStageSingleEdge s e) () h true false).hom +
          (stagePoleDegree (graphStageSingleEdge s e) () h true true).hom)
          (TopPair.singularHomologyMap (graphStageEdgePair s e) Zₘ 2 B)) =
      ((if h : e ∈ s then (2 : ℤ) • (stageDiagonalDegree s e h).hom else
        (stagePoleDegree s e h false false).hom + (stagePoleDegree s e h false true).hom +
        (stagePoleDegree s e h true false).hom + (stagePoleDegree s e h true true).hom) B)
    rw [dite_eq_left hc, dite_eq_left he, LinearMap.smul_apply, LinearMap.smul_apply]
    exact congrArg ((2 : ℤ) • ·) hd
  · have hc := singleEdge_notMem s e he
    have hd (b k : Bool) : stagePoleDegree (graphStageSingleEdge s e) () hc b k
        (TopPair.singularHomologyMap (graphStageEdgePair s e) Zₘ 2 B) =
          stagePoleDegree s e he b k B := by
      change (TopPair.singularHomologyMap (graphStageEdgePair s e) Zₘ 2 ≫
        TopPair.singularHomologyMap (stagePolePairMap (graphStageSingleEdge s e) () hc b k)
          Zₘ 2 ≫ diagonalRelativeDegree) B = _
      rw [← Category.assoc, ← TopPair.singularHomologyMap_comp, edgePair_pole]
      rfl
    change ((if h : () ∈ graphStageSingleEdge s e then
        (2 : ℤ) • (stageDiagonalDegree (graphStageSingleEdge s e) () h).hom else
        (stagePoleDegree (graphStageSingleEdge s e) () h false false).hom +
          (stagePoleDegree (graphStageSingleEdge s e) () h false true).hom +
          (stagePoleDegree (graphStageSingleEdge s e) () h true false).hom +
          (stagePoleDegree (graphStageSingleEdge s e) () h true true).hom)
          (TopPair.singularHomologyMap (graphStageEdgePair s e) Zₘ 2 B)) =
      ((if h : e ∈ s then (2 : ℤ) • (stageDiagonalDegree s e h).hom else
        (stagePoleDegree s e h false false).hom + (stagePoleDegree s e h false true).hom +
        (stagePoleDegree s e h true false).hom + (stagePoleDegree s e h true true).hom) B)
    rw [dite_eq_right hc, dite_eq_right he]
    change stagePoleDegree (graphStageSingleEdge s e) () hc false false _ +
      stagePoleDegree (graphStageSingleEdge s e) () hc false true _ +
      stagePoleDegree (graphStageSingleEdge s e) () hc true false _ +
      stagePoleDegree (graphStageSingleEdge s e) () hc true true _ = _
    rw [hd, hd, hd, hd]
    rfl

/-- The projected smooth disc has exactly the selected graph-edge degree. -/
theorem graphStageEdgeDisc_degree (s : Finset E) (e : E)
    (u : Disc (sphereProductModel (Dart E)) (edgeStage s)) :
    stageDegrees (graphStageSingleEdge s e) (graphStageEdgeDisc s e u).relClass () =
      stageDegrees s u.relClass e := by
  rw [graphStageEdgeDisc_relClass, graphStageEdgePair_degree]

/-- An unreplaced graph dart of an actual round stage disc is an actual
holomorphic equator disc in the prescribed oriented sphere coordinates. -/
def graphStageEquatorDisc (s : Finset E) (e : E) (he : e ∉ s) (b : Bool)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s)
      (potentialProductStructure (Dart E))) : EquatorDisc where
  toFun z := potentialSphereCoordinates (Dart E) (u.val z) (e,b)
  continuousOn := (continuous_apply (e,b)).comp_continuousOn
    ((potentialSphereCoordinates (Dart E)).continuous.comp_continuousOn u.val.smooth.continuousOn)
  holomorphic := by
    intro z hz
    have hd := (potentialDisc_coordinates_holomorphic u z hz).mdifferentiableAt
      (isOpen_ball.mem_nhds hz)
    have hi : MDifferentiableAt 𝓘(ℂ, Dart E → ℂ) 𝓘(ℂ, ℂ)
        (fun p : Dart E → OnePoint ℂ ↦ p (e,b))
        (potentialSphereCoordinates (Dart E) (u.val z)) := by
      rw [← pi_self_model ℂ ℂ (Dart E)]
      exact mdifferentiableAt_apply
    exact (hi.comp z hd).mdifferentiableWithinAt
  boundary z hz := by
    rw [potentialSphereCoordinates_apply]
    exact stageEquatorCoordinate_mapsTo s e he b (u.val.boundary hz)

/-- The projected scalar equator disc has the original projected full
relative class. -/
theorem graphStageEquatorDisc_relClass (s : Finset E) (e : E) (he : e ∉ s) (b : Bool)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s)
      (potentialProductStructure (Dart E))) :
    (graphStageEquatorDisc s e he b u).relClass =
      TopPair.singularHomologyMap (stageEquatorPairMap s e he b) Zₘ 2 u.val.relClass := by
  have hp : (graphStageEquatorDisc s e he b u).pairMap =
      u.val.pairMap ≫ stageEquatorPairMap s e he b := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro z
    exact potentialSphereCoordinates_apply _ _
  rw [EquatorDisc.relClass, hp, TopPair.singularHomologyMap_comp]
  rfl

/-- Both nonnegative hemisphere degrees are the original stage pole
degrees of the same original full class. -/
theorem graphStageEquatorDisc_degree (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s)
      (potentialProductStructure (Dart E))) :
    hemisphereDegree k (graphStageEquatorDisc s e he b u).relClass =
      stagePoleDegree s e he b k u.val.relClass := by
  rw [graphStageEquatorDisc_relClass]
  exact ConcreteCategory.congr_hom (stageEquatorDegree_eq_stagePoleDegree s e he b k)
    u.val.relClass

end JainFirst.Floer.V4
