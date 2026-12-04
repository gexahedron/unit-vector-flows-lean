module

public import JainFirst.Floer.GraphStageDiscEvaluation
public import JainFirst.Floer.GraphStageDiscRegroup
public import JainFirst.Floer.RoundDiscProductConstantEquator
import all JainFirst.Floer.GraphStageDiscEvaluation
import all JainFirst.Floer.GraphStageDiscRegroup
import all JainFirst.Floer.GraphStageDiscProjection
import all JainFirst.Floer.GraphStageDiscClass
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.Floer.RoundDiscProductConstantEquator
import all TauCeti.Topology.Category.TopPair
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Original edge-stage factors and arbitrary moving-disc insertion

The actual stage support splits into its original two-sphere edge
supports.  Inserting an arbitrary holomorphic one-edge disc preserves
its original source map and mark; a literal diagram of original pair
maps identifies its full relative class.  These constructions do not
replace a supplied moving disc by a representative chosen by evaluation.
-/

public noncomputable section

open CategoryTheory Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Pairwise.GraphCoefficients
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E : Type} [DecidableEq E]

/-- The literal support of an original two-sphere graph edge. -/
def graphStageNativeEdgeSupport (s : Finset E) (j : E) :
    Set (UnitSphere × UnitSphere) :=
  {y | if j ∈ s then (y.2 : Vec3) = -(y.1 : Vec3)
    else y.1 ∈ roundDiscSphereEquator ∧ y.2 ∈ roundDiscSphereEquator}

private def stageBoundaryRead (s : Finset E) (p : edgeStage s) (j : E) :
    graphStageNativeEdgeSupport s j := by
  refine ⟨(p.val (j, false), p.val (j, true)), ?_⟩
  by_cases hj : j ∈ s
  · simpa only [graphStageNativeEdgeSupport, mem_ofPred_eq, ite_eq_left hj] using p.property j
  · have hp : ∀ b : Bool, (p.val (j,b) : Vec3) 2 = 0 := by
      simpa only [ite_eq_right hj] using p.property j
    simpa only [graphStageNativeEdgeSupport, mem_ofPred_eq, ite_eq_right hj,
      roundDiscSphereEquator] using And.intro (hp false) (hp true)

private def stageBoundaryWrite (s : Finset E)
    (x : (j : E) → graphStageNativeEdgeSupport s j) : edgeStage s := by
  refine ⟨fun d ↦ if d.2 then (x d.1).val.2 else (x d.1).val.1, ?_⟩
  intro j
  by_cases hj : j ∈ s
  · simpa only [graphStageNativeEdgeSupport, mem_ofPred_eq, ite_eq_left hj,
      Bool.false_eq_true, ite_false, ite_true] using (x j).property
  · rw [ite_eq_right hj]
    have hp : (x j).val.1 ∈ roundDiscSphereEquator ∧
        (x j).val.2 ∈ roundDiscSphereEquator := by
      simpa only [graphStageNativeEdgeSupport, mem_ofPred_eq, ite_eq_right hj] using (x j).property
    intro b
    cases b
    · exact hp.1
    · exact hp.2

/-- The original stage support has the actual product topology of its
edge supports, read by the original dart coordinates. -/
def graphStageNativeBoundaryHomeomorph (s : Finset E) :
    edgeStage s ≃ₜ ((j : E) → graphStageNativeEdgeSupport s j) where
  toFun := stageBoundaryRead s
  invFun := stageBoundaryWrite s
  left_inv p := by
    apply Subtype.ext
    funext ⟨j,b⟩
    cases b <;> rfl
  right_inv x := by
    funext j
    apply Subtype.ext
    rfl
  continuous_toFun := by
    apply continuous_pi
    intro j
    exact (((continuous_apply (j,false)).comp continuous_subtype_val).prodMk
      ((continuous_apply (j,true)).comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    rintro ⟨j,b⟩
    cases b
    · exact continuous_fst.comp (continuous_subtype_val.comp (continuous_apply j))
    · exact continuous_snd.comp (continuous_subtype_val.comp (continuous_apply j))

private theorem boundaryHomeomorph_val (s : Finset E) (p : edgeStage s) (j : E) :
    (graphStageNativeBoundaryHomeomorph s p j).val = (p.val (j,false), p.val (j,true)) := rfl

@[simp] theorem graphStageNativeBoundaryHomeomorph_val (s : Finset E)
    (p : edgeStage s) (j : E) :
    (graphStageNativeBoundaryHomeomorph s p j).val = (p.val (j,false), p.val (j,true)) :=
  boundaryHomeomorph_val s p j

private def singleEdgeBoundaryRead (s : Finset E) (e : E)
    (p : edgeStage (graphStageSingleEdge s e)) : graphStageNativeEdgeSupport s e := by
  refine ⟨(p.val ((),false), p.val ((),true)), ?_⟩
  by_cases he : e ∈ s
  · simpa [graphStageNativeEdgeSupport, graphStageSingleEdge, he] using p.property ()
  · have hp : ∀ b : Bool, (p.val ((),b) : Vec3) 2 = 0 := by
      simpa [graphStageSingleEdge, he] using p.property ()
    simpa [graphStageNativeEdgeSupport, he, roundDiscSphereEquator] using
      And.intro (hp false) (hp true)

private def singleEdgeBoundaryWrite (s : Finset E) (e : E)
    (p : graphStageNativeEdgeSupport s e) : edgeStage (graphStageSingleEdge s e) := by
  refine ⟨fun d ↦ if d.2 then p.val.2 else p.val.1, ?_⟩
  intro j
  cases j
  by_cases he : e ∈ s
  · simpa [graphStageNativeEdgeSupport, graphStageSingleEdge, he] using p.property
  · have hp : (p.val.1 : Vec3) 2 = 0 ∧ (p.val.2 : Vec3) 2 = 0 := by
      simpa [graphStageNativeEdgeSupport, he, roundDiscSphereEquator] using p.property
    simp only [graphStageSingleEdge, he, ite_false, Finset.notMem_empty]
    intro b
    cases b
    · exact hp.1
    · exact hp.2

/-- The one-edge support and the corresponding actual two-sphere
factor have the same topology and literal coordinates. -/
def graphStageNativeSingleEdgeBoundaryHomeomorph (s : Finset E) (e : E) :
    edgeStage (graphStageSingleEdge s e) ≃ₜ graphStageNativeEdgeSupport s e where
  toFun := singleEdgeBoundaryRead s e
  invFun := singleEdgeBoundaryWrite s e
  left_inv p := by apply Subtype.ext; funext ⟨j,b⟩; cases j; cases b <;> rfl
  right_inv p := by apply Subtype.ext; rfl
  continuous_toFun := (((continuous_apply ((),false)).comp continuous_subtype_val).prodMk
    ((continuous_apply ((),true)).comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    rintro ⟨j,b⟩
    cases b
    · exact continuous_fst.comp continuous_subtype_val
    · exact continuous_snd.comp continuous_subtype_val

private theorem singleEdgeBoundaryHomeomorph_val (s : Finset E) (e : E)
    (p : edgeStage (graphStageSingleEdge s e)) :
    (graphStageNativeSingleEdgeBoundaryHomeomorph s e p).val =
      (p.val ((),false), p.val ((),true)) := rfl

@[simp] theorem graphStageNativeSingleEdgeBoundaryHomeomorph_val (s : Finset E) (e : E)
    (p : edgeStage (graphStageSingleEdge s e)) :
    (graphStageNativeSingleEdgeBoundaryHomeomorph s e p).val =
      (p.val ((),false), p.val ((),true)) :=
  singleEdgeBoundaryHomeomorph_val s e p

/-- Projection of a genuine original stage point to its genuine
one-edge support. -/
def graphStageNativeEdgePoint (s : Finset E) (e : E) (p : edgeStage s) :
    edgeStage (graphStageSingleEdge s e) :=
  TopPair.Hom.snd (graphStageEdgePair s e) p

/-- Insert an actual one-edge sphere pair, retaining all other original
darts at the given original stage point. -/
def graphStageNativeEdgeFactor (s : Finset E) (e : E) (p : edgeStage s) :
    stagePair (graphStageSingleEdge s e) ⟶ stagePair s := by
  refine TopPair.ofSubsetMap (TopCat.ofHom
    ⟨fun q d ↦ if d.1 = e then q ((),d.2) else p.val d, ?_⟩) ?_
  · apply continuous_pi
    intro d
    by_cases hd : d.1 = e
    · simpa only [hd, ite_true] using (continuous_apply ((),d.2))
    · simpa only [hd, ite_false] using (continuous_const : Continuous (fun _ ↦ p.val d))
  · intro q hq
    change (fun d ↦ if d.1 = e then q ((),d.2) else p.val d) ∈ edgeStage s
    intro j
    by_cases hj : j = e
    · subst j
      by_cases he : e ∈ s
      · simpa [graphStageSingleEdge, he] using hq ()
      · simpa [graphStageSingleEdge, he] using hq ()
    · simpa only [hj, ite_false] using p.property j

@[simp] theorem graphStageNativeEdgeFactor_apply (s : Finset E) (e : E) (p : edgeStage s)
    (q : Dart Unit → UnitSphere) (d : Dart E) :
    TopPair.Hom.fst (graphStageNativeEdgeFactor s e p) q d =
      if d.1 = e then q ((),d.2) else p.val d := by
  simp only [graphStageNativeEdgeFactor, TopPair.ofSubsetMap_fst]
  rfl

/-- Inserting the original one-edge scalar hemisphere pair map is the
same original full-stage scalar insertion. -/
theorem graphStageNativeEdgeFactor_hemisphere (s : Finset E) (e : E) (he : e ∉ s)
    (b : Bool) (p : edgeStage s) :
    graphStageEquatorFactor (graphStageSingleEdge s e) ()
      (by simp [graphStageSingleEdge, he]) b (graphStageNativeEdgePoint s e p) ≫
        graphStageNativeEdgeFactor s e p = graphStageEquatorFactor s e he b p := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro q
  funext ⟨j,d⟩
  rw [TopPair.Hom.fst_comp, TopCat.comp_app]
  rw [graphStageNativeEdgeFactor_apply, graphStageEquatorFactor_apply,
    graphStageEquatorFactor_apply]
  by_cases hj : j = e
  · subst j
    simp only [ite_true]
    by_cases hd : d = b
    · subst d
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (by simp [hd]), Function.update_of_ne (by simp [hd])]
      rfl
  · rw [ite_eq_right hj, Function.update_of_ne (fun h ↦ hj (congrArg Prod.fst h))]

variable [Fintype E]

/-- The original smooth disc obtained by the literal one-edge insertion. -/
def graphStageNativeEdgeDisc (s : Finset E) (e : E) (p : edgeStage s)
    (u : Disc (sphereProductModel (Dart Unit)) (edgeStage (graphStageSingleEdge s e))) :
    Disc (sphereProductModel (Dart E)) (edgeStage s) where
  toFun z d := if d.1 = e then u z ((),d.2) else p.val d
  smooth := by
    apply contMDiffOn_pi_iff.2
    intro d
    by_cases hd : d.1 = e
    · simpa only [hd, ite_true, Function.comp_def] using contMDiff_apply.comp_contMDiffOn u.smooth
    · simpa only [hd, ite_false] using
        (contMDiffOn_const : ContMDiffOn 𝓘(ℝ,ℂ) (𝓡 2) ∞ (fun _ : ℂ ↦ p.val d) closedDisc)
  boundary z hz :=
    (TopPair.Hom.snd (graphStageNativeEdgeFactor s e p) ⟨u z, u.boundary hz⟩).property

/-- Original full relative homology is transported by the actual
one-edge inclusion pair map. -/
theorem graphStageNativeEdgeDisc_relClass (s : Finset E) (e : E) (p : edgeStage s)
    (u : Disc (sphereProductModel (Dart Unit)) (edgeStage (graphStageSingleEdge s e))) :
    (graphStageNativeEdgeDisc s e p u).relClass =
      TopPair.singularHomologyMap (graphStageNativeEdgeFactor s e p)
        (ModuleCat.of ℤ ℤ) 2 u.relClass := by
  have hp : (graphStageNativeEdgeDisc s e p u).pairMap =
      u.pairMap ≫ graphStageNativeEdgeFactor s e p := by
    apply TopPair.hom_ext_of_fst
    exact TopCat.ext fun _ ↦ rfl
  rw [Disc.relClass, hp, TopPair.singularHomologyMap_comp]
  rfl

private theorem stageNative_pi_self_model (𝕜 F ι : Type) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι] :
    ModelWithCorners.pi (fun _ : ι ↦ 𝓘(𝕜, F)) = 𝓘(𝕜, ι → F) := by
  ext1 <;> simp [ModelWithCorners.pi]

/-- The same inserted physical disc satisfies the fixed original
round product holomorphic equation. -/
def graphStageNativeEdgeHolomorphicDisc (s : Finset E) (e : E) (p : edgeStage s)
    (u : HolomorphicDisc (sphereProductModel (Dart Unit))
      (edgeStage (graphStageSingleEdge s e)) (potentialProductStructure (Dart Unit))) :
    HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s)
      (potentialProductStructure (Dart E)) := by
  refine ⟨graphStageNativeEdgeDisc s e p u.val, potentialDisc_isHolomorphic_of_coordinates _ ?_⟩
  rw [← stageNative_pi_self_model ℂ ℂ (Dart E)]
  apply mdifferentiableOn_pi_iff.2
  intro d
  by_cases hd : d.1 = e
  · intro z hz
    have h := (potentialDisc_coordinates_holomorphic u z hz).mdifferentiableAt
      (isOpen_ball.mem_nhds hz)
    have hi : MDifferentiableAt 𝓘(ℂ, Dart Unit → ℂ) 𝓘(ℂ, ℂ)
        (fun q : Dart Unit → OnePoint ℂ ↦ q ((),d.2))
        (potentialSphereCoordinates (Dart Unit) (u.val z)) := by
      rw [← stageNative_pi_self_model ℂ ℂ (Dart Unit)]
      exact mdifferentiableAt_apply
    simpa only [Function.comp_def, potentialSphereCoordinates_apply,
      graphStageNativeEdgeDisc, hd, ite_true] using (hi.comp z h).mdifferentiableWithinAt
  · simpa only [Function.comp_def, potentialSphereCoordinates_apply,
      graphStageNativeEdgeDisc, hd, ite_false] using
        (mdifferentiableOn_const : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
          (fun _ : ℂ ↦ OnePoint.homeomorphSphere.symm (p.val d)) openDisc)

/-- The inserted one-edge hemisphere has exactly the original full
stage class, independently of all fixed complementary coordinates. -/
theorem graphStageNativeEdgeDisc_class (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ p : edgeStage s)
    (u : Disc (sphereProductModel (Dart Unit)) (edgeStage (graphStageSingleEdge s e)))
    (hu : u.relClass = graphStageDiscClass (graphStageSingleEdge s e) ()
      (by simp [graphStageSingleEdge, he]) b k (graphStageNativeEdgePoint s e p₀)) :
    (graphStageNativeEdgeDisc s e p u).relClass = graphStageDiscClass s e he b k p₀ := by
  rw [graphStageNativeEdgeDisc_relClass, hu]
  rw [graphStageDiscClass_eq (graphStageSingleEdge s e) ()
    (by simp [graphStageSingleEdge, he]) b k
      (graphStageNativeEdgePoint s e p₀) (graphStageNativeEdgePoint s e p)]
  change (TopPair.singularHomologyMap
    (graphStageEquatorFactor (graphStageSingleEdge s e) ()
      (by simp [graphStageSingleEdge, he]) b (graphStageNativeEdgePoint s e p))
      (ModuleCat.of ℤ ℤ) 2 ≫
    TopPair.singularHomologyMap (graphStageNativeEdgeFactor s e p)
      (ModuleCat.of ℤ ℤ) 2) (EquatorDisc.standard k 1).relClass = _
  rw [← TopPair.singularHomologyMap_comp, graphStageNativeEdgeFactor_hemisphere]
  exact graphStageDiscClass_eq s e he b k p p₀

end JainFirst.NativeInterface.V2
