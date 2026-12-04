module

public import JainFirst.Floer.GraphStageDiscClass
public import JainFirst.Native.TrineDiscEvaluationHomeomorph
import all JainFirst.Floer.V4.Cards.PotentialTorusModuli
import all JainFirst.Floer.GraphStageDiscClass
import all JainFirst.Floer.Disc

/-!
# Actual marked hemisphere sections at every graph edge stage

At an unreplaced dart, insert the actual smooth round hemisphere through
the prescribed point and keep every complementary coordinate fixed at that
same point. The whole integral class stays fixed as the point moves. This
gives a continuous section in the original compact-open map-and-mark
topology, without replacing the graph stage by an abstract product brane.
-/

public noncomputable section

open CategoryTheory Function Manifold Metric Set TauCeti Topology
open JainFirst.NativeInterface.V2
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer.V4

open JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {E : Type}

/-- Read the original inactive boundary coordinate in the selected
hemisphere chart; this is its actual unit phase. -/
def graphStageBoundaryPhase (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool)
    (p : edgeStage s) : Circle :=
  ⟨hemisphereChart k (OnePoint.homeomorphSphere.symm (p.val (e,b))),
    mem_sphere_zero_iff_norm.2 (norm_hemisphereChart_eq_one k
      (stageEquatorCoordinate_mapsTo s e he b p.property))⟩

private theorem boundaryCoordinate_mem_source (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p : edgeStage s) :
    OnePoint.homeomorphSphere.symm (p.val (e,b)) ∈ (hemisphereChart k).source := by
  rw [hemisphereChart_source, mem_compl_iff, mem_singleton_iff]
  intro h
  exact hemispherePole_notMem_equator (!k)
    (h ▸ stageEquatorCoordinate_mapsTo s e he b p.property)

/-- The phase varies continuously on the entire original graph stage. -/
theorem continuous_graphStageBoundaryPhase (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) : Continuous (graphStageBoundaryPhase s e he b k) := by
  apply Continuous.subtype_mk
  exact (hemisphereChart k).continuousOn_toFun.comp_continuous
    (OnePoint.homeomorphSphere.symm.continuous.comp
      ((continuous_apply (e,b)).comp continuous_subtype_val))
    (fun p ↦ boundaryCoordinate_mem_source s e he b k p)

/-- The selected scalar hemisphere passes through the actual coordinate
of the same original boundary point at source mark one. -/
theorem graphStageBoundaryPhase_eval (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p : edgeStage s) :
    OnePoint.homeomorphSphere
      (EquatorDisc.standard k (graphStageBoundaryPhase s e he b k p) 1) = p.val (e,b) := by
  rw [EquatorDisc.standard_apply, mul_one]
  change OnePoint.homeomorphSphere
    ((hemisphereChart k).symm
      (hemisphereChart k (OnePoint.homeomorphSphere.symm (p.val (e,b))))) = _
  rw [(hemisphereChart k).left_inv (boundaryCoordinate_mem_source s e he b k p),
    OnePoint.homeomorphSphere.apply_symm_apply]

private theorem standard_relClass (k : Bool) (c : Circle) :
    (EquatorDisc.standard k c).relClass = (EquatorDisc.standard k 1).relClass := by
  rw [eq_hemisphereDegree_zsmul_standard (EquatorDisc.standard k c).relClass]
  erw [EquatorDisc.hemisphereDegree_standard, EquatorDisc.hemisphereDegree_standard]
  cases k <;> simp

section Finite

variable [Fintype E] [DecidableEq E]

/-- Insert the actual smooth round hemisphere in the indicated original
inactive dart, preserving the original complementary boundary point. -/
def graphStageRoundStandardDisc (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool)
    (p : edgeStage s) :
    HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage s)
      (potentialProductStructure (Dart E)) := by
  let c := graphStageBoundaryPhase s e he b k p
  let U : ℂ → Dart E → OnePoint ℂ := fun z ↦
    Function.update (fun d ↦ OnePoint.homeomorphSphere.symm (p.val d)) (e,b)
      (EquatorDisc.standard k c z)
  have hc : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Dart E → ℂ) ∞ U := by
    rw [← pi_self_model ℂ ℂ (Dart E)]
    apply contMDiff_pi_iff.2
    intro d
    by_cases hd : d = (e,b)
    · subst d
      simp only [U, Function.update_self, EquatorDisc.standard_apply]
      exact (hemisphereChart_symm_smooth k).comp (contMDiff_const.mul contMDiff_id)
    · simpa only [U, Function.update_of_ne hd] using
        (contMDiff_const : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞
          (fun _ : ℂ ↦ OnePoint.homeomorphSphere.symm (p.val d)))
  have hr : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Dart E → ℂ) ∞ U := by
    simpa only [modelWithCornersSelf_restrictScalars] using hc.restrictScalars ℝ
  have hmap (z : ℂ) : (potentialSphereCoordinates (Dart E)).symm (U z) =
      TopPair.Hom.fst (graphStageEquatorFactor s e he b p)
        (EquatorDisc.standard k c z) := by
    funext d
    rw [potentialSphereCoordinates_symm_apply, graphStageEquatorFactor_apply]
    by_cases hd : d = (e,b)
    · subst d
      simp only [U, Function.update_self]
    · simp only [U, Function.update_of_ne hd, OnePoint.homeomorphSphere.apply_symm_apply]
  let u : Disc (sphereProductModel (Dart E)) (edgeStage s) :=
    { toFun := (potentialSphereCoordinates (Dart E)).symm ∘ U
      smooth := ((potentialSphereCoordinates (Dart E)).symm.contMDiff.comp hr).contMDiffOn
      boundary := fun z hz ↦ by
        rw [Function.comp_apply, hmap]
        exact (TopPair.Hom.snd (graphStageEquatorFactor s e he b p)
          ⟨EquatorDisc.standard k c z, (EquatorDisc.standard k c).boundary z hz⟩).property }
  refine ⟨u, potentialDisc_isHolomorphic_of_coordinates u ?_⟩
  have hcoord : potentialSphereCoordinates (Dart E) ∘ u = U := by
    funext z
    exact (potentialSphereCoordinates (Dart E)).apply_symm_apply (U z)
  rw [hcoord]
  exact (hc.mdifferentiable (by simp)).mdifferentiableOn

/-- The physical representative is the literal original insertion map. -/
theorem graphStageRoundStandardDisc_map (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p : edgeStage s) (z : ℂ) :
    (graphStageRoundStandardDisc s e he b k p).val z =
      TopPair.Hom.fst (graphStageEquatorFactor s e he b p)
        (EquatorDisc.standard k (graphStageBoundaryPhase s e he b k p) z) := by
  funext d
  change (potentialSphereCoordinates (Dart E)).symm
    (Function.update (fun a ↦ OnePoint.homeomorphSphere.symm (p.val a)) (e,b)
      (EquatorDisc.standard k (graphStageBoundaryPhase s e he b k p) z)) d = _
  rw [potentialSphereCoordinates_symm_apply, graphStageEquatorFactor_apply]
  by_cases hd : d = (e,b)
  · subst d
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hd, OnePoint.homeomorphSphere.apply_symm_apply]

/-- The actual smooth representative retains the prescribed full integral
relative class, including the original constant complementary coordinates. -/
theorem graphStageRoundStandardDisc_relClass (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p : edgeStage s) :
    (graphStageRoundStandardDisc s e he b k p).val.relClass =
      graphStageDiscClass s e he b k p := by
  have hp : (graphStageRoundStandardDisc s e he b k p).val.pairMap =
      (EquatorDisc.standard k (graphStageBoundaryPhase s e he b k p)).pairMap ≫
        graphStageEquatorFactor s e he b p := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro z
    exact graphStageRoundStandardDisc_map s e he b k p (diskComplexParameter z)
  rw [Disc.relClass, hp, TopPair.singularHomologyMap_comp]
  change TopPair.singularHomologyMap (graphStageEquatorFactor s e he b p) Zₘ 2
    (EquatorDisc.standard k (graphStageBoundaryPhase s e he b k p)).relClass = _
  rw [standard_relClass]

/-- Source mark one evaluates to the original prescribed stage point. -/
theorem graphStageRoundStandardDisc_eval (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p : edgeStage s) :
    (graphStageRoundStandardDisc s e he b k p).val 1 = p.val := by
  rw [graphStageRoundStandardDisc_map, graphStageEquatorFactor_apply,
    graphStageBoundaryPhase_eval, Function.update_eq_self]

/-- An actual marked representative in one fixed original full class,
continuously parametrized by the entire original boundary stage. -/
def graphStageClassMarkedSection (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool)
    (p₀ p : edgeStage s) :
    MarkedDisc (potentialProductStructure (Dart E)) 1
      (graphStageDiscClass s e he b k p₀) where
  map := graphStageRoundStandardDisc s e he b k p
  class_eq := (graphStageRoundStandardDisc_relClass s e he b k p).trans
    (graphStageDiscClass_eq s e he b k p p₀)
  mark := ⟨fun _ ↦ ⟨1, by simp⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩

private theorem markedSection_mark (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ p : edgeStage s) :
    ((graphStageClassMarkedSection s e he b k p₀ p).mark 0 : ℂ) = 1 := rfl

@[simp] theorem graphStageClassMarkedSection_mark (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ p : edgeStage s) :
    ((graphStageClassMarkedSection s e he b k p₀ p).mark 0 : ℂ) = 1 :=
  markedSection_mark s e he b k p₀ p

/-- Evaluation is literally the same original stage point. -/
@[simp] theorem graphStageClassMarkedSection_eval (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ p : edgeStage s) :
    (graphStageClassMarkedSection s e he b k p₀ p).map.val.eval
      ((graphStageClassMarkedSection s e he b k p₀ p).mark 0) = p :=
  Subtype.ext (graphStageRoundStandardDisc_eval s e he b k p)

/-- Continuity holds in the original map-and-mark topology before taking
any conformal quotient. -/
theorem continuous_graphStageClassMarkedSection (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s) :
    Continuous (graphStageClassMarkedSection s e he b k p₀) := by
  apply continuous_induced_rng.2
  apply Continuous.prodMk _ continuous_const
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun x : edgeStage s × closedDisc ↦
    (graphStageRoundStandardDisc s e he b k x.1).val x.2)
  simp only [graphStageRoundStandardDisc_map, EquatorDisc.standard_apply]
  have hc : Continuous (fun x : edgeStage s × closedDisc ↦
      (hemisphereChart k).symm
        ((graphStageBoundaryPhase s e he b k x.1 : ℂ) * (x.2 : ℂ))) :=
    (mdifferentiable_hemisphereChart_symm k).continuous.comp
      (((continuous_subtype_val.comp (continuous_graphStageBoundaryPhase s e he b k)).comp
        continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
  simpa only [Function.comp_def] using
    (continuous_graphStageEquatorFactor_uncurry s e he b).comp (continuous_fst.prodMk hc)

end Finite

end JainFirst.Floer.V4
