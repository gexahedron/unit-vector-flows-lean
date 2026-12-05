module

public import JainFirst.Floer.GraphStageDiscIntrinsicEvaluationAttachment
public import JainFirst.Floer.GraphRegroupingPhysicalClauses
public import JainFirst.Floer.GraphStageDiscIntrinsicEvaluationProduct
import all JainFirst.Floer.GraphDiscNativeEvaluation
import all JainFirst.Floer.GraphStageDiscActiveMarkedFactor
import all JainFirst.Floer.GraphDiscNativeMarkedSection
import all JainFirst.Floer.GraphDiscPhysicalOrbit

/-! Retain the supplied physical pair when attaching its original Unit-edge
marked quotient germ. The evaluation value is the one on that same pair;
the final whole-stage construction discharges it with the actual left/right
pair evaluation producers. This helper adds no whole-stage endpoint,
physical-geometry, or evaluation-rank premise. -/

public noncomputable section

open Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance graphRegroupingActiveGeometryStageSubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

private theorem sourceChart_exists_ambient_open
    {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (π : Z → X) (hπ : Topology.IsInducing π) (U : Set Z) (hU : IsOpen U) :
    ∃ O : Set X, IsOpen O ∧ π ⁻¹' O = U :=
  (hπ.isOpen_iff (s := U)).mp hU

variable {E : Type} [Fintype E] [DecidableEq E]
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "J₂" => discProductStructure TiltedTorus.sphereStructure TiltedTorus.sphereStructure

/-- The actual local restriction retains the map, frame, residual, full
operator and normalization of the supplied original physical pair. -/
theorem exists_graphRegroupingStageActiveRetainedIntrinsicFactor_of_chart
    (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool) (p₀ : edgeStage s)
    (d : GraphDiscPhysicalSlicedSection (p := (q : ℝ≥0∞)) (graphStageEquatorPairPlanes e b e) J₂
      (fun z ↦ ((graphStageRoundStandardDisc s e he b k p₀).val z (e, false),
        (graphStageRoundStandardDisc s e he b k p₀).val z (e, true)))
      (roundDiscSphereEquator ×ˢ roundDiscSphereEquator) 4)
    (ev : GraphDiscNativeEvaluation (X := d.normalization.slice.ker) ((𝓡 1).prod (𝓡 1))
      (Prod.map (fun z : Circle ↦ (roundDiscSphereEquatorPoint z).val)
        (fun z : Circle ↦ (roundDiscSphereEquatorPoint z).val))
      (Subtype.val ⁻¹' d.U) (fun x z ↦ d.map x.val z)
      (d.linearization.comp d.normalization.slice.ker.subtypeL))
    (α : OpenPartialHomeomorph {x : d.normalization.slice.ker // d.residual x.val = 0}
      (DiscModuli (potentialProductStructure (Dart Unit)) 1
        (graphStageNativeActiveClass s e he b k p₀)))
    (hα₀ : (⟨0, d.residual_zero⟩ : {x : d.normalization.slice.ker // d.residual x.val = 0}) ∈ α.source)
    (hαz : α ⟨0, d.residual_zero⟩ = Quotient.mk _ (graphStageActiveMarkedReference s e he b k p₀))
    (hα : ∀ x ∈ α.source,
      ∃ u : MarkedDisc (potentialProductStructure (Dart Unit)) 1
          (graphStageNativeActiveClass s e he b k p₀),
        u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
        EqOn (fun z ↦ (u.map.val z ((), false), u.map.val z ((), true)))
          (d.map x.val.val) closedDisc ∧ α x = Quotient.mk _ u) :
    ∃ a : GraphStageDiscActiveMarkedFactor (q := q) s e he b k p₀,
      a.map = d.map ∧ HEq a.frame d.frame ∧ a.U ⊆ d.U ∧ a.core ⊆ d.core ∧
      a.residual = d.residual ∧ a.linearization = d.linearization ∧
      a.normalization.slice = d.normalization.slice ∧
      Nonempty (GraphDiscNativeEvaluation (X := a.normalization.slice.ker) ((𝓡 1).prod (𝓡 1))
        (Prod.map (fun z : Circle ↦ (roundDiscSphereEquatorPoint z).val)
          (fun z : Circle ↦ (roundDiscSphereEquatorPoint z).val))
        (Subtype.val ⁻¹' a.U) (fun x z ↦ a.map x.val z)
        (a.linearization.comp a.normalization.slice.ker.subtypeL)) := by
  let Z := {x : d.normalization.slice.ker // d.residual x.val = 0}
  let π : Z → RealCompactDiscW1p (p := (q : ℝ≥0∞)) (graphStageEquatorPairPlanes e b e) :=
    fun x ↦ x.val.val
  have hπ : IsInducing π :=
    (Topology.IsInducing.subtypeVal (t := d.normalization.slice.ker.carrier)).comp
      (Topology.IsInducing.subtypeVal (t := {x : d.normalization.slice.ker | d.residual x.val = 0}))
  obtain ⟨O, hO, hOC⟩ := sourceChart_exists_ambient_open
    (X := RealCompactDiscW1p (p := (q : ℝ≥0∞)) (graphStageEquatorPairPlanes e b e))
    (Z := Z) π hπ (show Set Z from α.source)
    (show IsOpen (show Set Z from α.source) from α.open_source)
  let x₀ : Z := ⟨0, d.residual_zero⟩
  have hx₀ : x₀ ∈ π ⁻¹' O := by
    rw [hOC]
    exact hα₀
  have hπ₀ : π x₀ = (0 : RealCompactDiscW1p (p := (q : ℝ≥0∞))
      (graphStageEquatorPairPlanes e b e)) := rfl
  have hO₀ : (0 : RealCompactDiscW1p (p := (q : ℝ≥0∞))
      (graphStageEquatorPairPlanes e b e)) ∈ O := by
    change π x₀ ∈ O at hx₀
    rwa [hπ₀] at hx₀
  let U' := O ∩ d.U
  have hU' : IsOpen U' := hO.inter d.open_U
  have h0' : 0 ∈ U' := ⟨hO₀, d.core_subset d.zero_core⟩
  let d' := d.restrictOpen U' hU' h0' inter_subset_right
  let C := α.restrOpen (π ⁻¹' d.U) (d.open_U.preimage hπ.continuous)
  have hsrc : C.source = {x : Z | x.val.val ∈ U'} := by
    ext x
    change (x ∈ α.source ∧ π x ∈ d.U) ↔ _
    rw [← hOC]
    rfl
  let a : GraphStageDiscActiveMarkedFactor (q := q) s e he b k p₀ := {
    toGraphDiscPhysicalSlicedSection := d'
    zeroChart := C
    zeroChart_source := hsrc
    zeroChart_at_zero := hαz
    zeroChart_physical := fun x hx ↦ hα x hx.1 }
  refine ⟨a, rfl, HEq.rfl, inter_subset_right, inter_subset_right, rfl, rfl, rfl, ?_⟩
  exact ⟨ev.restrictBase (Subtype.val ⁻¹' a.U)
    (a.open_U.preimage continuous_subtype_val) (a.core_subset a.zero_core)⟩


/-- The factor-level physical certificate follows the SAME pair through
its retained local marked attachment. The final stage producer supplies
this certificate from actual scalar factors and the literal product. -/
theorem graphRegroupingStageActive_geometry_of_retained
    (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool) (p₀ : edgeStage s)
    (d : GraphDiscPhysicalSlicedSection (p := (q : ℝ≥0∞)) (graphStageEquatorPairPlanes e b e) J₂
      (fun z ↦ ((graphStageRoundStandardDisc s e he b k p₀).val z (e, false),
        (graphStageRoundStandardDisc s e he b k p₀).val z (e, true)))
      (roundDiscSphereEquator ×ˢ roundDiscSphereEquator) 4)
    (a : GraphStageDiscActiveMarkedFactor (q := q) s e he b k p₀)
    (brane : BraneData ((𝓡 2).prod (𝓡 2)) (UnitSphere × UnitSphere))
    (hmap : a.map = d.map) (hframe : HEq a.frame d.frame)
    (hU : a.U ⊆ d.U) (hcore : a.core ⊆ d.core)
    (Γ : GraphRegroupingPhysicalClauses brane
      d.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection) :
    GraphRegroupingPhysicalClauses brane
      a.toGraphDiscPhysicalSlicedSection.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection := by
  have hf : a.frame = d.frame := eq_of_heq hframe
  refine ⟨?_, ?_, ?_⟩
  · intro x hx z hz v
    change a.frame x z v ∈ graphStageEquatorPairPlanes e b e z ↔
      brane.TangentAt (a.map x z) v
    have hm := congrFun (congrFun hmap x) z
    have hfr := congrFun (congrFun hf x) z
    rw [hfr, hm]
    exact Γ.boundary_tangent x (hcore hx) z hz v
  · intro x hx ξ v hξ hraw z hz
    have hm : (fun t : ℝ ↦ a.map (x + t • v) z) =
        (fun t : ℝ ↦ d.map (x + t • v) z) := by
      funext t
      exact congrFun (congrFun hmap (x + t • v)) z
    have hfr := congrFun (congrFun hf x) z
    change HasMFDerivAt 𝓘(ℝ) ((𝓡 2).prod (𝓡 2))
      (fun t : ℝ ↦ a.map (x + t • v) z) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((a.frame x z).symm (ξ z) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
        ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    rw [hm, hfr]
    exact Γ.state_variation x (hcore hx) ξ v hξ hraw z hz
  · obtain ⟨C, hC, hbound⟩ := Γ.frame_bounds
    refine ⟨C, hC, fun x hx z hz v ↦ ?_⟩
    change ‖a.frame x z v‖ ≤ C * ‖tangentSpaceCastModel ((𝓡 2).prod (𝓡 2))
      (a.map x z) v‖ ∧
      ‖tangentSpaceCastModel ((𝓡 2).prod (𝓡 2)) (a.map x z) v‖ ≤ C * ‖a.frame x z v‖
    have hm := congrFun (congrFun hmap x) z
    have hfr := congrFun (congrFun hf x) z
    rw [hfr, hm]
    exact hbound x (hU hx) z hz v

end JainFirst.NativeInterface.V2
