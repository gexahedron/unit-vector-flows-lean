module

public import JainFirst.Floer.GraphDiscEndpointGeometry
public import JainFirst.Floer.GraphStageDiscActiveMarkedFactor
public import JainFirst.Floer.GraphDiscNativeEvaluation
import all JainFirst.Floer.GraphDiscNativeEvaluation
import all JainFirst.Floer.GraphStageDiscActiveMarkedFactor
import all JainFirst.Floer.GraphDiscNativeMarkedSection
import all JainFirst.Floer.GraphDiscPhysicalOrbit

/-! Retain the physical endpoint clauses when attaching the original
Unit-edge zero chart. The intrinsic evaluation and endpoint geometry
remain on the same restricted section and original quotient witness. -/

public noncomputable section

open Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance graphActiveDiscEndpointStageAttachmentSubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

variable {E : Type} [Fintype E] [DecidableEq E]
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "J₂" => discProductStructure TiltedTorus.sphereStructure TiltedTorus.sphereStructure

/-- Restriction attaches a genuine original quotient germ to precisely
the physical pair section from which its nonlinear zeros were taken. -/
theorem exists_graphStageDiscActiveIntrinsicEndpointFactor_of_chart
    (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool) (p₀ : edgeStage s)
    (P : ℂ → Submodule ℝ (F × F)) (centre : ℂ → UnitSphere × UnitSphere)
    (hP : P = graphStageEquatorPairPlanes e b e)
    (hc : centre = fun z ↦ ((graphStageRoundStandardDisc s e he b k p₀).val z (e, false),
      (graphStageRoundStandardDisc s e he b k p₀).val z (e, true)))
    (d : GraphDiscPhysicalSlicedSection (p := (q : ℝ≥0∞)) P J₂ centre
      (roundDiscSphereEquator ×ˢ roundDiscSphereEquator) 4)
    (B : BraneData ((𝓡 2).prod (𝓡 2)) (UnitSphere × UnitSphere))
    (hd : GraphDiscEndpointGeometry B d.toGraphDiscSection)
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
      Nonempty (GraphDiscNativeEvaluation (X := a.normalization.slice.ker) ((𝓡 1).prod (𝓡 1))
        (Prod.map (fun z : Circle ↦ (roundDiscSphereEquatorPoint z).val)
          (fun z : Circle ↦ (roundDiscSphereEquatorPoint z).val))
        (Subtype.val ⁻¹' a.U) (fun x z ↦ a.map x.val z)
        (a.linearization.comp a.normalization.slice.ker.subtypeL)) ∧
      GraphDiscEndpointGeometry B a.toGraphDiscSection := by
  subst P
  subst centre
  let Z := {x : d.normalization.slice.ker // d.residual x.val = 0}
  let π : Z → RealCompactDiscW1p (p := (q : ℝ≥0∞)) (graphStageEquatorPairPlanes e b e) :=
    fun x ↦ x.val.val
  have hπ : IsInducing π :=
    (Topology.IsInducing.subtypeVal (t := d.normalization.slice.ker.carrier)).comp
      (Topology.IsInducing.subtypeVal (t := {x : d.normalization.slice.ker | d.residual x.val = 0}))
  obtain ⟨O, hO, hOC⟩ := hπ.isOpen_iff.1 α.open_source
  have hO₀ : (0 : RealCompactDiscW1p (p := (q : ℝ≥0∞)) (graphStageEquatorPairPlanes e b e)) ∈ O :=
    (Set.ext_iff.1 hOC (⟨0, d.residual_zero⟩ : Z)).2 hα₀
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
  refine ⟨a, ⟨ev.restrictBase (Subtype.val ⁻¹' a.U)
    (a.open_U.preimage continuous_subtype_val) (a.core_subset a.zero_core)⟩, ?_⟩
  refine ⟨fun x hx ↦ hd.boundary_tangent x hx.2,
    fun x hx ↦ hd.state_variation x hx.2, ?_⟩
  obtain ⟨C₀, hC₀, hbound⟩ := hd.frame_bounds
  exact ⟨C₀, hC₀, fun x hx ↦ hbound x hx.2⟩

end JainFirst.NativeInterface.V2
