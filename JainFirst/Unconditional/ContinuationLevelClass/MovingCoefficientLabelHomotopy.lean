module

public import JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Geometry
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Literal graph-label retractions onto the common coefficient support

The common lower coefficient label allows the entire planar factor while
retaining the original moved compact factors. Vertical projection to a
continuous graph is therefore a continuous retraction of its literal
inclusion. The opposite composite is joined to the identity by vertical
interpolation, with the real coordinate and every compact factor fixed.

These are maps of the boundary-label spaces. They do not change a
continuation solution, its original analytic trace, or either end path.
The selected and relative-track corollaries obtain profile continuity
from their existing smoothness proofs.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer _root_.JainFirst.Pairwise
open Pairwise.GraphTrace Pairwise.NativeCylindricalReindex Pairwise.NativeCylindricalGraph
open Pairwise.NativeCylindricalBroken.Characters ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1100000

private def verticalPlanarHomotopy (prof : ℝ → ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  ⟨z.re, (1 - t) * prof z.re + t * z.im⟩

private theorem continuous_verticalPlanarHomotopy
    {prof : ℝ → ℝ} (hprof : Continuous prof) :
    Continuous (fun p : ℝ × ℂ ↦ verticalPlanarHomotopy prof p.1 p.2) := by
  have hre : Continuous (fun p : ℝ × ℂ ↦ p.2.re) :=
    Complex.continuous_re.comp continuous_snd
  have him : Continuous (fun p : ℝ × ℂ ↦ p.2.im) :=
    Complex.continuous_im.comp continuous_snd
  change Continuous (fun p : ℝ × ℂ ↦
    Complex.equivRealProdCLM.symm
      (p.2.re, (1 - p.1) * prof p.2.re + p.1 * p.2.im))
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (hre.prodMk (((continuous_const.sub continuous_fst).mul (hprof.comp hre)).add
      (continuous_fst.mul him)))

private theorem exists_graph_label_homotopyEquiv
    {N : Type} [TopologicalSpace N]
    (P : Set ((UnitSphere × UnitSphere) × N))
    (A : Set (CobordismFixedBoundaryAmbient N))
    (hA : ∀ z, z ∈ A ↔ (z.1.2, z.2) ∈ P)
    (prof : ℝ → ℝ) (hprof : Continuous prof) :
    ∃ e : ContinuousMap.HomotopyEquiv (cobordismFixedBoundaryLower prof P) A,
      e.toFun = ContinuousMap.inclusion
        (fun z (hz : z ∈ cobordismFixedBoundaryLower prof P) ↦ (hA z).2 hz.2) ∧
      e.invFun.comp (ContinuousMap.inclusion
        (fun z (hz : z ∈ cobordismFixedBoundaryLower prof P) ↦ (hA z).2 hz.2)) =
        ContinuousMap.id (cobordismFixedBoundaryLower prof P) ∧
      ∀ z : A, (e.invFun z).val =
        ((cobordismFixedPlanarParam prof z.val.1.1.re, z.val.1.2), z.val.2) := by
  let inc : C(cobordismFixedBoundaryLower prof P, A) :=
    ContinuousMap.inclusion (fun z hz ↦ (hA z).2 hz.2)
  have hPlan : Continuous (cobordismFixedPlanarParam prof) := by
    change Continuous (fun x : ℝ ↦ Complex.equivRealProdCLM.symm (x, prof x))
    exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk hprof)
  let ret : C(A, cobordismFixedBoundaryLower prof P) :=
    { toFun := fun z ↦
        ⟨((cobordismFixedPlanarParam prof z.val.1.1.re, z.val.1.2), z.val.2),
          ⟨⟨z.val.1.1.re, rfl⟩, (hA z.val).1 z.property⟩⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact ((hPlan.comp
          (Complex.continuous_re.comp continuous_subtype_val.fst.fst)).prodMk
            continuous_subtype_val.fst.snd).prodMk continuous_subtype_val.snd }
  have hRet : ret.comp inc = ContinuousMap.id (cobordismFixedBoundaryLower prof P) := by
    ext z : 1
    apply Subtype.ext
    change ((cobordismFixedPlanarParam prof z.val.1.1.re, z.val.1.2), z.val.2) = z.val
    have hz : cobordismFixedPlanarParam prof z.val.1.1.re = z.val.1.1 := by
      obtain ⟨x, hx⟩ := z.property.1
      rw [← hx]
      rfl
    exact Prod.ext (Prod.ext hz rfl) rfl
  let H : (inc.comp ret).Homotopy (ContinuousMap.id A) :=
    { toFun := fun p ↦
        ⟨((verticalPlanarHomotopy prof (p.1 : ℝ) p.2.val.1.1,
            p.2.val.1.2), p.2.val.2),
          (hA _).2 ((hA p.2.val).1 p.2.property)⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        have ht : Continuous (fun p : unitInterval × A ↦ (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hz : Continuous (fun p : unitInterval × A ↦ p.2.val.1.1) :=
          (continuous_subtype_val.comp continuous_snd).fst.fst
        exact (((continuous_verticalPlanarHomotopy hprof).comp (ht.prodMk hz)).prodMk
          (continuous_subtype_val.comp continuous_snd).fst.snd).prodMk
            (continuous_subtype_val.comp continuous_snd).snd
      map_zero_left := by
        intro z
        apply Subtype.ext
        change ((verticalPlanarHomotopy prof 0 z.val.1.1, z.val.1.2), z.val.2) =
          ((cobordismFixedPlanarParam prof z.val.1.1.re, z.val.1.2), z.val.2)
        simp [verticalPlanarHomotopy, cobordismFixedPlanarParam]
      map_one_left := by
        intro z
        apply Subtype.ext
        change ((verticalPlanarHomotopy prof 1 z.val.1.1, z.val.1.2), z.val.2) = z.val
        simp [verticalPlanarHomotopy] }
  refine ⟨⟨inc, ret, ?_, ⟨H⟩⟩, rfl, hRet, fun _ ↦ rfl⟩
  simpa only [hRet] using
    ContinuousMap.Homotopic.refl (ContinuousMap.id (cobordismFixedBoundaryLower prof P))

section ActualCoefficientLabels

variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  (a : Dart E → Vec3)

local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a
local notation "Track" prof:max => cobordismFixedBoundaryLower prof
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))

/-- The literal lower graph inclusion is a homotopy equivalence onto the
actual common coefficient label. Its retraction is an exact left inverse
and keeps the horizontal coordinate and all original compact factors. -/
theorem exists_physicalProfile_label_homotopyEquiv
    (prof : ℝ → ℝ) (hprof : Continuous prof) :
    ∃ e : ContinuousMap.HomotopyEquiv (Track prof) Low,
      e.toFun = ContinuousMap.inclusion
        (physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a prof) ∧
      e.invFun.comp (ContinuousMap.inclusion
        (physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a prof)) =
          ContinuousMap.id (Track prof) ∧
      ∀ z : Low, (e.invFun z).val =
        ((cobordismFixedPlanarParam prof z.val.1.1.re, z.val.1.2), z.val.2) := by
  have hLow (z : CylindricalTarget edge) :
      z ∈ Low ↔ (z.1.2, z.2) ∈
        compactSupport edge (originalMovedLower G hRef upper hUpper a) := by
    change assemble edge (z.1.2, z.2) ∈
        (movingCoefficientHeightImage hRef upper hUpper a '' G.vertexConstraint) ↔
      assemble edge (z.1.2, z.2) ∈ originalMovedLower G hRef upper hUpper a
    rw [originalMovedLower_eq_coefficientHeightImage]
  exact exists_graph_label_homotopyEquiv
    (compactSupport edge (originalMovedLower G hRef upper hUpper a))
    Low hLow prof hprof

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)

/-- Every original selected track slice has the same literal inclusion
and exact retraction, with profile continuity already discharged. -/
theorem exists_selectedTrack_label_homotopyEquiv (forward : Bool) (q : ChordInterval) :
    ∃ e : ContinuousMap.HomotopyEquiv
        (Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack
          G edge hRef upper hUpper W a forward q) Low,
      e.toFun = ContinuousMap.inclusion
        (selectedTrack_subset_movingCoefficientLower G edge hRef upper hUpper a W forward q) ∧
      e.invFun.comp (ContinuousMap.inclusion
        (selectedTrack_subset_movingCoefficientLower G edge hRef upper hUpper a W forward q)) =
          ContinuousMap.id (Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack
            G edge hRef upper hUpper W a forward q) ∧
      ∀ z : Low, (e.invFun z).val =
        ((cobordismFixedPlanarParam
          (Pairwise.NativeCylindricalSelectedComparison.movingProfile W forward q)
          z.val.1.1.re, z.val.1.2), z.val.2) := by
  exact exists_physicalProfile_label_homotopyEquiv G edge hRef upper hUpper a
    (Pairwise.NativeCylindricalSelectedComparison.movingProfile W forward q)
    (contDiff_cylindricalTestProfiles_moving W.C W.H
      (Pairwise.NativeCylindricalSelectedComparison.movingBoundaryClock forward q)).continuous

/-- Every slice of the literal finite-neck relative track has this same
retraction; no restriction on the neck or source point is added. -/
theorem exists_relativeTrack_label_homotopyEquiv
    (forward : Bool) (T : ℝ) (q : ChordInterval) :
    ∃ e : ContinuousMap.HomotopyEquiv
        (Pairwise.NativeRelativeContinuationMoving.lowerTrack
          G edge hRef upper hUpper W a forward T q) Low,
      e.toFun = ContinuousMap.inclusion
        (relativeTrack_subset_movingCoefficientLower
          G edge hRef upper hUpper a W forward T q) ∧
      e.invFun.comp (ContinuousMap.inclusion
        (relativeTrack_subset_movingCoefficientLower
          G edge hRef upper hUpper a W forward T q)) =
          ContinuousMap.id (Pairwise.NativeRelativeContinuationMoving.lowerTrack
            G edge hRef upper hUpper W a forward T q) ∧
      ∀ z : Low, (e.invFun z).val =
        ((cobordismFixedPlanarParam
          (Pairwise.NativeRelativeContinuationMoving.profile W forward T q)
          z.val.1.1.re, z.val.1.2), z.val.2) := by
  exact exists_physicalProfile_label_homotopyEquiv G edge hRef upper hUpper a
    (Pairwise.NativeRelativeContinuationMoving.profile W forward T q)
    (Pairwise.NativeRelativeContinuationMoving.profile_smooth W forward T q).continuous

end ActualCoefficientLabels

end JainFirst.Unconditional.ContinuationLevelClass

#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_physicalProfile_label_homotopyEquiv
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_selectedTrack_label_homotopyEquiv
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_relativeTrack_label_homotopyEquiv
