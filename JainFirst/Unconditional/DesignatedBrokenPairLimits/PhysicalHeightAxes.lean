module

public import JainFirst.Unconditional.OrdinaryStage.ChordFiniteness
public import JainFirst.Pairwise.TrinePrescribedArcs
public import JainFirst.Pairwise.NativeGraphCoefficientTopology
public import JainFirst.Floer.UnperturbedChords
import all JainFirst.Floer.V4.PairExistence.HeightPairFlow
import all JainFirst.Floer.V4.PairExistence.HeightHamiltonians

/-! Simultaneous certified chord finiteness excludes identically zero
height axes on every nonempty cubic graph. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff InnerProductSpace Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open Unconditional.OrdinaryStage Unconditional.PSS

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 240000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {a : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}

/-- If all axes were zero, the original generic test pair at the empty
stage would contain a circle of stationary chords. -/
theorem nonzero_original_height_axes [Nonempty V]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (P : OrdinaryStageFamily G φ a F aL) : ∃ d,a d ≠ 0 := by
  classical
  by_contra! h
  let A := mixedStageRoundData a
  have hH : ∀ t x,A.hamiltonian (t,x) = 0 := by
    intro t x
    unfold A mixedStageRoundData sphereHeightStripData
    change sphereProductHeight a x = 0
    simp [sphereProductHeight,h,sphereHeightComponent]
  let s : Finset E := ∅
  let T := HamiltonianChord A G.vertexConstraint (edgeStage s)
  have hFin := finite_chords_of_nondegenerate_endpoints
    (I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ,Fin 3 → ℝ))) (I₁ := nativeStageModel s)
    A (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
    (vertexBraneParam G φ) (nativeStageParam s)
    (contMDiff_vertexBraneParam G φ).continuous (contMDiff_nativeStageParam s).continuous
    (P.axes_generic s)
  rw [range_vertexBraneParam G φ,range_nativeStageParam s] at hFin
  let : Finite T := hFin
  let C := Icc (0 : ℝ) Real.pi
  let P₀ (t : C) : TrineLevel := ⟨circleMap false (axisPoint t),
    (trineMomentCoordinates_eq_zero_iff _).2 (circleMap_axisPoint_boundaries false t).1⟩
  let x (t : C) : Dart E → UnitSphere := GraphCoefficients.vertexAssembly G φ (fun _ ↦ P₀ t)
  have hL (t : C) : x t ∈ G.vertexConstraint := GraphCoefficients.vertexAssembly_mem G φ _
  have hR (t : C) : x t ∈ edgeStage s := by
    rw [show s = ∅ from rfl,edgeStage_empty]
    intro d
    obtain ⟨⟨v,j⟩,rfl⟩ := (PSS.vertexDartEquiv G φ).surjective d
    change ((x t (φ v j).val : UnitSphere) : Vec3) 2 = 0
    rw [show x t (φ v j).val = trineSphereProjection j (P₀ t).val from
      GraphCoefficients.vertexAssembly_numbered G φ _ v j]
    have hj := (circleMap_axisPoint_boundaries false (t : ℝ)).2
    fin_cases j
    · exact hj.1
    · exact hj.2.1
    · exact hj.2.2
  let u (t : C) : T :=
    ⟨ContinuousMap.const _ (x t),hL t,hR t,contMDiff_const.contMDiffOn,by
      intro r _
      rw [show (fun y ↦ A.hamiltonian (r,y)) = fun _ ↦ 0 from funext (hH r),
        SmoothTwoForm.hamiltonianVectorField_const]
      change mfderiv 𝓘(ℝ) _ (fun _ : ℝ ↦ x t) r (1 : ℝ) = 0
      rw [mfderiv_const]
      rfl⟩
  have hi : Injective u := by
    intro t t' h
    let v : V := Classical.choice inferInstance
    have hh := congrArg (fun c : T ↦ ((c.val chordStart (φ v 0).val : UnitSphere) : Vec3) 0) h
    change ((x t (φ v 0).val : UnitSphere) : Vec3) 0 =
      ((x t' (φ v 0).val : UnitSphere) : Vec3) 0 at hh
    simp only [x,GraphCoefficients.vertexAssembly_numbered] at hh
    change (((circleMap false (axisPoint (t : ℝ))).1 : Vec3) 0) =
      (((circleMap false (axisPoint (t' : ℝ))).1 : Vec3) 0) at hh
    rw [circleMap_axisPoint_firstCoordinate,circleMap_axisPoint_firstCoordinate] at hh
    exact Subtype.ext (Real.strictAntiOn_cos.injOn t.property t'.property hh)
  let : Finite C := Finite.of_injective u hi
  exact (Icc.infinite Real.pi_pos : Infinite C).false

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.nonzero_original_height_axes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.nonzero_original_height_axes
