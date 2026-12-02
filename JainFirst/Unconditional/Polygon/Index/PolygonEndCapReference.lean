module

public import JainFirst.Unconditional.Polygon.Index.PolygonEndRotationCap
import all JainFirst.Unconditional.Polygon.Index.PolygonEndRotationCap
import all JainFirst.Unconditional.Polygon.Index.ChordCapGeometry
import all JainFirst.Unconditional.Polygon.Index.ReferenceChordCaps
import all JainFirst.Floer.Cards.ClassInvariant3Collars

/-! Compare the selected polygon cap with the physical height cap. -/

public noncomputable section

open Complex Filter Function Manifold Matrix Metric Set TauCeti WithLp
open scoped BigOperators ContDiff Manifold MatrixGroups Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

namespace JainFirst.Unconditional.Polygon.Index

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Degree JainFirst.Unconditional.Polygon.Caps.Excision
  JainFirst.Unconditional.Polygon.Centre


section ExtendPolygonGauge

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "rk" => Fintype.card Dt
local notation "J₀" => potentialProductStructure Dt
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt
local notation "P" => Dt → UnitSphere
local notation "Iₛ" => sphereProductModel Dt
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Sq" => (ChordInterval × ChordInterval)

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "Dₐ" => FloerGeometry.polygonData (selectedGeometry G φ a) n X d₀.val
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val
local notation "Rh" => harmonicAffineEndRadii d₀.val hn
local notation "Q" => FloerGeometry.expand (selectedGeometry G φ a) n X d₀.val
local notation "B" i:max => FloerGeometry.stripDataAtEnd (Base) X i
local notation "XL" i:max => Fin.cases (X 0) (fun j ↦ X (Fin.castSucc j)) i
local notation "XU" i:max => Fin.cases (X (Fin.last n)) (fun j ↦ X (Fin.succ j)) i
set_option quotPrecheck false in
local notation "hσ" => (sphereProductForm_isSymplectic Dt).isNondegenerate
local notation "Y" => Fibre →L[ℝ] (Fin rk → ℂ)
local notation "p₀" => u.toFun 0

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)
variable (U : FilledPolygon ((selectedGeometry G φ a).expand n X d₀.val)
  ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z))

/-- Reversal of an output cap reverses the graph plane without changing its image. -/
private theorem capPathReverse_plane {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Ω : SymplecticForm W} {J : AlmostComplexStructure W} {Lₛ Lₑ : Submodule ℝ W}
    (γ : CapPath Ω J Lₛ Lₑ) (s : ℝ) : (capPathReverse γ).plane s = γ.plane (-s) := by
  rw [CapPath.plane, capPathReverse_frame, map_clm_comp, capPath_map_frameInv_one, CapPath.plane]

@[expose] def selectedGraphCaps : SelectedCapPaths M :=
  ⟨capPathReverse ((selectedChordCapModel G φ M 0).graphCap),
    fun j ↦ (selectedChordCapModel G φ M j.succ).graphCap⟩

private def selectedHeightCap (i : Fin (n + 1)) :=
  (selectedChordCapModel G φ M i).toHeight (selectedStripDataAtEnd_hamiltonian (G := G) (φ := φ) X i)

/-- The selected cap parameter is forward Hamiltonian time for inputs and
reversed Hamiltonian time for the output. -/
private theorem selectedGraphCaps_plane_eq (i : Fin (n + 1)) (t : ChordInterval) :
    (excisionCapStart M i).map (selectedCapPathFrame M (selectedGraphCaps M) i (chordCapTime t)).toLinearMap =
      (selectedHeightCap M i).graphCap.plane (chordCapTime (geometricEndTime i t)) := by
  cases i using Fin.cases with
  | zero =>
    change (capPathReverse ((selectedChordCapModel G φ M 0).graphCap)).plane (chordCapTime t) = _
    rw [capPathReverse_plane]
    have he : geometricEndTime (0 : Fin (n + 1)) t = chordParameter (1 - (t : ℝ)) := by
      change reflectedChordParameter t = chordParameter (1 - (t : ℝ))
      exact (projIcc_of_mem zero_le_one (reflectedChordParameter t).property).symm
    rw [he, chordCapTime_reverse]
    rfl
  | succ j =>
    simp only [geometricEndTime, Fin.succ_ne_zero, ↓reduceIte]
    unfold selectedHeightCap ChordCapModel.toHeight ChordCapModel.graphCap
    rfl

include U in
/-- Pulling the cap chart frame back through the filled rotation yields the
literal forward chord transport used for the common determinant section. -/
private theorem geometricCapReadout_inverse_eq (R : C(closedDisc, Dt → SO₃))
    (hR : ∀ w : closedDisc, TiltedTorus.productRotation (R w) (u.toFun 0) = U.map w)
    (i : Fin (n + 1)) (t : ChordInterval) (v : Fibre) :
    let t' := geometricEndTime i t
    let m := selectedHeightCap M i
    let g := roundGraphHeightChordOfSameHamiltonian G φ (XL i) (XU i) (B i)
      (selectedStripDataAtEnd_hamiltonian (G := G) (φ := φ) X i) (selectedEndChord M i)
    let C := (partialChartFrame m.chart (g.val chordStart) m.mem_source).symm
    let H := roundGraphHeightPairData G φ (XL i) (XU i)
    let Rot := graphPolygonRotationTangent p₀ (R ((Q).endBoundary i t))
    (geometricCapReadout M R i t).inverse v =
      Rot.symm (chordFlowTangentTransport H hσ (g.val chordStart) (t' : ℝ) (C v)) := by
  dsimp only
  let t' := geometricEndTime i t
  let m := selectedHeightCap M i
  let g := roundGraphHeightChordOfSameHamiltonian G φ (XL i) (XU i) (B i)
    (selectedStripDataAtEnd_hamiltonian (G := G) (φ := φ) X i) (selectedEndChord M i)
  let C := partialChartFrame m.chart (g.val chordStart) m.mem_source
  let H := roundGraphHeightPairData G φ (XL i) (XU i)
  let R' := R ((Q).endBoundary i t)
  let S := reverseHeightRotation (G := G) (φ := φ) (X := X) i t
  let T := chordFlowTangentTransport H hσ (g.val chordStart) (t' : ℝ)
  let Rot := graphPolygonRotationTangent p₀ R'
  let r := reverseHeightReadout (G := G) (φ := φ) (a := a) (X := X) (d₀ := d₀) R i (0,t)
  let y := TiltedTorus.productRotation r p₀
  let ψ := selectedEndChart M i
  let df (p : P) : Fibre →L[ℝ] Fibre := mfderiv Iₛ 𝓘(ℝ, Fibre) ψ p
  let dFlow (f : P → P) (p : P) : Fibre →L[ℝ] Fibre := mfderiv Iₛ Iₛ f p
  have he : r = fun j ↦ S j * R' j := by
    funext j
    change S j * R ((Q).endCollar i (0,t)) j = S j * R' j
    rw [(Q).endCollar_zero]
  have hRp : TiltedTorus.productRotation R' p₀ = g.val t' := by
    change TiltedTorus.productRotation (R ((Q).endBoundary i t)) p₀ = (selectedEndChord M i).val t'
    rw [hR, filledMap_end_eq_chord M U i t]
  have hy : y = g.val chordStart := rotationAtEndChord M U R hR i t
  have hySrc : y ∈ ψ.source := by
    rw [hy]
    exact (selectedEndChord_spec M i).1
  have hFlow : (TiltedTorus.productRotation S : P → P) = chordFlow H t' 0 := by
    have hh := funext (chordFlow_congr_hamiltonian' (B i) H
      (selectedStripDataAtEnd_hamiltonian (G := G) (φ := φ) X i) t' 0)
    exact (reverseHeightRotation_eq_flow i t).trans hh
  have hChart : (partialChartFrame ψ y hySrc).toContinuousLinearMap = C.toContinuousLinearMap := by
    calc
      _ = df y := partialChartFrame_toContinuousLinearMap ψ y hySrc
      _ = df (g.val chordStart) := congrArg df hy
      _ = _ := (partialChartFrame_toContinuousLinearMap m.chart (g.val chordStart) m.mem_source).symm
  have hDerivative (v' : Fibre) : graphPolygonRotationTangent p₀ r v' = T.symm (Rot v') := by
    have hRot : dFlow (TiltedTorus.productRotation S) (TiltedTorus.productRotation R' p₀) (Rot v') =
        graphPolygonRotationTangent p₀ (fun j ↦ S j * R' j) v' :=
      rotationTangent_comp p₀ S R' v'
    rw [he, ← hRot, hFlow, hRp]
    have ht := chordFlowTangentTransport_symm_apply H hσ (g.val chordStart) (t' : ℝ) (Rot v')
    change T.symm (Rot v') = dFlow (chordFlow H t' 0) (chordFlow H 0 t' (g.val chordStart)) (Rot v') at ht
    rw [chord_eq_flow H hσ g t'] at ht
    exact ht.symm
  have hRead (v' : Fibre) : geometricCapReadout M R i t v' = C (T.symm (Rot v')) := by
    calc
      _ = partialChartFrame ψ y hySrc (graphPolygonRotationTangent p₀ r v') :=
        physicalRotationChartFrame_apply p₀ ψ r hySrc v'
      _ = C (graphPolygonRotationTangent p₀ r v') :=
        congrArg (fun A : Fibre →L[ℝ] Fibre ↦ A (graphPolygonRotationTangent p₀ r v')) hChart
      _ = _ := congrArg C (hDerivative v')
  have hInv := geometricCapReadout_invertible M U R hR i t
  apply hInv.injective
  rw [hInv.self_apply_inverse, hRead]
  change v = C (T.symm (Rot (Rot.symm (T (C.symm v)))))
  rw [Rot.apply_symm_apply, T.symm_apply_apply, C.apply_symm_apply]

include U in
/-- The end planes of the selected graph cap, in the filled rotation frame,
have the same complex rays as the common physical height cap. -/
theorem geometricCapPlane_eq_reference (R : C(closedDisc, Dt → SO₃))
    (hR : ∀ w : closedDisc, TiltedTorus.productRotation (R w) (u.toFun 0) = U.map w)
    (i : Fin (n + 1)) (t : ChordInterval) :
    let t' := geometricEndTime i t
    let r := referenceChordCapModel G φ (XL i) (XU i)
      (roundGraphHeightChordOfSameHamiltonian G φ (XL i) (XU i) (B i)
        (selectedStripDataAtEnd_hamiltonian (G := G) (φ := φ) X i) (selectedEndChord M i))
    let Rot := graphPolygonRotationTangent p₀ (R ((Q).endBoundary i t))
    let κ := mfderiv Iₛ 𝓘(ℝ, Dt → ℂ) (potentialSphereCoordinates Dt) (U.map ((Q).endBoundary i t))
    ((excisionCapStart M i).map (geometricCapPlaneFrame M R (selectedGraphCaps M) i t).toLinearMap).map
      (κ ∘L Rot.toContinuousLinearMap).toLinearMap =
    r.model.lowerPlane.map (r.complexCoordinatesFrame t').toLinearMap := by
  let t' := geometricEndTime i t
  let m := selectedHeightCap M i
  let g := roundGraphHeightChordOfSameHamiltonian G φ (XL i) (XU i) (B i)
    (selectedStripDataAtEnd_hamiltonian (G := G) (φ := φ) X i) (selectedEndChord M i)
  let C := (partialChartFrame m.chart (g.val chordStart) m.mem_source).symm
  let H := roundGraphHeightPairData G φ (XL i) (XU i)
  let Rot : Fibre ≃L[ℝ] Fibre := graphPolygonRotationTangent p₀ (R ((Q).endBoundary i t))
  let df (y : P) : Fibre →L[ℝ] (Dt → ℂ) :=
    mfderiv Iₛ 𝓘(ℝ, Dt → ℂ) (potentialSphereCoordinates Dt) y
  let F := df (U.map ((Q).endBoundary i t)) ∘L Rot.toContinuousLinearMap
  change ((excisionCapStart M i).map (geometricCapPlaneFrame M R (selectedGraphCaps M) i t).toLinearMap).map
    F.toLinearMap = _
  have hePlane : (excisionCapStart M i).map
      (selectedCapPathFrame M (selectedGraphCaps M) i (-Real.cos (Real.pi * (t : ℝ)))).toLinearMap =
      m.graphCap.plane (chordCapTime t') := selectedGraphCaps_plane_eq M i t
  rw [← m.capCoordinates_plane_eq _ t', m.complexCoordinatesFrame_plane, geometricCapPlaneFrame]
  rw [map_clm_comp (geometricCapReadout M R i t).inverse
    (selectedCapPathFrame M (selectedGraphCaps M) i (-Real.cos (Real.pi * (t : ℝ)))),
    hePlane, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro v
  let V : Fibre := chordFlowTangentTransport H hσ (g.val chordStart) (t' : ℝ) (C v)
  have hInv : (geometricCapReadout M R i t).inverse v = Rot.symm V :=
    geometricCapReadout_inverse_eq M U R hR i t v
  have hV : Rot ((geometricCapReadout M R i t).inverse v) = V :=
    (congrArg Rot hInv).trans (Rot.apply_symm_apply V)
  change df (U.map ((Q).endBoundary i t)) (Rot ((geometricCapReadout M R i t).inverse v)) = _
  calc
    _ = df (U.map ((Q).endBoundary i t)) V := congrArg (df (U.map ((Q).endBoundary i t))) hV
    _ = df (g.val t') V := congrArg (fun y : P ↦ df y V) (filledMap_end_eq_chord M U i t)
    _ = _ := DFunLike.congr_fun ((potentialSphereCoordinates Dt).mfderivToContinuousLinearEquiv_coe
      (by simp) (x := g.val t')).symm V

end ExtendPolygonGauge

end JainFirst.Unconditional.Polygon.Index

#print axioms JainFirst.Unconditional.Polygon.Index.geometricCapPlane_eq_reference
