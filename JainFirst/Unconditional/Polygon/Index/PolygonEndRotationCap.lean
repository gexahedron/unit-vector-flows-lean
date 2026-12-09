module

public import JainFirst.Unconditional.Polygon.Index.PolygonPhysicalChart
public import JainFirst.Unconditional.Polygon.Index.PolygonCollapseSource
public import JainFirst.Unconditional.Polygon.Index.ChordCapGeometry
import all JainFirst.Unconditional.Polygon.Index.PolygonPhysicalChart
import all JainFirst.Unconditional.Polygon.Index.ChordCapGeometry
import all JainFirst.Unconditional.Polygon.Index.ReferenceChordCaps
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import all JainFirst.Unconditional.Polygon.Index.PolygonCappedWinding
import all JainFirst.Floer.V4.PolygonCharts.ChordFlowRawEnd
import all JainFirst.Floer.Polygon
import all JainFirst.Floer.Cards.ClassInvariant3Collars

public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.DeepFrames
public import JainFirst.Unconditional.Polygon.Caps.Excision.GluedLoop
public import JainFirst.Floer.V4.PairExistence.FiniteSphereTransport
public import JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
public import JainFirst.Floer.V4.PairExistence.HeightFlowRotations
public import JainFirst.TorusLuneSymmetry
public import JainFirst.Analysis.CompactCompatiblePrincipalPath
public import JainFirst.Floer.ExplicitPolygonExpansion
public import JainFirst.Floer.PolygonExpandedFamily
public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.OrientedCover
import Mathlib.Topology.Piecewise
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.V4.PolygonCharts.GraphPolygonSymplecticFrame
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations

/-! Rotation frames on filled discs and continuous removal of the selected
polygon end cutoff. The cutoff homotopy preserves total reality of the
literal selected boundary condition. -/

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


section ProductRotation
variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
theorem productRotation_mul (R S : D → SO₃) :
    (TiltedTorus.productRotation (fun d ↦ R d * S d) : P → P) =
      TiltedTorus.productRotation R ∘ TiltedTorus.productRotation S := by
  funext x d
  exact TorusLune.sphereRotation_mul (R d) (S d) (x d)

end ProductRotation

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

@[expose] def geometricEndTime (i : Fin (n + 1)) (t : ChordInterval) : ChordInterval :=
  if i = 0 then reflectedChordParameter t else t

private theorem continuous_geometricEndTime (i : Fin (n + 1)) : Continuous (geometricEndTime i) := by
  have he : geometricEndTime i = (if i = 0 then reflectedChordParameter else id) := by
    funext t
    by_cases hi : i = 0 <;> simp [geometricEndTime, hi]
  rw [he]
  split_ifs
  · exact continuous_reflectedChordParameter
  · exact continuous_id

@[expose] def reverseHeightRotation (i : Fin (n + 1)) (t : ChordInterval) (j : Dt) : SO₃ :=
  sphereHeightRotation (roundGraphHeightAxes G φ (XL i) (XU i) j) (-(geometricEndTime i t : ℝ))

private theorem continuous_reverseHeightRotation (i : Fin (n + 1)) (j : Dt) :
    Continuous (fun t ↦ (reverseHeightRotation (G := G) (φ := φ) (X := X) i t j : M₃)) := by
  change Continuous (fun t ↦ NormedSpace.exp (-(geometricEndTime i t : ℝ) • _))
  exact (NormedSpace.contDiff_exp ℝ (A := M₃) (k := 0)).continuous.comp
    (((continuous_subtype_val.comp (continuous_geometricEndTime i)).neg).smul continuous_const)

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

@[expose] def polygonRotationChange (R : C(closedDisc, Dt → SO₃)) (w : d₀.val.surface) : Dt → SO₃ :=
  fun j ↦ (M.A.transport.rotation w j)⁻¹ * R ((Q).embed w) j

theorem continuous_polygonRotationChange (R : C(closedDisc, Dt → SO₃)) :
    Continuous (fun w : d₀.val.surface ↦ fun j ↦ (polygonRotationChange M R w j : M₃)) := by
  apply continuous_pi
  intro j
  have hA : Continuous (fun w : d₀.val.surface ↦ (M.A.transport.rotation w j : M₃)) :=
    (continuous_apply j).comp
      (M.A.transport.smooth.continuousOn.comp_continuous continuous_subtype_val Subtype.property)
  have hR : Continuous (fun w : d₀.val.surface ↦ (R ((Q).embed w) j : M₃)) :=
    continuous_subtype_val.comp ((continuous_apply j).comp (R.continuous.comp (Q).embed.continuous))
  change Continuous (fun w : d₀.val.surface ↦ star (M.A.transport.rotation w j : M₃) *
    (R ((Q).embed w) j : M₃))
  exact hA.star.mul hR

def reverseHeightReadout (R : C(closedDisc, Dt → SO₃)) (i : Fin (n + 1)) (q : Sq) : Dt → SO₃ :=
  fun j ↦ reverseHeightRotation (G := G) (φ := φ) (X := X) i q.2 j * R ((Q).endCollar i q) j

theorem continuous_reverseHeightReadout (R : C(closedDisc, Dt → SO₃)) (i : Fin (n + 1)) :
    Continuous (fun q : Sq ↦ fun j ↦ (reverseHeightReadout (G := G) (φ := φ) (a := a) (X := X) (d₀ := d₀) R i q j : M₃)) := by
  apply continuous_pi
  intro j
  exact ((continuous_reverseHeightRotation (G := G) (φ := φ) (X := X) i j).comp continuous_snd).mul
    (continuous_subtype_val.comp ((continuous_apply j).comp (R.continuous.comp ((Q).endCollar i).continuous)))

variable (U : FilledPolygon ((selectedGeometry G φ a).expand n X d₀.val)
  ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z))
variable (hU : U.solution = u)

theorem reverseHeightRotation_eq_flow (i : Fin (n + 1)) (t : ChordInterval) :
    (TiltedTorus.productRotation (reverseHeightRotation (G := G) (φ := φ) (X := X) i t) : (P) → (P)) =
      chordFlow (B i) (geometricEndTime i t) 0 := by
  exact (selectedEnd_reverseFlow_eq_rotation (G := G) (φ := φ) (X := X) i (geometricEndTime i t)).symm

theorem filledMap_end_eq_chord (i : Fin (n + 1)) (t : ChordInterval) :
    U.map ((Q).endBoundary i t) = (selectedEndChord M i).val (geometricEndTime i t) := by
  change U.map (boundaryInclusion (boundaryArc ((Q).beginAngle i) ((Q).endAngle i) t)) = _
  rw [U.map_end, selectedEndChord_endPaths M i]
  apply congrArg (selectedEndChord M i).val
  by_cases hi : i = 0
  · simp only [geometricEndTime, hi, ↓reduceIte]
    exact projIcc_of_mem zero_le_one (reflectedChordParameter t).property
  · simp [geometricEndTime, hi]

include U in
theorem rotationAtEndChord (R : C(closedDisc, Dt → SO₃))
    (hR : ∀ w : closedDisc, TiltedTorus.productRotation (R w) (u.toFun 0) = U.map w)
    (i : Fin (n + 1)) (t : ChordInterval) :
    TiltedTorus.productRotation (reverseHeightReadout (G := G) (φ := φ) (a := a) (X := X) (d₀ := d₀) R i (0,t)) p₀ =
      (selectedEndChord M i).val chordStart := by
  change TiltedTorus.productRotation (fun j ↦ reverseHeightRotation (G := G) (φ := φ)
    (X := X) i t j * R ((Q).endCollar i (0,t)) j) p₀ = _
  rw [productRotation_mul, Function.comp_apply, hR, (Q).endCollar_zero]
  rw [filledMap_end_eq_chord M U i t, reverseHeightRotation_eq_flow]
  rw [← chord_eq_flow (B i) hσ (selectedEndChord M i), chordFlow_trans (B i) hσ, chordFlow_self]

include U hU in
theorem rotationAtOriginalEnd (R : C(closedDisc, Dt → SO₃))
    (hR : ∀ w : closedDisc, TiltedTorus.productRotation (R w) (u.toFun 0) = U.map w)
    (i : Fin (n + 1)) (q : Sq) (hq : q.1 ≠ 0) :
    TiltedTorus.productRotation (reverseHeightReadout (G := G) (φ := φ) (a := a) (X := X) (d₀ := d₀) R i q) p₀ =
      chordFlowRawEnd (B i) (u.toFun ∘ ((Kd).endChart i).toFun) (collarStripPoint i q) := by
  have he : ((Dₐ).endChart i) = (Kd).endChart i := by
    rw [selectedGeometry_eq, blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_chart]
  rcases q with ⟨r,t⟩
  change TiltedTorus.productRotation (fun j ↦ reverseHeightRotation (G := G) (φ := φ)
    (X := X) i t j * R ((Q).endCollar i (r,t)) j) p₀ = _
  rw [productRotation_mul, Function.comp_apply, hR, (Q).endCollar_of_ne i hq, U.map_eq, hU]
  rw [reverseHeightRotation_eq_flow, he]
  by_cases hi : i = 0 <;>
    simp [chordFlowRawEnd, Function.comp_apply, StripLikeEnd.positivePoint, collarStripPoint,
      geometricEndTime, reflectedChordParameter, hi]

include U hU in
theorem rotationAtOriginalEnd_comp (R : C(closedDisc, Dt → SO₃))
    (hR : ∀ w : closedDisc, TiltedTorus.productRotation (R w) (u.toFun 0) = U.map w)
    (i : Fin (n + 1)) (q : Sq) (hq : q.1 ≠ 0)
    (hdeep : (collarStripPoint i q) ∈ endDeep (decide (i = 0)) (selectedEndModel M i).start)
    (hsource : chordFlowRawEnd (B i) (u.toFun ∘ ((Kd).endChart i).toFun) (collarStripPoint i q) ∈
      (selectedEndChart M i).source) (v : Fibre) :
    (selectedEndModel M i).C (collarStripPoint i q) (fixedRotationFrame p₀
      (fun j ↦ (polygonRotationChange M R (localCollarPoint (D := Dₐ) i q.1 q.2) j : M₃)) v) =
      physicalRotationChartFrame p₀ (selectedEndChart M i)
        (fun j ↦ (reverseHeightReadout (G := G) (φ := φ) (a := a) (X := X) (d₀ := d₀) R i q j : M₃)) v := by
  let w := localCollarPoint (D := Dₐ) i q.1 q.2
  let A := M.A.transport.rotation w
  let R' := R ((Q).embed w)
  let S := polygonRotationChange M R w
  let H := reverseHeightRotation (G := G) (φ := φ) (X := X) i q.2
  let ψ := selectedEndChart M i
  have hcharts : ((Dₐ).endChart i) = (Kd).endChart i := by
    rw [selectedGeometry_eq, blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_chart]
  have he : ((Kd).endChart i).toFun (collarStripPoint i q) = w := by
    rw [← hcharts]
    simp [w, localCollarPoint, StripLikeEnd.positivePoint, collarStripPoint]
  have ht : (collarStripPoint i q).2 = (geometricEndTime i q.2 : ℝ) := by
    by_cases h : i = 0 <;> simp [collarStripPoint, geometricEndTime, reflectedChordParameter, h]
  have hnC : ((Q).endCollar i q) = (Q).embed w := by
    rcases q with ⟨r,t⟩
    exact (Q).endCollar_of_ne i hq t
  have hUeq : U.map ((Q).embed w) = u.toFun w := by rw [U.map_eq, hU]
  have hRa : TiltedTorus.productRotation A p₀ = u.toFun w :=
    M.A.transport.rotation_base_eq w w.property
  have hRp : TiltedTorus.productRotation R' p₀ = u.toFun w := (hR _).trans hUeq
  have hAS : (fun j ↦ A j * S j) = R' := by
    funext j
    simp [A, S, polygonRotationChange, R']
  have hS : TiltedTorus.productRotation S p₀ = p₀ := by
    apply (TiltedTorus.productRotation A).injective
    exact ((congrFun (productRotation_mul A S) p₀).symm.trans
      (congrArg (fun S' : Dt → SO₃ ↦ TiltedTorus.productRotation S' p₀) hAS)).trans (hRp.trans hRa.symm)
  have hRa' : TiltedTorus.productRotation (fun j ↦ H j * A j) p₀ =
      chordFlowRawEnd (B i) (u.toFun ∘ ((Kd).endChart i).toFun) (collarStripPoint i q) := by
    rw [productRotation_mul, Function.comp_apply, hRa, chordFlowRawEnd, Function.comp_apply, he, ht,
      show (TiltedTorus.productRotation H : (P) → (P)) = chordFlow (B i) (geometricEndTime i q.2) 0 from
        reverseHeightRotation_eq_flow i q.2]
  have hReadout : reverseHeightReadout (G := G) (φ := φ) (a := a) (X := X) (d₀ := d₀) R i q =
      fun j ↦ H j * R' j := by
    funext j
    change H j * R ((Q).endCollar i q) j = H j * R' j
    rw [hnC]
  have hRb' : TiltedTorus.productRotation (fun j ↦ H j * R' j) p₀ =
      chordFlowRawEnd (B i) (u.toFun ∘ ((Kd).endChart i).toFun) (collarStripPoint i q) := by
    rw [← hReadout]
    exact rotationAtOriginalEnd U hU R hR i q hq
  have hsA : TiltedTorus.productRotation (fun j ↦ H j * A j) p₀ ∈ ψ.source := hRa'.symm ▸ hsource
  have hsB : TiltedTorus.productRotation (fun j ↦ H j * R' j) p₀ ∈ ψ.source := hRb'.symm ▸ hsource
  have hComp : graphPolygonRotationTangent p₀ (fun j ↦ H j * A j)
      (fixedRotationFrame p₀ (fun j ↦ (S j : M₃)) v) =
      graphPolygonRotationTangent p₀ (fun j ↦ H j * R' j) v := by
    rw [fixedRotationFrame_apply p₀ S hS]
    have he := rotationTangent_comp p₀ (fun j ↦ H j * A j) S v
    rw [hS] at he
    have he' : (fun j ↦ (H j * A j) * S j) = (fun j ↦ H j * R' j) := by
      funext j
      rw [mul_assoc, congrFun hAS j]
    rw [he'] at he
    rw [graphPolygonRotationTangent_apply]
    exact he
  rw [selectedEnd_C_eq_rotationChartFrame M i hdeep hsource]
  change physicalRotationChartFrame p₀ ψ (fun j ↦ ((sphereHeightRotation
        (roundGraphHeightAxes G φ (XL i) (XU i) j) (-(collarStripPoint i q).2) *
          M.A.transport.rotation (((Kd).endChart i).toFun (collarStripPoint i q)) j : SO₃) : M₃))
        (fixedRotationFrame p₀ (fun j ↦ (S j : M₃)) v) = _
  rw [ht, he, hReadout]
  change physicalRotationChartFrame p₀ ψ (fun j ↦ ((H j * A j : SO₃) : M₃))
      (fixedRotationFrame p₀ (fun j ↦ (S j : M₃)) v) =
    physicalRotationChartFrame p₀ ψ (fun j ↦ ((H j * R' j : SO₃) : M₃)) v
  rw [physicalRotationChartFrame_apply _ _ _ hsA, physicalRotationChartFrame_apply _ _ _ hsB]
  let df (y : P) : Fibre →L[ℝ] Fibre := mfderiv Iₛ 𝓘(ℝ, Fibre) ψ y
  have hh (y : P) (hy : y ∈ ψ.source) (w : Fibre) : partialChartFrame ψ y hy w = df y w :=
    DFunLike.congr_fun (partialChartFrame_toContinuousLinearMap ψ y hy) w
  rw [hh _ hsA _, hh _ hsB _]
  exact congrArg₂ (fun (y : P) (w : Fibre) ↦ df y w) (hRa'.trans hRb'.symm) hComp


/-- The selected cap path in its constant end model. -/
@[expose] def selectedCapPathFrame (γ : SelectedCapPaths M) (i : Fin (n + 1)) (s : ℝ) :
    Fibre →L[ℝ] Fibre := Fin.cases (γ.out.frame s) (fun j ↦ (γ.inp j).frame s) i

@[fun_prop] theorem continuous_selectedCapPathFrame (γ : SelectedCapPaths M) (i : Fin (n + 1)) :
    Continuous (selectedCapPathFrame M γ i) := by
  cases i using Fin.cases with
  | zero => exact γ.out.smooth.continuous
  | succ j => exact (γ.inp j).smooth.continuous

theorem selectedCapPathFrame_injective (γ : SelectedCapPaths M) (i : Fin (n + 1)) (s : ℝ) :
    Injective (selectedCapPathFrame M γ i s) := by
  cases i using Fin.cases with
  | zero => exact γ.out.frame_injective s
  | succ j => exact (γ.inp j).frame_injective s

def geometricCapReadout (R : C(closedDisc, Dt → SO₃)) (i : Fin (n + 1)) (t : ChordInterval) : Fibre →L[ℝ] Fibre :=
  physicalRotationChartFrame p₀ (selectedEndChart M i)
    (fun j ↦ (reverseHeightReadout (G := G) (φ := φ) (a := a) (X := X) (d₀ := d₀) R i (0,t) j : M₃))

private theorem geometricCapReadout_eq (R : C(closedDisc, Dt → SO₃))
    (hR : ∀ w : closedDisc, TiltedTorus.productRotation (R w) (u.toFun 0) = U.map w)
    (i : Fin (n + 1)) (t : ChordInterval) :
    let r := reverseHeightReadout (G := G) (φ := φ) (a := a) (X := X) (d₀ := d₀) R i (0,t)
    let y := TiltedTorus.productRotation r p₀
    let h : y ∈ (selectedEndChart M i).source := by
      have hy : y = (selectedEndChord M i).val chordStart := rotationAtEndChord M U R hR i t
      rw [hy]
      exact (selectedEndChord_spec M i).1
    geometricCapReadout M R i t = ((graphPolygonRotationTangent p₀ r).trans
      (partialChartFrame (selectedEndChart M i) y h)).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  exact physicalRotationChartFrame_apply _ _ _ _ v

include U in
theorem geometricCapReadout_invertible (R : C(closedDisc, Dt → SO₃))
    (hR : ∀ w : closedDisc, TiltedTorus.productRotation (R w) (u.toFun 0) = U.map w)
    (i : Fin (n + 1)) (t : ChordInterval) :
    (geometricCapReadout M R i t).IsInvertible := by
  rw [geometricCapReadout_eq M U R hR i t]
  exact ContinuousLinearMap.isInvertible_equiv

/-- The cap read back in a continuous physical product rotation frame. -/
def geometricCapPlaneFrame (R : C(closedDisc, Dt → SO₃)) (γ : SelectedCapPaths M) (i : Fin (n + 1)) (t : ChordInterval) :
    Fibre →L[ℝ] Fibre := (geometricCapReadout M R i t).inverse ∘L
      selectedCapPathFrame M γ i (-Real.cos (Real.pi * (t : ℝ)))

include U in
theorem geometricCapReadout_apply_CapPlaneFrame (R : C(closedDisc, Dt → SO₃))
    (hR : ∀ w : closedDisc, TiltedTorus.productRotation (R w) (u.toFun 0) = U.map w)
    (γ : SelectedCapPaths M) (i : Fin (n + 1))
    (t : ChordInterval) (v : Fibre) :
    geometricCapReadout M R i t (geometricCapPlaneFrame M R γ i t v) =
      selectedCapPathFrame M γ i (-Real.cos (Real.pi * (t : ℝ))) v := by
  change geometricCapReadout M R i t ((geometricCapReadout M R i t).inverse
    (selectedCapPathFrame M γ i (-Real.cos (Real.pi * (t : ℝ))) v)) = _
  exact (geometricCapReadout_invertible M U R hR i t).self_apply_inverse _

end ExtendPolygonGauge

end JainFirst.Unconditional.Polygon.Index

#print axioms JainFirst.Unconditional.Polygon.Index.rotationAtEndChord
#print axioms JainFirst.Unconditional.Polygon.Index.rotationAtOriginalEnd
#print axioms JainFirst.Unconditional.Polygon.Index.rotationAtOriginalEnd_comp
#print axioms JainFirst.Unconditional.Polygon.Index.geometricCapReadout_invertible
#print axioms JainFirst.Unconditional.Polygon.Index.geometricCapReadout_apply_CapPlaneFrame
#print axioms JainFirst.Unconditional.Polygon.Index.reverseHeightRotation_eq_flow
#print axioms JainFirst.Unconditional.Polygon.Index.filledMap_end_eq_chord
