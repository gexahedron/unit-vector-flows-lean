module

public import JainFirst.Unconditional.Polygon.Index.PolygonCappedWinding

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
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

namespace JainFirst.Unconditional.Polygon.Index

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Degree JainFirst.Unconditional.Polygon.Caps.Excision
  JainFirst.Unconditional.Polygon.Centre

section ScaledPolygon

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "rk" => Fintype.card Dt
local notation "J₀" => potentialProductStructure Dt
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val
local notation "Rh" => harmonicAffineEndRadii d₀.val hn

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)
local notation "Ω" => GraphPolygonReferenceField.modelSymplecticForm u.toFun
local notation "Iₛ" => sphereProductModel Dt

/-- The round structure in the reference fibre of the selected rotation tube. -/
@[expose] def selectedRoundACS : AlmostComplexStructure Fibre :=
  ((J₀).almostComplexStructureAt (u.toFun 0)).transport
    (tangentSpaceCastModel Iₛ (u.toFun 0)).toLinearEquiv

theorem selectedRoundACS_compatible : (Ω).Compatible (selectedRoundACS (u := u)) := by
  rw [GraphPolygonReferenceField.modelSymplecticForm,selectedRoundACS]
  exact ((hJ).compatibleAt (u.toFun 0)).transport
    (tangentSpaceCastModel Iₛ (u.toFun 0)).toLinearEquiv

private def bodyACSMap : C(d₀.val.surface, AlmostComplexStructure Fibre) := by
  refine ⟨fun w ↦ selectedBodyACS M w, ?_⟩
  apply AlmostComplexStructure.isEmbedding_toContinuousLinearMap.continuous_iff.mpr
  refine ((selectedBody_spec M).1.continuousOn.comp_continuous continuous_subtype_val Subtype.property).congr ?_
  intro w
  exact ((selectedBody_spec M).2.2.2.1 w.property).symm

private theorem bodyACSMap_compatible (w : d₀.val.surface) : (Ω).Compatible (bodyACSMap M w) :=
  (selectedBody_spec M).2.2.1 w

/-- The compatible path joins the round reference to the literal body structures. -/
def selectedBodyCompatiblePath (t : ChordInterval) (w : d₀.val.surface) : AlmostComplexStructure Fibre :=
  JainFirst.Analysis.compactCompatiblePrincipalPath selectedRoundACS_compatible (bodyACSMap M)
    (bodyACSMap_compatible M) t w

private theorem selectedBodyCompatiblePath_compatible (t : ChordInterval) (w : d₀.val.surface) :
    (Ω).Compatible (selectedBodyCompatiblePath M t w) :=
  JainFirst.Analysis.compactCompatiblePrincipalPath_compatible _ _ _ _ _

@[simp] theorem selectedBodyCompatiblePath_zero (w : d₀.val.surface) :
    selectedBodyCompatiblePath M 0 w = selectedRoundACS (u := u) :=
  JainFirst.Analysis.compactCompatiblePrincipalPath_zero _ _ _ _

@[simp] theorem selectedBodyCompatiblePath_one (w : d₀.val.surface) :
    selectedBodyCompatiblePath M 1 w = selectedBodyACS M w :=
  JainFirst.Analysis.compactCompatiblePrincipalPath_one _ _ _ _

/-- The selected compatible path in the fixed real reference fibre. -/
def selectedBodyPathMatrix (t : ChordInterval) (w : d₀.val.surface) : Fibre →L[ℝ] Fibre :=
  (selectedBodyCompatiblePath M t w).toLinearMap.toContinuousLinearMap

private theorem selectedBodyPathMatrix_sq (t : ChordInterval) (w : d₀.val.surface) :
    selectedBodyPathMatrix M t w * selectedBodyPathMatrix M t w = -1 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change (selectedBodyCompatiblePath M t w) ((selectedBodyCompatiblePath M t w) v) = -v
  simp

private theorem selectedBodyPathMatrix_tames (t : ChordInterval) (w : d₀.val.surface) (v : Fibre) (hv : v ≠ 0) :
    0 < (Ω).toBilinForm v (selectedBodyPathMatrix M t w v) :=
  (selectedBodyCompatiblePath_compatible M t w).tames v hv

private def bodyCorrection (t : ChordInterval) (w : d₀.val.surface) : Fibre →L[ℝ] Fibre :=
  1 - selectedBodyJ M w * selectedBodyPathMatrix M t w

private theorem bodyCorrection_isUnit (t : ChordInterval) (w : d₀.val.surface) :
    IsUnit (bodyCorrection M t w) := by
  let J := selectedBodyPathMatrix M t w
  let A := selectedBodyJ M w
  have hJsq : J * J = -1 := selectedBodyPathMatrix_sq M t w
  have jSq (v : Fibre) : J (J v) = -v := (selectedBodyCompatiblePath M t w).apply_apply v
  have h := tame_gauge (Ω).toBilinForm (selectedBodyJ_mul_self M w.property) hJsq
    (selectedBodyJ_tame_nonneg M w.property) (fun v hv ↦ selectedBodyPathMatrix_tames M t w v hv)
  have hJu : IsUnit (-J) := by
    refine ⟨⟨-J, J, ?_, ?_⟩,rfl⟩
    · apply ContinuousLinearMap.ext
      intro v
      change -(J (J v)) = v
      rw [jSq,neg_neg]
    · apply ContinuousLinearMap.ext
      intro v
      change J (-(J v)) = v
      rw [map_neg,jSq,neg_neg]
  have he : bodyCorrection M t w = (A + J) * (-J) := by
    apply ContinuousLinearMap.ext
    intro v
    change v - A (J v) = A (-(J v)) + J (-(J v))
    rw [map_neg,map_neg,jSq,neg_neg]
    abel
  rw [he]
  exact h.1.mul hJu

/-- The corrected frame is the identity correction whenever the original
body and the interpolating complex structure agree. -/
def roundBodyGauge (t : ChordInterval) (w : d₀.val.surface) : Fibre →L[ℝ] (Fin rk → ℂ) :=
  (1 / 2 : ℝ) • (scaledExcisionGauge M 0 w ∘L bodyCorrection M t w)

/-- The compatible deformation gives a genuine family of frames and preserves total reality. -/
theorem roundBodyGauge_injective (t : ChordInterval) (w : d₀.val.surface) :
    Injective (roundBodyGauge M t w) := by
  intro v v' hv
  change (1 / 2 : ℝ) • scaledExcisionGauge M 0 w (bodyCorrection M t w v) =
    (1 / 2 : ℝ) • scaledExcisionGauge M 0 w (bodyCorrection M t w v') at hv
  have he := (smul_right_injective (M := Fin rk → ℂ) (by norm_num : (1 / 2 : ℝ) ≠ 0)) hv
  exact (injective_of_isUnit (bodyCorrection_isUnit M t w))
    ((scaledExcisionGauge_injective M 0 w.property) he)

theorem roundBodyGauge_complex (t : ChordInterval) (w : d₀.val.surface) (v : Fibre) :
    roundBodyGauge M t w (selectedBodyPathMatrix M t w v) = Complex.I • roundBodyGauge M t w v := by
  let A : Fibre →L[ℝ] Fibre := selectedBodyJ M w
  let J : Fibre →L[ℝ] Fibre := selectedBodyPathMatrix M t w
  let K : Fibre →L[ℝ] Fibre := bodyCorrection M t w
  have jSq (w' : Fibre) : J (J w') = -w' := (selectedBodyCompatiblePath M t w).apply_apply w'
  have aSq (w' : Fibre) : A (A w') = -w' := by
    have h := DFunLike.congr_fun (selectedBodyJ_mul_self M w.property) w'
    exact h
  have hK (w' : Fibre) : K w' = w' - A (J w') := rfl
  have hp : K (J v) = A (K v) := by
    rw [hK,hK,jSq,map_sub,map_neg,aSq]
    abel
  change (1 / 2 : ℝ) • scaledExcisionGauge M 0 w (K (J v)) =
      Complex.I • ((1 / 2 : ℝ) • scaledExcisionGauge M 0 w (K v))
  rw [hp, scaledExcisionGauge_zero_complex M w.property, smul_comm]

theorem roundBodyGauge_polygonPlanes (t : ChordInterval) {i : Fin (n + 1)} {w : ℂ}
    (hw : w ∈ d₀.val.side i) :
    IsMaximalTotallyReal (imagUnit rk)
      ((polygonPlanes M i w).map
        (roundBodyGauge M t ⟨w,side_subset_surface' d₀.val i hw⟩ : Fibre →ₗ[ℝ] (Fin rk → ℂ))) := by
  let w' : d₀.val.surface := ⟨w,side_subset_surface' d₀.val i hw⟩
  have hL := GraphPolygonReferenceField.planes_isLagrangian G φ (FloerGeometry.sideLabels X) M.A u.onSide hw
  exact isMaximalTotallyReal_map_of_complex (selectedBodyPathMatrix M t w')
    (hL.isMaximalTotallyReal_of_compatible (selectedBodyCompatiblePath_compatible M t w'))
    finrank_fibre (roundBodyGauge_injective M t w') (roundBodyGauge_complex M t w')

private theorem continuous_zero_slice {Y : Type} [TopologicalSpace Y] {D : Set ℂ}
    {f : ChordInterval × ℂ → Y} (hf : ContinuousOn f (Set.univ ×ˢ D)) :
    Continuous (fun w : D ↦ f (0,(w : ℂ))) := by
  let j : D → ChordInterval × ℂ := fun w ↦ (0,(w : ℂ))
  have hj : Continuous j := continuous_const.prodMk continuous_subtype_val
  exact hf.comp_continuous hj (fun w ↦ ⟨mem_univ _,w.property⟩)

theorem continuous_roundBodyGauge :
    Continuous (fun p : ChordInterval × d₀.val.surface ↦ roundBodyGauge M p.1 p.2) := by
  have hA : Continuous (fun w : d₀.val.surface ↦ selectedBodyJ M w) :=
    (selectedBody_spec M).1.continuousOn.comp_continuous continuous_subtype_val Subtype.property
  have hB : Continuous (fun p : ChordInterval × d₀.val.surface ↦ selectedBodyPathMatrix M p.1 p.2) :=
    JainFirst.Analysis.continuous_compactCompatiblePrincipalPath selectedRoundACS_compatible
      (bodyACSMap M) (bodyACSMap_compatible M)
  let f (q : ChordInterval × ℂ) : Fibre →L[ℝ] (Fin rk → ℂ) := scaledExcisionGauge M q.1 q.2
  have hf : ContinuousOn f (Set.univ ×ˢ d₀.val.surface) := continuousOn_scaledExcisionGauge M
  have hG' : Continuous (fun w : d₀.val.surface ↦ f (0,(w : ℂ))) := continuous_zero_slice hf
  have hG := hG'.comp (continuous_snd : Continuous (Prod.snd : ChordInterval × d₀.val.surface → d₀.val.surface))
  have hK : Continuous (fun p : ChordInterval × d₀.val.surface ↦ bodyCorrection M p.1 p.2) :=
    continuous_const.sub ((hA.comp continuous_snd).mul hB)
  have hComp : Continuous (fun p : ChordInterval × d₀.val.surface ↦
      scaledExcisionGauge M 0 (p.2 : ℂ) ∘L bodyCorrection M p.1 p.2) := hG.clm_comp hK
  exact (continuous_const : Continuous fun _ : ChordInterval × d₀.val.surface ↦ (1 / 2 : ℝ)).smul hComp

private theorem roundBodyGauge_eq_of_same (t : ChordInterval) (w : d₀.val.surface)
    (h : selectedBodyJ M w = selectedBodyPathMatrix M t w) :
    roundBodyGauge M t w = scaledExcisionGauge M 0 w := by
  have hK : bodyCorrection M t w = 1 + 1 := by
    rw [bodyCorrection, h, selectedBodyPathMatrix_sq]
    abel
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change (1 / 2 : ℝ) • scaledExcisionGauge M 0 w (bodyCorrection M t w v) = _
  rw [hK]
  simp only [add_apply, one_apply_eq_self, map_add,
    ← two_smul ℝ (scaledExcisionGauge M 0 w v), smul_smul]
  norm_num

/-- At every point where the body has the round structure the deformation is constant. -/
theorem roundBodyGauge_eq_of_round (t : ChordInterval) (w : d₀.val.surface)
    (hw : selectedBodyACS M w = selectedRoundACS (u := u)) :
    roundBodyGauge M t w = scaledExcisionGauge M 0 w := by
  have hp : selectedBodyCompatiblePath M t w = selectedRoundACS (u := u) :=
    JainFirst.Analysis.compactCompatiblePrincipalPath_eq_reference _ _ _ _ hw
  apply roundBodyGauge_eq_of_same
  rw [selectedBodyJ_eq M w.property, selectedBodyPathMatrix, hw, hp]

@[simp] theorem roundBodyGauge_one (w : d₀.val.surface) :
    roundBodyGauge M 1 w = scaledExcisionGauge M 0 w := by
  apply roundBodyGauge_eq_of_same
  rw [selectedBodyJ_eq M w.property, selectedBodyPathMatrix, selectedBodyCompatiblePath_one]


end ScaledPolygon
end JainFirst.Unconditional.Polygon.Index

#print axioms JainFirst.Unconditional.Polygon.Index.roundBodyGauge_complex
#print axioms JainFirst.Unconditional.Polygon.Index.roundBodyGauge_polygonPlanes
#print axioms JainFirst.Unconditional.Polygon.Index.continuous_roundBodyGauge
#print axioms JainFirst.Unconditional.Polygon.Index.roundBodyGauge_eq_of_round
