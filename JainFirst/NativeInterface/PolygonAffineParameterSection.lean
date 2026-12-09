module

public import JainFirst.NativeInterface.PolygonSpatialSection
public import JainFirst.Analysis.RelativeJetSection
public import TauCeti.Topology.ContinuousMap.Bounded.Normed
import JainFirst.Analysis.BoundedOpenCompositionDerivative
import all JainFirst.Analysis.RelativeJetSection

/-! A Banach Hamiltonian parameter acts affinely on the actual completed
polygon equation. Only the finite-dimensional geometric features enter
bounded superposition. -/

public noncomputable section

open Filter Function MeasureTheory Set
open JainFirst.Analysis
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 1800000

/-- A Banach parameter read as a bounded constant field on the actual source. -/
def polygonConstantParameterField (α Y : Type) [TopologicalSpace α]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Y →L[ℝ] BoundedContinuousFunction α Y :=
  ({ toFun := BoundedContinuousFunction.const α
     map_add' := fun _ _ ↦ BoundedContinuousFunction.ext (fun _ ↦ rfl)
     map_smul' := fun _ _ ↦ BoundedContinuousFunction.ext (fun _ ↦ rfl) } :
    Y →ₗ[ℝ] BoundedContinuousFunction α Y).mkContinuous 1 (fun q ↦ by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg q)).2 (fun _ ↦ le_rfl))

@[simp]
theorem polygonConstantParameterField_apply (α Y : Type) [TopologicalSpace α]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (q : Y) (w : α) :
    polygonConstantParameterField α Y q w = q := by
  unfold polygonConstantParameterField
  rfl

variable {n : ℕ} (S : SobolevData) (d : Domain n)
  {V Z P Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (F : Fin (n + 1) → ℂ → Submodule ℝ V)
  (background : BoundedContinuousFunction ↥d.surface Z)
  (read : (↥(PolygonW1p S d F p)) →L[ℝ] (BoundedContinuousFunction ↥d.surface Z))
  (window : Lp ℝ p (polygonSurfaceMeasure S d))

local notation "W" => (Subtype (fun w : Lp (V × V × V) p S.measure ↦ w ∈ PolygonW1p S d F p))
local notation "X" => (W × P)
local notation "αₛ" => (Subtype (fun w : ℂ ↦ w ∈ d.surface))
local notation "ν" => polygonSurfaceMeasure S d
local notation "Target" => PolygonLp (V := V) S p
local notation "WindowCoeff" => (ℝ →L[ℝ] V)

private def polygonWeightedParameterField :
    (BoundedContinuousFunction αₛ (Y →L[ℝ] WindowCoeff)) →L[ℝ] Y →L[ℝ] Target :=
  let E := (polygonSurfaceLpEquiv (V := V) S d p).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L := E.comp (applyWeightedCoefficient window)
  let R := polygonConstantParameterField αₛ Y
  ((ContinuousLinearMap.compL ℝ Y (BoundedContinuousFunction αₛ WindowCoeff) Target) L).comp
    (((ContinuousLinearMap.compL ℝ Y (BoundedContinuousFunction αₛ Y) (BoundedContinuousFunction αₛ WindowCoeff)).flip R).comp
      BoundedContinuousFunction.applyCLM)

/-- One continuous linear parameter operator at each completed state. The
support and the original cylindrical weight are both carried by `window`. -/
def polygonParameterOperator [ProperSpace Z] [ProperSpace P]
    (bkg : BoundedContinuousFunction αₛ Z) (rd : W →L[ℝ] BoundedContinuousFunction αₛ Z)
    (win : Lp ℝ p ν) (C : P × Z → Y →L[ℝ] WindowCoeff)
    (D : Set (P × Z)) (hC : ContinuousOn C D) (b : X) : Y →L[ℝ] Target :=
  polygonWeightedParameterField (Y := Y) S d p win
    (boundedOpenComposition (α := αₛ) C D hC (relativeJetFeatures (P := P) bkg rd b))

/-- The joint section with the same native state and a Banach Hamiltonian parameter. -/
def polygonAffineParameterSection [ProperSpace Z] [ProperSpace P]
    (bkg : BoundedContinuousFunction αₛ Z) (rd : W →L[ℝ] BoundedContinuousFunction αₛ Z)
    (win : Lp ℝ p ν) {C : P × Z → Y →L[ℝ] WindowCoeff} {D : Set (P × Z)}
    (hC : ContinuousOn C D) (f : X → Target) (r : Y × X) : Target :=
  f r.2 + polygonParameterOperator S d p F bkg rd win C D hC r.2 r.1

variable [ProperSpace Z] [ProperSpace P]

/-- The perturbation acts in the literal weighted target on the original
punctured source. -/
theorem polygonParameterOperator_surface_ae
    (C₁ : P × Z → Y →L[ℝ] WindowCoeff) (U : Set (P × Z)) (hC₁ : ContinuousOn C₁ U) (b : X)
    (hb : b ∈ polygonSpatialRegion S d p F background read U) (r : Y) :
    polygonSurfaceLpEquiv S d p
      (polygonParameterOperator S d p F background read window C₁ U hC₁ b r) =ᵐ[ν] fun w ↦
      C₁ (b.2, background w + read b.1 w) r (window w) := by
  let f := relativeJetFeatures background read b
  let B := boundedOpenComposition C₁ U hC₁ f
  let R := polygonConstantParameterField αₛ Y r
  let D := BoundedContinuousFunction.applyCLM B R
  change polygonSurfaceLpEquiv S d p ((polygonSurfaceLpEquiv S d p).symm
    (applyWeightedCoefficient window D)) =ᵐ[ν] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  filter_upwards [applyWeightedCoefficient_ae window D] with w hw
  rw [hw]
  change (BoundedContinuousFunction.applyCLM B R) w (window w) = _
  rw [BoundedContinuousFunction.applyCLM_apply, polygonConstantParameterField_apply,
    boundedOpenComposition_apply C₁ U hC₁ hb, relativeJetFeatures_apply]


/-- The family of operators is smooth in the actual completed state. -/
theorem contDiffOn_polygonParameterOperator
    {C₁ : P × Z → Y →L[ℝ] WindowCoeff} {U : Set (P × Z)}
    (hU : IsOpen U) (hC : ContDiffOn ℝ ∞ C₁ U) :
    ContDiffOn ℝ ∞ (polygonParameterOperator S d p F background read window C₁ U hC.continuousOn)
      (polygonSpatialRegion S d p F background read U) := by
  have hm : MapsTo (relativeJetFeatures (P := P) background read)
      (polygonSpatialRegion S d p F background read U) (boundedCompositionDomain U) := fun _ hb ↦ hb
  unfold polygonParameterOperator
  exact (polygonWeightedParameterField (Y := Y) S d p window).contDiff.comp_contDiffOn
    ((contDiffOn_boundedOpenComposition hU hC).comp (contDiff_relativeJetFeatures background read).contDiffOn
      hm)

/-- The derivative in a state direction is the actual derivative of the
finite coefficient with the same weighted compact window. -/
theorem fderiv_polygonParameterOperator_surface_ae
    {C₁ : P × Z → Y →L[ℝ] WindowCoeff} {U : Set (P × Z)}
    (hU : IsOpen U)
    (hC : ContDiffOn ℝ ∞ C₁ U) (b : X)
    (hb : b ∈ polygonSpatialRegion S d p F background read U) (v : X) (r : Y) :
    polygonSurfaceLpEquiv S d p
      (fderiv ℝ (polygonParameterOperator S d p F background read window C₁ U hC.continuousOn) b v r)
      =ᵐ[ν] fun w ↦ fderiv ℝ C₁ (b.2, background w + read b.1 w)
        (v.2, read v.1 w) r (window w) := by
  let f := relativeJetFeatures (P := P) background read
  let R := (constantParameterFeature (α := αₛ) (P := P) (Z := Z)).comp ((ContinuousLinearMap.snd ℝ W P).prod
    (read.comp (ContinuousLinearMap.fst ℝ W P)))
  have hf : HasFDerivAt f R b :=
    (constantParameterFeature (α := αₛ) (P := P) (Z := Z)).hasFDerivAt.comp b
      (((ContinuousLinearMap.snd ℝ W P).hasFDerivAt).prodMk
        ((read.comp (ContinuousLinearMap.fst ℝ W P)).hasFDerivAt.const_add background))
  obtain ⟨Φ, hΦ, hD⟩ := hasFDerivAt_boundedOpenComposition hU hC (f b) hb
  let L := polygonWeightedParameterField (V := V) (Y := Y) S d p window
  have hlin := (L.hasFDerivAt (x := boundedOpenComposition C₁ U hC.continuousOn (f b))).comp b
    (hD.comp b hf)
  have hderiv : fderiv ℝ (polygonParameterOperator S d p F background read window C₁ U hC.continuousOn) b =
      L.comp ((BoundedContinuousFunction.applyCLM Φ).comp R) := hlin.fderiv
  rw [hderiv]
  let D₁ := BoundedContinuousFunction.applyCLM Φ (R v)
  let D₂ := BoundedContinuousFunction.applyCLM D₁ (polygonConstantParameterField αₛ Y r)
  change polygonSurfaceLpEquiv S d p ((polygonSurfaceLpEquiv S d p).symm
    (applyWeightedCoefficient window D₂)) =ᵐ[ν] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  filter_upwards [applyWeightedCoefficient_ae window D₂] with w hw
  rw [hw]
  change (BoundedContinuousFunction.applyCLM D₁ (polygonConstantParameterField αₛ Y r)) w (window w) = _
  rw [BoundedContinuousFunction.applyCLM_apply, polygonConstantParameterField_apply]
  change (BoundedContinuousFunction.applyCLM Φ (R v)) w r (window w) = _
  rw [BoundedContinuousFunction.applyCLM_apply, hΦ, relativeJetFeatures_apply]
  rfl


/-- Joint smoothness needs properness of the finite features only. -/
theorem contDiffOn_polygonAffineParameterSection
    {C₁ : P × Z → Y →L[ℝ] WindowCoeff} {U : Set (P × Z)}
    (hU : IsOpen U) (hC : ContDiffOn ℝ ∞ C₁ U) (base : X → Target)
    (hBase : ContDiffOn ℝ ∞ base (polygonSpatialRegion S d p F background read U)) :
    ContDiffOn ℝ ∞ (polygonAffineParameterSection S d p F background read window hC.continuousOn base)
      ((univ : Set Y) ×ˢ polygonSpatialRegion S d p F background read U) := by
  have hSnd : MapsTo (Prod.snd : Y × X → X) ((univ : Set Y) ×ˢ polygonSpatialRegion S d p F background read U)
      (polygonSpatialRegion S d p F background read U) := fun _ hb ↦ hb.2
  exact (hBase.comp contDiffOn_snd hSnd).add
    (((contDiffOn_polygonParameterOperator S d p F background read window hU hC).comp
      contDiffOn_snd hSnd).clm_apply contDiffOn_fst)

/-- The parameter derivative reads the exact bounded native coefficient at
every state, without a finite-dimensional restriction on the parameter. -/
theorem hasFDerivAt_polygonAffineParameterSection_parameter
    {C₁ : P × Z → Y →L[ℝ] WindowCoeff} {U : Set (P × Z)}
    (hC₁ : ContinuousOn C₁ U) (base : X → Target) (b : X) (r : Y) :
    HasFDerivAt (fun q : Y ↦ polygonAffineParameterSection S d p F background read window hC₁ base (q,b))
      (polygonParameterOperator S d p F background read window C₁ U hC₁ b) r :=
  (polygonParameterOperator S d p F background read window C₁ U hC₁ b).hasFDerivAt.const_add (base b)

/-- At any parameter the fixed-parameter state derivative consists of the
original derivative and the actual derivative of its parameter coefficient. -/
theorem hasFDerivAt_polygonAffineParameterSection_state
    {C₁ : P × Z → Y →L[ℝ] WindowCoeff} {U : Set (P × Z)}
    (hU : IsOpen U) (hC : ContDiffOn ℝ ∞ C₁ U) (base : X → Target)
    (r : Y) (b : X) (hb : b ∈ polygonSpatialRegion S d p F background read U)
    {D : X →L[ℝ] Target} (hD : HasFDerivAt base D b) :
    HasFDerivAt (fun q ↦ polygonAffineParameterSection S d p F background read window hC.continuousOn base (r,q))
      (D + (fderiv ℝ (polygonParameterOperator S d p F background read window C₁ U hC.continuousOn) b).flip r)
      b := by
  let K := polygonParameterOperator S d p F background read window C₁ U hC.continuousOn
  have hKb : DifferentiableAt ℝ K b := ((contDiffOn_polygonParameterOperator S d p F background read window hU hC
    b hb).contDiffAt ((isOpen_polygonSpatialRegion S d p F background read hU).mem_nhds hb)).differentiableAt (by simp)
  have h := hKb.hasFDerivAt.clm_apply (hasFDerivAt_const r b)
  have hK : HasFDerivAt (fun q ↦ K q r) ((fderiv ℝ K b).flip r) b := by
    convert h using 1
    rw [ContinuousLinearMap.comp_zero, zero_add]
  exact hD.add hK

/-- At the central parameter the original state derivative and the true
Hamiltonian parameter operator are the joint derivative. -/
theorem hasFDerivAt_polygonAffineParameterSection_zero
    {C₁ : P × Z → Y →L[ℝ] WindowCoeff} {U : Set (P × Z)}
    (hU : IsOpen U) (hC : ContDiffOn ℝ ∞ C₁ U) (base : X → Target)
    (b : X) (hb : b ∈ polygonSpatialRegion S d p F background read U)
    {D : X →L[ℝ] Target} (hD : HasFDerivAt base D b) :
    HasFDerivAt (polygonAffineParameterSection S d p F background read window hC.continuousOn base)
      (D.comp (ContinuousLinearMap.snd ℝ Y X) +
        (polygonParameterOperator S d p F background read window C₁ U hC.continuousOn b).comp
          (ContinuousLinearMap.fst ℝ Y X)) ((0,b) : Y × X) := by
  let K := polygonParameterOperator S d p F background read window C₁ U hC.continuousOn
  have hKb : DifferentiableAt ℝ K b := ((contDiffOn_polygonParameterOperator S d p F background read window hU hC
    b hb).contDiffAt ((isOpen_polygonSpatialRegion S d p F background read hU).mem_nhds hb)).differentiableAt (by simp)
  let π₁ := ContinuousLinearMap.fst ℝ Y X
  let π₂ := ContinuousLinearMap.snd ℝ Y X
  have hstate := hD.comp ((0,b) : Y × X) π₂.hasFDerivAt
  have hparam := (hKb.hasFDerivAt.comp ((0,b) : Y × X) π₂.hasFDerivAt).clm_apply π₁.hasFDerivAt
  have hpar : HasFDerivAt (fun q : Y × X ↦ K q.2 q.1) ((K b).comp π₁) ((0,b) : Y × X) := by
    have he : (((K ∘ ⇑π₂) ((0,b) : Y × X)).comp π₁) +
          ((fderiv ℝ K b).comp π₂).flip (π₁ (0,b)) = (K b).comp π₁ := by
      apply ContinuousLinearMap.ext
      intro q
      change K b (π₁ q) + (fderiv ℝ K b (π₂ q)) (0 : Y) = K b (π₁ q)
      rw [map_zero, add_zero]
    rwa [he] at hparam
  exact hstate.add hpar

end JainFirst.NativeInterface
