module

public import JainFirst.Unconditional.Polygon.Index.PolygonRoundBodyGauge
public import JainFirst.Unconditional.Polygon.Index.PolygonEndRotationCap
public import JainFirst.Unconditional.Polygon.Index.PolygonPhysicalChart
import all JainFirst.Unconditional.Polygon.Index.PolygonRoundBodyGauge
import all JainFirst.Unconditional.Polygon.Index.PolygonEndRotationCap
public import JainFirst.Unconditional.Polygon.Index.PolygonCollapseSource
public import JainFirst.Unconditional.Polygon.Index.ChordCapGeometry
import all JainFirst.Unconditional.Polygon.Index.PolygonPhysicalChart
import all JainFirst.Unconditional.Polygon.Index.PolygonCappedWinding
import all JainFirst.Floer.V4.PolygonCharts.ChordFlowRawEnd
import all JainFirst.Floer.Cards.ClassInvariant3Collars
import all JainFirst.Floer.Polygon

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
set_option quotPrecheck false in
local notation "Dₐ" => (selectedGeometry G φ a).polygonData n X d₀.val
set_option quotPrecheck false in
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val
set_option quotPrecheck false in
local notation "Rh" => harmonicAffineEndRadii d₀.val hn
set_option quotPrecheck false in
local notation "Q" => FloerGeometry.expand (selectedGeometry G φ a) n X d₀.val
local notation "B" i:max => FloerGeometry.stripDataAtEnd (Base) X i
local notation "XL" i:max => Fin.cases (X 0) (fun j ↦ X (Fin.castSucc j)) i
local notation "XU" i:max => Fin.cases (X (Fin.last n)) (fun j ↦ X (Fin.succ j)) i
set_option quotPrecheck false in
local notation "hσ" => (sphereProductForm_isSymplectic Dt).isNondegenerate
local notation "Y" => Fibre →L[ℝ] (Fin rk → ℂ)
set_option quotPrecheck false in
local notation "p₀" => u.toFun 0

set_option quotPrecheck false in
local notation "Filled" => FilledPolygon (Q)
  ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

/-- The selected cutoff removal followed by the compatible path to the round
structure, read in the extending physical product rotation frame. -/
def selectedPhysicalGauge (R : C(closedDisc, Dt → SO₃))
    (param : ChordInterval ⊕ ChordInterval) (w : d₀.val.surface) : Y :=
  Sum.elim (fun t ↦ scaledExcisionGauge M t w) (fun t ↦ roundBodyGauge M t w) param ∘L
    fixedRotationFrame p₀ (fun j ↦ (polygonRotationChange M R w j : M₃))

private theorem continuous_productRestriction {A W : Type} [TopologicalSpace A] [TopologicalSpace W]
    {D : Set ℂ} {f : A × ℂ → W} (hf : ContinuousOn f (Set.univ ×ˢ D)) :
    Continuous (fun p : A × D ↦ f (p.1,(p.2 : ℂ))) := by
  let j : A × D → A × ℂ := fun p ↦ (p.1,(p.2 : ℂ))
  have hj : Continuous j := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  exact hf.comp_continuous hj (fun p ↦ ⟨mem_univ _,p.2.property⟩)

private theorem continuous_selectedPhysicalGauge (R : C(closedDisc, Dt → SO₃)) :
    Continuous (fun p : (ChordInterval ⊕ ChordInterval) × d₀.val.surface ↦ selectedPhysicalGauge M R p.1 p.2) := by
  let f (p : ChordInterval × ℂ) : Y := scaledExcisionGauge M p.1 p.2
  have hf : ContinuousOn f (Set.univ ×ˢ d₀.val.surface) := continuousOn_scaledExcisionGauge M
  let aux₀ : C(ChordInterval × d₀.val.surface, Y) := ⟨fun p ↦ f (p.1,(p.2 : ℂ)),continuous_productRestriction hf⟩
  let aux₁ : C(ChordInterval × d₀.val.surface, Y) :=
    ⟨fun p ↦ roundBodyGauge M p.1 p.2, continuous_roundBodyGauge M⟩
  let e : (ChordInterval ⊕ ChordInterval) × d₀.val.surface ≃ₜ
      (ChordInterval × d₀.val.surface) ⊕ (ChordInterval × d₀.val.surface) := Homeomorph.sumProdDistrib
  let aux : ((ChordInterval × d₀.val.surface) ⊕ (ChordInterval × d₀.val.surface)) → Y :=
    Sum.elim aux₀ aux₁
  have haux' : Continuous aux :=
    continuous_sum_dom.mpr ⟨aux₀.continuous,aux₁.continuous⟩
  have haux : Continuous (fun p : (ChordInterval ⊕ ChordInterval) × d₀.val.surface ↦
      Sum.elim (fun t ↦ scaledExcisionGauge M t p.2) (fun t ↦ roundBodyGauge M t p.2) p.1) := by
    apply (haux'.comp e.continuous).congr
    rintro ⟨t | t, w⟩ <;> rfl
  exact haux.clm_comp ((continuous_fixedRotationFrame p₀).comp
    ((continuous_polygonRotationChange M R).comp continuous_snd))

private theorem selectedRoundACS_apply (v : Fibre) :
    (selectedRoundACS (u := u)).toLinearMap v = (J₀).toEndomorphism p₀ v := by
  rw [selectedRoundACS, AlmostComplexStructure.transport_toLinearMap,
    SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
  rfl

/-- The selected cutoff-removal and body-to-round gauges extend together
across the actual chord intervals. Their restriction there is the same
physical cap gauge in each member of each family. -/
theorem exists_selectedPhysicalGauge_extension
    (U : Filled) (hU : U.solution = u) (R : C(closedDisc, Dt → SO₃)) (hR : ∀ w : closedDisc, TiltedTorus.productRotation (R w) p₀ = U.map w) :
    ∃ F : C((ChordInterval ⊕ ChordInterval) × closedDisc, Y),
      (∀ param w, F (param,(Q).embed w) = selectedPhysicalGauge M R param w) ∧
      ∀ param i t, F (param,(Q).endBoundary i t) = excisionCapGauge M i ∘L
        physicalRotationChartFrame p₀ (selectedEndChart M i)
          (fun j ↦ (reverseHeightReadout (G := G) (φ := φ) (a := a) (X := X) (d₀ := d₀) R i (0,t) j : M₃)) := by
  let Par := ChordInterval ⊕ ChordInterval
  let T (i : Fin (n+1)) (q : Sq) := reverseHeightReadout (G := G) (φ := φ) (a := a) (X := X) (d₀ := d₀) R i q
  let y (i : Fin (n+1)) (q : Sq) := TiltedTorus.productRotation (T i q) p₀
  let ψ := selectedEndChart M
  let principal (i : Fin (n+1)) (q : Sq) := (J₀).chartPushforward (ψ i).toOpenPartialHomeomorph (ψ i (y i q))
  let C (i : Fin (n+1)) (q : Sq) := physicalRotationChartFrame p₀ (ψ i) (fun j ↦ (T i q j : M₃))
  let β (param : Par) : ℝ := Sum.elim Subtype.val (fun _ ↦ 0) param
  let g (i : Fin (n+1)) (v : Par × Sq) : Y :=
    endHat M i ∘L Ring.inverse (complexPathFrame (principal i v.2) (endJ M i) (β v.1)) ∘L C i v.2
  choose a₀ ha₀ hA using fun i ↦ exists_closedRoundEndChart M i
  let b (i : Fin (n+1)) := Real.exp (-(a₀ i + 1))
  have hb (i : Fin (n+1)) : 0 < b i := Real.exp_pos _
  let S (i : Fin (n+1)) : Set (Par × Sq) := {q | (q.2.1 : ℝ) ≤ b i}
  have endPt (i : Fin (n+1)) (t : ChordInterval) : y i (0,t) = (selectedEndChord M i).val chordStart :=
    rotationAtEndChord M U R hR i t
  have P₀ (i : Fin (n+1)) (t : ChordInterval) : principal i (0,t) = endJ M i := by
    change (J₀).chartPushforward (ψ i).toOpenPartialHomeomorph (ψ i (y i (0,t))) = _
    rw [endPt, (selectedEndChord_spec M i).2.1]
    exact (selectedEndChord_spec M i).2.2.2.2.1
  have hdep (i : Fin (n+1)) {q : Sq} (hr : q.1 ≠ 0) (hq : (q.1 : ℝ) ≤ b i) :
      a₀ i < signedStripTailLength (decide (i = 0)) (collarStripPoint i q) := by
    have hr' : 0 < (q.1 : ℝ) := lt_of_le_of_ne q.1.property.1 (fun h ↦ hr (Subtype.ext h.symm))
    have hlog : Real.log (q.1 : ℝ) ≤ -(a₀ i + 1) := by
      simpa only [b, Real.log_exp] using Real.log_le_log hr' hq
    have hrq : signedStripTailLength (decide (i = 0)) (collarStripPoint i q) = -Real.log (q.1 : ℝ) := by
      by_cases h : i = 0 <;> simp [collarStripPoint, signedStripTailLength, h]
    rw [hrq]
    linarith
  have hread (i : Fin (n+1)) {q : Sq} (hr : q.1 ≠ 0) (hq : (q.1 : ℝ) ≤ b i) :
      y i q ∈ (ψ i).source ∧ endP M i (collarStripPoint i q) = principal i q := by
    have hclosed : collarStripPoint i q ∈ Floer.closedStrip := (collarStripPoint_mem i q).2
    have h := hA i (collarStripPoint i q) hclosed (hdep i hr hq)
    change (y i q) ∈ (ψ i).source ∧ endP M i (collarStripPoint i q) =
      (J₀).chartPushforward (ψ i).toOpenPartialHomeomorph (ψ i (y i q))
    rw [show y i q = _ from rotationAtOriginalEnd U hU R hR i q hr]
    exact h
  have hsrc (i : Fin (n+1)) (q : Par × Sq) (hq : q ∈ S i) : y i q.2 ∈ (ψ i).source := by
    by_cases hr : q.2.1 = 0
    · rcases q with ⟨param,r,t⟩
      change r = (0 : ChordInterval) at hr
      subst r
      rw [endPt]
      exact (selectedEndChord_spec M i).1
    · exact (hread i hr hq).1
  have hu (i : Fin (n+1)) (q : Par × Sq) (hq : q ∈ S i) :
      IsUnit (complexPathFrame (principal i q.2) (endJ M i) (β q.1)) := by
    have hβ : 0 ≤ β q.1 ∧ β q.1 ≤ 1 := by
      rcases q.1 with t | t
      · exact t.property
      · exact ⟨le_rfl,zero_le_one⟩
    apply (isUnit_complexPathFrame_and_norm_inverse_le (endJ_mul_self M i) hβ.1 hβ.2 ?_).1
    by_cases hr : q.2.1 = 0
    · rcases q with ⟨param,r,t⟩
      change r = (0 : ChordInterval) at hr
      subst r
      simp [P₀]
    · have hq' := hdep i hr hq
      rw [← (hread i hr hq).2]
      exact selectedEnd_small M i (collarStripPoint_mem i q.2).2 (by linarith [ha₀ i])
  have hβ : Continuous β := continuous_sum_dom.mpr ⟨continuous_subtype_val,continuous_const⟩
  have hC (i : Fin (n+1)) : ContinuousOn (fun q : Par × Sq ↦ C i q.2) (S i) := by
    intro q hq
    have h := continuousAt_physicalRotationChartFrame p₀ (ψ i) (T i q.2) (hsrc i q hq)
    have hT : Continuous (fun q : Par × Sq ↦ fun j ↦ (T i q.2 j : M₃)) :=
      (continuous_reverseHeightReadout (G := G) (φ := φ) (a := a) (X := X)
        (d₀ := d₀) R i).comp continuous_snd
    exact h.comp_continuousWithinAt hT.continuousWithinAt
  have hY (i : Fin (n+1)) : Continuous (y i) := by
    apply continuous_pi
    intro j
    have hraw := (continuous_apply j).comp
      (continuous_reverseHeightReadout (G := G) (φ := φ) (a := a) (X := X) (d₀ := d₀) R i)
    have h' : Continuous (fun q : Sq ↦ ofLp (y i q j : Vec3)) := by
      have hc : Continuous (fun x : M₃ ↦ x *ᵥ ofLp (p₀ j : Vec3)) :=
        continuous_id.matrix_mulVec continuous_const
      refine (hc.comp hraw).congr ?_
      intro q
      exact (TiltedTorus.sphereRotation_coordinates (T i q j) (p₀ j)).symm
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp h').subtype_mk _
  have hP (i : Fin (n+1)) : ContinuousOn (fun q : Par × Sq ↦ principal i q.2) (S i) :=
    (contDiffOn_partialChartStructure J₀ (ψ i)).continuousOn.comp
      ((ψ i).contMDiffOn.continuousOn.comp ((hY i).comp continuous_snd).continuousOn (hsrc i))
      (fun q hq ↦ (ψ i).map_source (hsrc i q hq))
  have hg (i : Fin (n+1)) : ContinuousOn (g i) (S i) := by
    have hβ' : ContinuousOn (fun q : Par × Sq ↦ β q.1) (S i) :=
      (hβ.comp continuous_fst).continuousOn
    have hframe : ContinuousOn (fun q : Par × Sq ↦ complexPathFrame (principal i q.2) (endJ M i) (β q.1)) (S i) :=
      ((continuousOn_const.sub hβ').smul (hP i)).add ((continuousOn_const.add hβ').smul continuousOn_const)
    have hinv : ContinuousOn (fun q : Par × Sq ↦
        Ring.inverse (complexPathFrame (principal i q.2) (endJ M i) (β q.1))) (S i) := by
      intro q hq
      have hui := hu i q hq
      have hi := (contDiffAt_ringInverse ℝ (n := 0) hui.unit).continuousAt
      rw [IsUnit.unit_spec] at hi
      exact hi.comp_continuousWithinAt
        (f := fun q : Par × Sq ↦ complexPathFrame (principal i q.2) (endJ M i) (β q.1)) (hframe q hq)
    exact continuousOn_const.clm_comp (hinv.clm_comp (hC i))
  let f : C(Par × d₀.val.surface, Y) := ⟨fun p ↦ selectedPhysicalGauge M R p.1 p.2,
    continuous_selectedPhysicalGauge M R⟩
  have htail (i : Fin (n+1)) (param : Par) (r t : ChordInterval) (hr : r ≠ 0) (hb' : (r : ℝ) ≤ b i) :
      g i (param,(r,t)) = f (param,localCollarPoint (D := Dₐ) i r t) := by
    let q := collarStripPoint i (r,t)
    let w := localCollarPoint (D := Dₐ) i r t
    have hq := collarStripPoint_mem i (r,t)
    have hd := hdep i (q := (r,t)) hr hb'
    have hqB : q ∈ endDeep (decide (i = 0)) (selectedEndModel M i).start :=
      endDeep_of_collar M i hq.2 (by linarith [ha₀ i])
    have hcharts : ((Dₐ).endChart i) = (Kd).endChart i := by
      rw [selectedGeometry_eq, blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_chart]
    have he : ((Kd).endChart i).toFun q = w := by
      rw [← hcharts]
      change ((Dₐ).endChart i).toFun (collarStripPoint i (r,t)) =
        ((Dₐ).endChart i).positivePoint (-Real.log (r : ℝ)) t
      simp only [StripLikeEnd.positivePoint, collarStripPoint, neg_neg]
    have hRchart : ((Rh).chart i).toFun q = w := ((selectedEndModel M i).end_eq hq).symm.trans he
    have hqcoord : (Rh).chartCoordinate i w = q := by
      rw [← hRchart]
      exact (Rh).chartCoordinate_chart i (show q ∈ Floer.closedStrip from hq.2)
    have hdepth : selectedDeepDepth M i - 1 / 4 < (Rh).endDepth i w := by
      rw [endDepth_eq_signed, hqcoord]
      linarith [ha₀ i]
    have hb1 : endBeta M i q = 1 := stripTailModelCutoff_eq_one _ _ (by linarith [ha₀ i])
    have hs := (hA i q hq.2 hd).1
    have hPP := (hread i (q := (r,t)) hr hb').2
    have hc := rotationAtOriginalEnd_comp M U hU R hR i (r,t) hr hqB hs
    have hf' (t' : ChordInterval) :
        scaledExcisionGauge M t' w ∘L fixedRotationFrame p₀ (fun j ↦ (polygonRotationChange M R w j : M₃)) =
          endHat M i ∘L Ring.inverse (complexPathFrame (principal i (r,t)) (endJ M i) (t' : ℝ)) ∘L C i (r,t) := by
      rw [scaledExcisionGauge_eq_end M t' w.property hdepth, hqcoord, scaledEndGauge, hb1, mul_one, hPP]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [ContinuousLinearMap.comp_apply]
      exact congrArg (fun k : Fibre ↦ endHat M i
        (Ring.inverse (complexPathFrame (principal i (r,t)) (endJ M i) (t' : ℝ)) k)) (hc v)
    rcases param with s | s
    · exact (hf' s).symm
    · have hJ' (v : Fibre) := selectedBodyJ_eq_round_on_deep M i hqB hs (hA i q hq.2 hd).2 v
      have hACS : selectedBodyACS M w = selectedRoundACS (u := u) := by
        apply AlmostComplexStructure.toLinearMap_injective
        refine LinearMap.ext fun v ↦ ?_
        have hJV : selectedBodyJ M (w : ℂ) v = (J₀).toEndomorphism p₀ v :=
          (congrArg (fun k : ℂ ↦ selectedBodyJ M k v) he).symm.trans (hJ' v)
        have hCV := DFunLike.congr_fun (selectedBodyJ_eq M w.property) v
        exact hCV.symm.trans (hJV.trans (selectedRoundACS_apply (u := u) v).symm)
      change _ = roundBodyGauge M s w ∘L fixedRotationFrame p₀ (fun j ↦ (polygonRotationChange M R w j : M₃))
      rw [roundBodyGauge_eq_of_round M s w hACS]
      exact (hf' 0).symm
  obtain ⟨F,hF,hE⟩ := exists_parameterExtension_of_deepCollars Q f b hb g hg htail
  refine ⟨F,hF,fun param i t ↦ ?_⟩
  rw [hE]
  change endHat M i ∘L Ring.inverse (complexPathFrame (principal i (0,t)) (endJ M i) (β param)) ∘L C i (0,t) = _
  rw [P₀, complexPathFrame, ← add_smul, show (1 - β param) + (1 + β param) = 2 by ring, excisionCapGauge,
    ContinuousLinearMap.comp_assoc]


theorem polygonRotationChange_fixes
    (U : Filled) (hU : U.solution = u) (R : C(closedDisc, Dt → SO₃)) (hR : ∀ w : closedDisc, TiltedTorus.productRotation (R w) p₀ = U.map w) (w : d₀.val.surface) :
    TiltedTorus.productRotation (polygonRotationChange M R w) p₀ = p₀ := by
  let R₀ := M.A.transport.rotation w
  let S := polygonRotationChange M R w
  have h := M.A.transport.rotation_base_eq w w.property
  have h' : TiltedTorus.productRotation (R ((Q).embed w)) p₀ = u.toFun w := by
    rw [hR, U.map_eq, hU]
  apply (TiltedTorus.productRotation R₀).injective
  change TiltedTorus.productRotation R₀ (TiltedTorus.productRotation S p₀) =
    TiltedTorus.productRotation R₀ p₀
  have he : (fun j ↦ (R₀ j * S j)) = R ((Q).embed w) := by
    funext j
    simp [R₀,S,polygonRotationChange]
  calc
    _ = TiltedTorus.productRotation (fun j ↦ R₀ j * S j) p₀ :=
      (congrFun (productRotation_mul R₀ S) p₀).symm
    _ = u.toFun w := by rw [he, h']
    _ = _ := h.symm

/-- The selected original and filled models agree at the join of the two deformations. -/
theorem selectedPhysicalGauge_extension_join
    (R : C(closedDisc, Dt → SO₃))
    (F : C((ChordInterval ⊕ ChordInterval) × closedDisc, Y))
    (hF : ∀ param w, F (param,(Q).embed w) = selectedPhysicalGauge M R param w) (w : closedDisc) :
    F (Sum.inl 0,w) = F (Sum.inr 1,w) := by
  have h : (fun w : closedDisc ↦ F (Sum.inl 0,w)) = (fun w : closedDisc ↦ F (Sum.inr 1,w)) :=
    Continuous.ext_on (Q).dense_range_embed
      (F.continuous.comp (continuous_const.prodMk continuous_id))
      (F.continuous.comp (continuous_const.prodMk continuous_id)) (by
        rintro _ ⟨v,rfl⟩
        simp [hF, selectedPhysicalGauge])
  exact congrFun h w

/-- At the round endpoint the extending gauge is complex-linear for the
reference round structure on the whole filled source. -/
theorem selectedPhysicalGauge_extension_round_complex
    (U : Filled) (hU : U.solution = u) (R : C(closedDisc, Dt → SO₃)) (hR : ∀ w : closedDisc, TiltedTorus.productRotation (R w) p₀ = U.map w)
    (F : C((ChordInterval ⊕ ChordInterval) × closedDisc, Y))
    (hF : ∀ param w, F (param,(Q).embed w) = selectedPhysicalGauge M R param w) (w : closedDisc) (v : Fibre) :
    F (Sum.inr 0,w) ((J₀).toEndomorphism p₀ v) = Complex.I • F (Sum.inr 0,w) v := by
  let A (w : closedDisc) := (F (Sum.inr 0,w) : Y) ((J₀).toEndomorphism p₀ v)
  let Bw (w : closedDisc) := Complex.I • (F (Sum.inr 0,w) : Y) v
  have hc : Continuous (fun w : closedDisc ↦ F (Sum.inr 0,w)) :=
    F.continuous.comp (continuous_const.prodMk continuous_id)
  have he : ∀ w : d₀.val.surface, A ((Q).embed w) = Bw ((Q).embed w) := by
    intro w
    let S := polygonRotationChange M R w
    have hs : TiltedTorus.productRotation S p₀ = p₀ := polygonRotationChange_fixes M U hU R hR w
    change F (Sum.inr 0,(Q).embed w) ((J₀).toEndomorphism p₀ v) =
      Complex.I • F (Sum.inr 0,(Q).embed w) v
    rw [hF]
    change roundBodyGauge M 0 w (fixedRotationFrame p₀ (fun j ↦ (S j : M₃))
      ((J₀).toEndomorphism p₀ v)) =
      Complex.I • roundBodyGauge M 0 w (fixedRotationFrame p₀ (fun j ↦ (S j : M₃)) v)
    let J (q : P) : Fibre →L[ℝ] Fibre := (J₀).toEndomorphism q
    have hc' := rotationTangent_intertwines p₀ S v
    change graphPolygonRotationTangent p₀ S (J p₀ v) =
      J (TiltedTorus.productRotation S p₀) (graphPolygonRotationTangent p₀ S v) at hc'
    have hcd : graphPolygonRotationTangent p₀ S (J p₀ v) = J p₀ (graphPolygonRotationTangent p₀ S v) :=
      hc'.trans (congrArg (fun q : P ↦ J q (graphPolygonRotationTangent p₀ S v)) hs)
    rw [fixedRotationFrame_apply p₀ S hs, fixedRotationFrame_apply p₀ S hs]
    rw [show (J₀).toEndomorphism p₀ v = J p₀ v from rfl, hcd]
    let v' : Fibre := graphPolygonRotationTangent p₀ S v
    have hv' : selectedBodyPathMatrix M 0 w v' = J p₀ v' := by
      rw [selectedBodyPathMatrix, selectedBodyCompatiblePath_zero]
      exact selectedRoundACS_apply (u := u) v'
    exact (congrArg (roundBodyGauge M 0 w) hv'.symm).trans (roundBodyGauge_complex M 0 w v')
  have hA : Continuous A := hc.clm_apply continuous_const
  have hB : Continuous Bw :=
    (continuous_const : Continuous (fun _ : closedDisc ↦ Complex.I)).smul
      (hc.clm_apply (continuous_const : Continuous (fun _ : closedDisc ↦ v)))
  have h : A = Bw := Continuous.ext_on (Q).dense_range_embed hA hB (by
    rintro _ ⟨w',rfl⟩
    exact he w')
  exact congrFun h w


end ExtendPolygonGauge
end JainFirst.Unconditional.Polygon.Index

#print axioms JainFirst.Unconditional.Polygon.Index.exists_selectedPhysicalGauge_extension
#print axioms JainFirst.Unconditional.Polygon.Index.selectedPhysicalGauge_extension_round_complex
