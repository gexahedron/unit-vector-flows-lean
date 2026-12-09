module

public import JainFirst.Unconditional.Polygon.Index.PolygonRoundBodyGauge
public import JainFirst.Unconditional.Polygon.Index.PolygonCappedBoundaryMatch
public import JainFirst.Unconditional.Polygon.Index.PolygonScalarPhase
public import JainFirst.Unconditional.Polygon.Index.PolygonPhysicalGauge
import all JainFirst.Unconditional.Polygon.Index.PolygonRoundComplexFrame
import all JainFirst.Unconditional.Polygon.Index.PolygonEndRotationCap
public import JainFirst.Unconditional.Polygon.Index.PolygonEndRotationCap
public import JainFirst.Unconditional.Polygon.Index.PolygonPhaseTransport
public import JainFirst.Unconditional.Polygon.Index.PolygonEndCapReference
public import JainFirst.Unconditional.Polygon.Index.GraphCappedClass
public import JainFirst.Unconditional.Polygon.Orbit.SelectedStableLaw
public import JainFirst.Floer.DeterminantBoundaryDegree
import all JainFirst.Unconditional.Polygon.Index.PolygonPhysicalGauge
import all JainFirst.Unconditional.Polygon.Index.GraphCappedClass
import all JainFirst.Unconditional.Polygon.Index.ChordCapGeometry
import all JainFirst.Unconditional.Polygon.Index.AmbientMaslov
import all JainFirst.Floer.Cards.ClassInvariant3Collars
import all JainFirst.Floer.AffineAnchoredEndCharts
public import JainFirst.Unconditional.Polygon.Index.PolygonCollapseSource
public import JainFirst.Unconditional.Polygon.Index.ChordCapGeometry
import all JainFirst.Unconditional.Polygon.Index.PolygonPhysicalChart
import all JainFirst.Unconditional.Polygon.Index.PolygonCappedWinding
import all JainFirst.Floer.V4.PolygonCharts.ChordFlowRawEnd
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

open JainFirst.DiscSobolev JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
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


/-- The selected side section is the actual graph-brane determinant ray. -/
theorem selectedSideBoundary_ray
    (U : Filled) (i : Fin (n + 1)) (t : ChordInterval)
    (p : (NativeInterface.V2.graphBranes G φ (V2.decoration (FloerGeometry.sideLabels X i))).carrier)
    (hp : (NativeInterface.V2.graphBranes G φ (V2.decoration (FloerGeometry.sideLabels X i))).embedding p =
      U.map (boundaryInclusion ((Q).sideArc i t))) :
    (((selectedSideBoundary U i t).val).2 : ℂ) ∈
      determinantSquareRay (roundReferencePlane_isRealForm Dt)
        (graphBraneComplexPlane_isRealForm G φ (FloerGeometry.sideLabels X i) p) := by
  let c (y : P) : ℂ := graphBraneDeterminantSection G φ (FloerGeometry.sideLabels X i) y
  have hc : c ((NativeInterface.V2.graphBranes G φ (V2.decoration (FloerGeometry.sideLabels X i))).embedding p) =
      c (U.map (boundaryInclusion ((Q).sideArc i t))) := congrArg c hp
  rw [selectedSideBoundary_val U i t]
  change c (U.map (boundaryInclusion ((Q).sideArc i t))) ∈ _
  rw [← hc]
  exact graphBraneDeterminantSection_ray G φ (FloerGeometry.sideLabels X i) p

/-- The selected oriented end section is the actual chord-cap determinant ray. -/
theorem selectedOrientedEndBoundary_ray (i : Fin (n + 1)) (t : ChordInterval) :
    let t' := geometricEndTime i t
    let g := roundGraphHeightChordOfSameHamiltonian G φ (XL i) (XU i) (B i)
      (selectedStripDataAtEnd_hamiltonian (G := G) (φ := φ) X i) (selectedEndChord M i)
    let r := referenceChordCapModel G φ (XL i) (XU i) g
    (((selectedOrientedEndBoundary (G := G) (φ := φ) (a := a) (X := X) (x := x) (z := z) i t).val).2 : ℂ) ∈
      determinantSquareRay (roundReferencePlane_isRealForm Dt)
        (capCoordinates_isRealForm G φ (XL i) (XU i) r t') := by
  let t' := geometricEndTime i t
  let g := roundGraphHeightChordOfSameHamiltonian G φ (XL i) (XU i) (B i)
    (selectedStripDataAtEnd_hamiltonian (G := G) (φ := φ) X i) (selectedEndChord M i)
  let r := referenceChordCapModel G φ (XL i) (XU i) g
  have hg : (selectedHeightEnd (G := G) (φ := φ) (a := a) (X := X) (x := x) (z := z) i) = g := by
    apply Subtype.ext
    rw [selectedHeightEnd_val]
    exact selectedEndChord_endPaths M i
  have hr := ChordBoundarySection.ray_of_model G φ (XL i) (XU i)
    (referenceChordBoundarySection G φ (XL i) (XU i) g) r t'
  have he : selectedOrientedEndBoundary (G := G) (φ := φ) (a := a) (X := X) (x := x) (z := z) i t =
      (referenceChordBoundarySection G φ (XL i) (XU i) g).sectionMap t' := by
    unfold selectedOrientedEndBoundary
    by_cases hi : i = 0
    · rw [ite_eq_left hi, reverseChord_apply, selectedEndBoundary, hg]
      have ht : t' = unitInterval.symm t := by
        change geometricEndTime i t = _
        rw [geometricEndTime, ite_eq_left hi]
        rfl
      rw [ht]
      rfl
    · rw [ite_eq_right hi, selectedEndBoundary, hg]
      have ht : t' = t := by
        change geometricEndTime i t = _
        rw [geometricEndTime, ite_eq_right hi]
      rw [ht]
      rfl
  dsimp only
  rw [he]
  exact hr


/-- A side point in the original punctured surface belongs to its labelled
arc in the actual expanded boundary. -/
private theorem exists_sideArc_eq_embed (i : Fin (n + 1)) (w : d₀.val.surface)
    (hw : (w : ℂ) ∈ d₀.val.side i) : ∃ t, boundaryInclusion ((Q).sideArc i t) = (Q).embed w := by
  let lo := if i.val = 0 then (Q).endAngle (Fin.last n) - 2 * Real.pi
    else (Q).endAngle ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩
  have he : ((Q).embed w : ℂ) ∈ (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) '' Ioo lo ((Q).beginAngle i) := by
    rw [← (Q).side_embed i]
    exact ⟨w,hw,rfl⟩
  obtain ⟨θ,hθ,hθw⟩ := he
  have hlo : lo < (Q).beginAngle i := ((Q).sideArc_angleBounds i).1
  let t : ChordInterval := ⟨(θ-lo)/((Q).beginAngle i-lo),div_nonneg (sub_nonneg.mpr hθ.1.le)
    (sub_nonneg.mpr hlo.le),(div_le_one (sub_pos.mpr hlo)).2 (by linarith [hθ.2])⟩
  refine ⟨t,Subtype.ext ?_⟩
  change Complex.exp (((lo + ((Q).beginAngle i - lo) * (t : ℝ) : ℝ) : ℂ) * Complex.I) = _
  have ht : lo + ((Q).beginAngle i - lo) * (t : ℝ) = θ := by
    dsimp only [t]
    rw [← mul_div_assoc, mul_comm ((Q).beginAngle i - lo), mul_div_cancel_right₀ _ (sub_ne_zero.mpr hlo.ne')]
    ring
  rwa [ht]

/-! Read the physical section of the capped pair map through the actual
extending round endpoint of the analytic gauge. -/

open Bundle CategoryTheory
open scoped unitInterval

local notation "P₂" => diskBoundaryPair 2
local notation "Tdet" => roundDeterminantPair (E := Eg)
local notation "TR" => IsMaximalTotallyReal (imagUnit rk)

private theorem selectedCappedWinding_eq_maslov
    (U : Filled) (hU : U.solution = u) (R : C(closedDisc, Dt → SO₃)) (hR : ∀ w : closedDisc, TiltedTorus.productRotation (R w) p₀ = U.map w)
    (W : P₂ ⟶ Tdet)
    (hbase : ∀ y, (TopPair.Hom.fst W y).proj = U.map (standardToComplexDisc y))
    (hSide : ∀ i t, TopPair.Hom.fst W (complexToStandardDisc (boundaryInclusion ((Q).sideArc i t))) =
      (selectedSideBoundary U i t).val)
    (hCap : ∀ i t, TopPair.Hom.fst W (complexToStandardDisc ((Q).endBoundary i t)) =
      (selectedOrientedEndBoundary (G := G) (φ := φ) (a := a) (X := X) (x := x) (z := z) i t).val) :
    ∃ (L : ℝ) (cut : ExcisionCut M L),
      let γ := selectedGraphCaps M
      (excisionLoop M γ cut).maslovIndex = complexLineSectionWinding W complexOrientedDiskClass := by
  let γ := selectedGraphCaps M
  obtain ⟨F,hF,hE'⟩ := exists_selectedPhysicalGauge_extension M U hU R hR
  have hE (param : ChordInterval ⊕ ChordInterval) (i : Fin (n+1)) (t : ChordInterval) :
      F (param,(Q).endBoundary i t) = excisionCapGauge M i ∘L geometricCapReadout M R i t := hE' param i t
  obtain ⟨L,cut,b,hb,hmatch⟩ := exists_selectedCollapse_plane_match M U hU R hR γ F hF hE
  let Lₐ := excisionLoop M γ cut
  obtain ⟨e,A,heRef,hA,hmap⟩ := exists_selectedPhysicalComplexFrame M U hU R hR F hF hE
  let I₁ : ∀ τ w, (F (τ,w)).IsInvertible := selectedPhysicalGauge_extension_isInvertible M U hU R hR F hF hE
  let b₀ : C(Circle, closedDisc) := boundaryInclusion.comp b
  let C := transportedGauge F b₀
  let T : C((ChordInterval ⊕ ChordInterval) × Circle, (Fin rk → ℂ) →L[ℝ] (Fin rk → ℂ)) :=
    ⟨C, continuous_transportedGauge F b₀ (I₁ (Sum.inl 1))⟩
  let transportedPlane (p : (ChordInterval ⊕ ChordInterval) × Circle) := (circlePlanes Lₐ p.2).map (T p).toLinearMap
  have hTrans (param : ChordInterval ⊕ ChordInterval) (w : Circle) (V' : Submodule ℝ Fibre)
      (h : circlePlanes Lₐ w = V'.map (F (Sum.inl 1,b₀ w)).toLinearMap) :
      transportedPlane (param,w) = V'.map (F (param,b₀ w)).toLinearMap := by
    change (circlePlanes Lₐ w).map (transportedGauge F b₀ (param,w)).toLinearMap = _
    rw [h]
    exact transportedGauge_map F b₀ (I₁ (Sum.inl 1)) (param,w) V'
  have hEndFixed (param : ChordInterval ⊕ ChordInterval) (w : Circle) (i : Fin (n+1)) (t : ChordInterval)
      (hw : b₀ w = (Q).endBoundary i t) : T (param,w) = ContinuousLinearMap.id ℝ (Fin rk → ℂ) := by
    change (F (param,b₀ w)) ∘L (F (Sum.inl 1,b₀ w)).inverse = _
    rw [show F (param,b₀ w) = F (Sum.inl 1,b₀ w) by rw [hw,hE,hE]]
    exact (I₁ (Sum.inl 1) (b₀ w)).self_comp_inverse
  have hTR (p : (ChordInterval ⊕ ChordInterval) × Circle) : TR (transportedPlane p) := by
    rcases p with ⟨param,w⟩
    rcases hmatch w with ⟨i,z',hz',hw,heq⟩ | ⟨i,t,hw,heq⟩
    · have hArc : b₀ w = (Q).embed z' := hw
      have hparam := hTrans param w (physicalSidePlane M R i z') (by
        rw [hArc]
        exact heq)
      rw [hparam, show b₀ w = (Q).embed z' from hw, hF]
      exact selectedPhysicalGauge_physicalSidePlane_totallyReal M U hU R hR param i z' hz'
    · change TR ((circlePlanes Lₐ w).map (T (param,w)).toLinearMap)
      rw [hEndFixed param w i t hw]
      change TR ((circlePlanes Lₐ w).map LinearMap.id)
      rw [Submodule.map_id]
      exact circlePlanes_isMaximalTotallyReal Lₐ w
  obtain ⟨phase,hWind,hPhase⟩ := exists_determinantPhase_readback (roundComplexTangentCore Dt)
    U.map A hA W hbase realSubspace_isMaximalTotallyReal (roundReferencePlane_isRealForm Dt) e.toLinearEquiv heRef
  have hRead (w : Circle) (L' : Submodule ℝ Fibre)
      (hL : (transportedPlane (Sum.inr 0,w)) = L'.map (F (Sum.inr 0,b₀ w)).toLinearMap)
      {Lphys : Submodule ℝ (Dt → ℂ)} (hphys : IsComplexRealForm Lphys)
      (hImage : L'.map (roundPhysicalCoordinates (u := u) U R (b₀ w)).toLinearMap = Lphys)
      (hRay : ((TopPair.Hom.fst W (complexToStandardDisc (b₀ w))).2 : ℂ) ∈
        determinantSquareRay (roundReferencePlane_isRealForm Dt) hphys) :
      (phase (b w) : ℂ) = realSubspace_isMaximalTotallyReal.maslovPhase (hTR (Sum.inr 0,w)) := by
    let Ar := (A (b₀ w)).toLinearEquiv
    have hMap : ((transportedPlane (Sum.inr 0,w)).map (e.toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      (Ar.toLinearMap.restrictScalars ℝ) = Lphys := by
      rw [hL, ← Submodule.map_comp, ← Submodule.map_comp, ← hImage]
      congr 1
      apply LinearMap.ext
      intro v
      exact hmap (b₀ w) v
    exact hPhase (b w) (hTR (Sum.inr 0,w)) hphys hMap hRay
  have hRound (w : Circle) : (phase (b w) : ℂ) = realSubspace_isMaximalTotallyReal.maslovPhase (hTR (Sum.inr 0,w)) := by
    rcases hmatch w with ⟨i,z',hz',hw,heq⟩ | ⟨i,t,hw,heq⟩
    · obtain ⟨t,ht⟩ := exists_sideArc_eq_embed (G := G) (φ := φ) (a := a) (X := X) i z' hz'
      have hB : U.map ((Q).embed z') ∈ (NativeInterface.V2.graphBranes G φ (V2.decoration (FloerGeometry.sideLabels X i))).support := by
        rw [← ht, graphBranes_support]
        exact U.map_side i t
      obtain ⟨p,hp⟩ := hB
      apply hRead w (physicalSidePlane M R i z')
        (hTrans _ w _ (by
          rw [show b₀ w = (Q).embed z' from hw]
          exact heq))
        (graphBraneComplexPlane_isRealForm G φ (FloerGeometry.sideLabels X i) p)
      · rw [show b₀ w = (Q).embed z' from hw]
        exact physicalSidePlane_map_roundCoordinates M U hU R hR i z' hz' p hp
      · rw [show b₀ w = (Q).embed z' from hw, ← ht, hSide]
        exact selectedSideBoundary_ray U i t p (hp.trans (congrArg U.map ht).symm)
    · let t' := geometricEndTime i t
      let g := roundGraphHeightChordOfSameHamiltonian G φ (XL i) (XU i) (B i)
        (selectedStripDataAtEnd_hamiltonian (G := G) (φ := φ) X i) (selectedEndChord M i)
      let r := referenceChordCapModel G φ (XL i) (XU i) g
      let L' := (excisionCapStart M i).map (geometricCapPlaneFrame M R γ i t).toLinearMap
      apply hRead w L' (hTrans _ w _ (by
        rw [show b₀ w = (Q).endBoundary i t from hw]
        exact heq))
        (capCoordinates_isRealForm G φ (XL i) (XU i) r t')
      · rw [show b₀ w = (Q).endBoundary i t from hw]
        have hFrame : (roundPhysicalCoordinates (u := u) U R ((Q).endBoundary i t)).toLinearMap =
            ((mfderiv Iₛ 𝓘(ℝ, Dt → ℂ) (potentialSphereCoordinates Dt) (U.map ((Q).endBoundary i t))) ∘L
              (graphPolygonRotationTangent p₀ (R ((Q).endBoundary i t))).toContinuousLinearMap).toLinearMap := by
          apply LinearMap.ext
          intro v
          exact DFunLike.congr_fun ((potentialSphereCoordinates Dt).mfderivToContinuousLinearEquiv_coe
            (by simp) (x := U.map ((Q).endBoundary i t)))
            (show TangentSpace Iₛ (U.map ((Q).endBoundary i t)) from
              graphPolygonRotationTangent p₀ (R ((Q).endBoundary i t)) v)
        rw [hFrame]
        exact geometricCapPlane_eq_reference M U R hR i t
      · rw [show b₀ w = (Q).endBoundary i t from hw,hCap]
        exact selectedOrientedEndBoundary_ray M i t
  refine ⟨L,cut,?_⟩
  change Lₐ.maslovIndex = complexLineSectionWinding W complexOrientedDiskClass
  rw [hWind]
  have hPlane : circlePlanes Lₐ = excisionPlanes M γ cut :=
    funext (circlePlanes_excisionLoop M γ cut)
  have hLocal : HasLocalSmoothBases (circlePlanes Lₐ) :=
    hPlane.symm ▸ excisionPlanes_hasLocalSmoothBases M γ cut
  apply cappedMaslov_eq_degree_of_transport Lₐ hLocal T
    (fun p ↦ (I₁ p.1 (b₀ p.2)).injective.comp (I₁ (Sum.inl 1) (b₀ p.2)).inverse.injective)
    hTR ?_ ?_ b phase hb hRound
  · intro w
    exact (I₁ (Sum.inl 1) (b₀ w)).self_comp_inverse
  · intro w
    change F (Sum.inl 0,b₀ w) ∘L (F (Sum.inl 1,b₀ w)).inverse =
      F (Sum.inr 1,b₀ w) ∘L (F (Sum.inl 1,b₀ w)).inverse
    rw [selectedPhysicalGauge_extension_join M R F hF]

/-- The selected polygon centre derivative has the prescribed integer index
of the actual normalized signed relative class. -/
theorem centreDerivative_index_eq_selectedRawClassIndex
    (U : Filled) (hU : U.solution = u) :
    M.centreDerivative.index = selectedRawClassIndex G φ a n X x z
      (U.normalizedPolygonClassWithLabels (V2.decoratedLabels G) (FloerGeometry.sideLabels X)) := by
  let o : d₀.val.surface := ⟨0, DiscBoundaryExpansion.openDisc_subset_surface d₀.val (mem_ball_self zero_lt_one)⟩
  have ho : (Q).embed o = polygonDiscCentre := by
    apply Subtype.ext
    change ((Q).embed o : ℂ) = 0
    rw [JainFirst.Unconditional.Polygon.Orbit.selectedGeometry_expand_embed G φ a hn X d₀.val]
    apply norm_eq_zero.mp
    rw [DiscBoundaryExpansion.norm_expandPoint]
    exact norm_zero
  have hU₀ : U.map polygonDiscCentre = u.toFun 0 := by rw [← ho,U.map_eq,hU]
  obtain ⟨R,hR'⟩ := exists_closedDisc_productRotation Dt U.map
  have hR'' (w : closedDisc) : TiltedTorus.productRotation (R w) p₀ = U.map w := by
    rw [← hU₀]
    exact hR' w
  obtain ⟨W,hbase,hSide,hCap,hClass⟩ := exists_selectedCappedWinding U
  have hCap' : ∀ i t, TopPair.Hom.fst W (complexToStandardDisc ((Q).endBoundary i t)) =
      (selectedOrientedEndBoundary (G := G) (φ := φ) (a := a) (X := X) (x := x) (z := z) i t).val := by
    simpa only [PolygonExpansion.endBoundary, ContinuousMap.comp_apply] using hCap
  obtain ⟨L,cut,hMu⟩ := selectedCappedWinding_eq_maslov M U hU R hR'' W hbase hSide hCap'
  have hIndex := centreDerivative_index_eq_graphCapMaslov G φ M cut
  have he := selectedRawClassIndex_eq_of_winding G φ a X x z
    (U.normalizedPolygonClassWithLabels (V2.decoratedLabels G) (FloerGeometry.sideLabels X))
    (complexLineSectionWinding W complexOrientedDiskClass) hClass
  simp only [selectedGraphCaps] at hMu
  rw [hIndex,hMu]
  exact he.symm

end ExtendPolygonGauge
end JainFirst.Unconditional.Polygon.Index

#print axioms JainFirst.Unconditional.Polygon.Index.centreDerivative_index_eq_selectedRawClassIndex
