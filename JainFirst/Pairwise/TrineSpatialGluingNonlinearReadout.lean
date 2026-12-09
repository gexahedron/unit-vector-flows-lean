module

public import JainFirst.Pairwise.TrineSpatialZeroRegularity
public import JainFirst.Floer.V4.PairExistence.SpatialStripShiftFrameCovariance
public import JainFirst.Floer.V4.PairExistence.SpatialStripFrozenChartCoefficients
public import JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.Floer.V4.PairExistence.SpatialTubeUndoHamiltonian
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube

/-!
# Displaced coefficient readback in the actual splice tube

The middle coefficient functions recover the physical principal and
zeroth-order coefficients on the entire displacement ball. The exterior
functions are the original trine coefficients after their fixed fibre
changes and their original horizontal translations.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineGluing

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [I.Boundaryless] [CompactSpace M]
  {σ : SmoothTwoForm I M} {δ : ℝ} {P : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)

omit [CompleteSpace E] [I.Boundaryless] in
/-- The literal finite middle functions equal the original physical
equation at every displacement in the common tube ball. -/
theorem spatialSpliceDisplacedCoefficients_eq_physical
    (C : SpatialStripTube I (M := M) δ P) (A : Floer.StripData (I := I) σ)
    (hσ : σ.IsNondegenerate) (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (J : SmoothAlmostComplexStructure I M)
    (F : Z × E → E) (q : Point → Z)
    {U : Set Point} {W : Set Z} (hU : IsOpen U) (hU' : U ⊆ openStrip) (hW : IsOpen W)
    (hq : ContDiffOn ℝ ∞ q U) (hFW : ContDiffOn ℝ ∞ F (W ×ˢ ball 0 C.radius))
    (hF : ∀ z ∈ U, q z ∈ W)
    (hTube : ∀ z ∈ U, ∀ x ∈ ball (0 : E) C.radius,
      F (q z,x) ∈ ψ.target ∧ C.tube (z,x) = chordFlowChartTube A ψ (z.2,F (q z,x)) ∧
      ∀ w : E, chordFlowPulledStructure A hσ (ψ.symm (F (q z,x))) z.2 w =
        J.toEndomorphism (ψ.symm (F (q z,x))) w) :
    ∀ z ∈ U, ∀ x ∈ ball (0 : E) C.radius,
      C.pairPrincipalInFrame A z x =
        compactSplicePrincipal F (J.chartPushforward ψ.toOpenPartialHomeomorph) ((q z,fderiv ℝ q z),x) ∧
      C.pairZerothResidualInFrame A z x =
        compactSpliceLowerOrder F (J.chartPushforward ψ.toOpenPartialHomeomorph) ((q z,fderiv ℝ q z),x) := by
  let T := C.undoHamiltonian A hσ
  have hTs {w : Point} (hw : w ∈ U) {x : E} (hx : x ∈ ball 0 C.radius) :
      T.tube (w,x) = ψ.symm (F (q w,x)) := by
    have hsc : w ∈ closedStrip := Ioo_subset_Icc_self (hU' hw)
    change (C.undoHamiltonian A hσ).tube (w,x) = _
    rw [C.undoHamiltonian_tube A hσ hsc x,(hTube w hw x hx).2.1,chordFlowChartTube,
      chordFlow_trans A hσ,chordFlow_self]
  intro z hz x hx
  have hEq : T.coordinateTube ψ =ᶠ[𝓝 (z,x)] fun p ↦ F (q p.1,p.2) := by
    filter_upwards [(hU.prod isOpen_ball).mem_nhds
      (show (z,x) ∈ U ×ˢ ball 0 C.radius from ⟨hz,hx⟩)] with p hp
    change ψ (T.tube p) = _
    rw [hTs hp.1 hp.2]
    exact ψ.right_inv (hTube p.1 hp.1 p.2 hp.2).1
  have hSource : T.tube (z,x) ∈ ψ.source := by
    rw [hTs hz hx]
    exact ψ.map_target (hTube z hz x hx).1
  have hJ : ∀ w : E, chordFlowPulledStructure A hσ (T.tube (z,x)) z.2 w =
      J.toEndomorphism (T.tube (z,x)) w := by
    rw [hTs hz hx]
    exact (hTube z hz x hx).2.2
  have hAt := (hFW (q z,x) ⟨hF z hz,hx⟩).contDiffAt
    ((hW.prod isOpen_ball).mem_nhds ⟨hF z hz,hx⟩)
  exact C.pairFrozenCoefficients_eq_finiteSplice A hσ J ψ F q (hU' hz) hx hSource hJ
    (hAt.differentiableAt (by simp))
    (((hq z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) hEq

end JainFirst.Pairwise.TrineGluing

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local notation "P" => TrineProduct
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Jets" => TrineSpatialJetFeatures

/-- The original trine principal coefficient in the fixed exterior fibre. -/
@[expose] def trineSpatialSpliceExteriorPrincipal
    (f : C(Square,P)) (D : StripData trineProductForm) (e : Fibre ≃L[ℝ] Fibre)
    (p : Jets × Fibre) : Fibre →L[ℝ] Fibre :=
  e.symm.toContinuousLinearMap.comp
    ((trineSpatialResidualPrincipal f D (p.1,e p.2)).comp e.toContinuousLinearMap)

/-- The original trine residual in the same fixed exterior fibre. -/
@[expose] def trineSpatialSpliceExteriorResidual
    (f : C(Square,P)) (D : StripData trineProductForm) (e : Fibre ≃L[ℝ] Fibre)
    (p : Jets × Fibre) : Fibre :=
  e.symm (trineSpatialResidualZeroth f D (p.1,e p.2))

theorem contDiffOn_trineSpatialSpliceExteriorCoefficients
    (f : C(Square,P)) (D : StripData trineProductForm) (e : Fibre ≃L[ℝ] Fibre)
    {U : Set Jets} {r r' : ℝ}
    (hG : ContDiffOn ℝ ∞ (trineSpatialResidualPrincipal f D) (U ×ˢ ball 0 r))
    (hF : ContDiffOn ℝ ∞ (trineSpatialResidualZeroth f D) (U ×ˢ ball 0 r))
    (he : MapsTo e (ball 0 r') (ball 0 r)) :
    ContDiffOn ℝ ∞ (trineSpatialSpliceExteriorPrincipal f D e) (U ×ˢ ball 0 r') ∧
    ContDiffOn ℝ ∞ (trineSpatialSpliceExteriorResidual f D e) (U ×ˢ ball 0 r') := by
  let a (p : Jets × Fibre) : Jets × Fibre := (p.1,e p.2)
  have ha : ContDiff ℝ ∞ a := contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)
  have hSub : MapsTo a (U ×ˢ ball 0 r') (U ×ˢ ball 0 r) := fun p hp ↦ ⟨hp.1,he hp.2⟩
  exact ⟨contDiffOn_const.clm_comp ((hG.comp ha.contDiffOn hSub).clm_comp contDiffOn_const),
    e.symm.contDiff.comp_contDiffOn (hF.comp ha.contDiffOn hSub)⟩

/-- On each true exterior patch, both finite functions read the actual
displaced physical tube equation after its original horizontal shift. -/
theorem trineSpatialSpliceExteriorCoefficients_eq_pair
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D input output)
    (R : StripProductTransport (trineSpatialIndexedMap u.map))
    {δ : ℝ} {Q : Bool → ℝ → Submodule ℝ Fibre}
    (T : SpatialStripTube I₃ (M := P) δ Q)
    (S : SpatialStripTube I₃ (M := P) δ (trineSpatialPlanes u.map R (trineSpatialStripEdges u)))
    (hS : S.compactTube = trineSpatialCompactTube u.map R)
    (e : Fibre ≃L[ℝ] Fibre) (a : ℝ) {z : Point} (hz : z ∈ openStrip) {x : Fibre}
    (hx : x ∈ ball 0 T.radius) (hs : e x ∈ ball 0 S.radius)
    (hEq : T.tube =ᶠ[𝓝 (z,x)] fun p ↦ S.tube (p.1+(a,0),e p.2))
    (b : Jets) (hb : b = trineSpatialResidualJetAt u.map R (z+(a,0))) :
    trineSpatialSpliceExteriorPrincipal u.map D e (b,x) = T.pairPrincipalInFrame D z x ∧
    trineSpatialSpliceExteriorResidual u.map D e (b,x) = T.pairZerothResidualInFrame D z x := by
  have hZ : z+(a,0) ∈ openStrip := by
    change (z+(a,0)).2 ∈ Ioo (0 : ℝ) 1
    rwa [Prod.snd_add,add_zero]
  have hc := trineSpatialResidualDomain_mem_of_tube u R S hS (z+(a,0)) (e x) hs
  have hG := trineSpatialResidualPrincipal_eq_pair u R S hS (z+(a,0)) (Ioo_subset_Icc_self hZ) (e x) hs hc
  have hF := trineSpatialResidualZeroth_eq_pair u R S hS (z+(a,0)) hZ (e x) hs hc
  have he := S.pairCoefficients_horizontalShift T e a D hz hx hs hEq
  refine ⟨?_,?_⟩
  · rw [trineSpatialSpliceExteriorPrincipal,hb,hG]
    exact he.1.symm
  · rw [trineSpatialSpliceExteriorResidual,hb,hF]
    exact he.2.symm

end JainFirst.Pairwise.TrineAmbient
