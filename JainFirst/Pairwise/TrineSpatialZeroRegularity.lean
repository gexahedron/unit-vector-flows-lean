module

public import JainFirst.Pairwise.TrineSpatialSection
public import JainFirst.Pairwise.TrineSpatialSectionBoundaryAxes
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import JainFirst.Floer.V4.PairExistence.SpatialStripInteriorRegularity
public import JainFirst.Floer.V4.PairExistence.SpatialStripPhysicalEquation
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart
public import JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import all JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Native.BlockC2Geometry
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.NativeInterface.Data
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Actual completed zeros of the trine spatial section

The literal tube supplies the coefficient domain, boundary support and
almost-complex principal identity on every completed state. The genuine
reference equation and weak elliptic bootstrap then give interior
smoothness. No regularity of an unknown completed zero is assumed.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator ZeroAtInfty

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 JainFirst.Analysis
open JainFirst.Native.Slice.Block (closedStrip_subset_closure uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Jets" => TrineSpatialJetFeatures

local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))

local notation "planes" => trineSpatialPlanes u.map T (trineSpatialStripEdges u)
local notation "G" => trineSpatialResidualPrincipal u.map D
local notation "F" => trineSpatialResidualZeroth u.map D
local notation "χ" => trineSpatialResidualFeatureMap u.map T

variable {δ : ℝ} (S : SpatialStripTube I₃ (M := TrineProduct) δ
    (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
  (hTube : S.compactTube = trineSpatialCompactTube u.map T)

include hTube in
/-- The inverse vertical differential in the actual tube places every
represented point in the geometric coefficient domain. -/
theorem trineSpatialResidualDomain_mem_of_tube (w : Point) (x : Fibre)
    (hx : x ∈ ball 0 S.radius) :
    (χ w, x) ∈ trineSpatialResidualDomain u.map := by
  let y := S.tube (w, x)
  let e := S.tube_frame w x hx
  have hi := (trineSpatialInclusion_derivative_injective y).comp e.symm.injective
  refine ⟨?_, ?_⟩
  · intro a b hab
    apply hi
    exact (trineSpatialResidualVertical_eq_tube u T S hTube w x hx a).symm.trans
      (hab.trans (trineSpatialResidualVertical_eq_tube u T S hTube w x hx b))
  · rw [trineSpatialResidualAmbient_eq_tube u T S hTube]
    exact trineSpatialInclusion_mem_ambientOpen y

include hTube in
/-- The actual displaced principal coefficient has square minus identity. -/
theorem trineSpatialResidualPrincipal_square_neg (w : Point) (hw : w ∈ closedStrip)
    (x : Fibre) (hx : x ∈ ball 0 S.radius) :
    let J := G (trineSpatialResidualJetAt u.map T w, x)
    J * J = -1 := by
  dsimp only
  rw [trineSpatialResidualPrincipal_eq_pair u T S hTube w hw x hx
    (trineSpatialResidualDomain_mem_of_tube u T S hTube w x hx)]
  simp only [SpatialStripTube.pairPrincipalInFrame, dite_eq_left hx]
  apply ContinuousLinearMap.ext
  intro v
  let e := S.tube_frame w x hx
  let J := D.complexStructure.tangentEndomorphism (w.2, S.tube (w, x))
  have hJ : J.comp J = -ContinuousLinearMap.id ℝ Fibre :=
    D.complexStructure.square_neg (w.2, S.tube (w, x))
  have hJv (a : Fibre) : J (J a) = -a := DFunLike.congr_fun hJ a
  change e (J (e.symm (e (J (e.symm v))))) = -v
  rw [e.symm_apply_apply, hJv, map_neg, e.apply_symm_apply]

/-- The exact bounded background inherits closed-strip smoothness from
the physical reference map and its literal two first-jet slots. -/
theorem contDiffOn_trineSpatialJetBackground
    (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ closedStrip, background w = trineSpatialResidualJetAt u.map T w) :
    ContDiffOn ℝ ∞ background closedStrip := by
  have hf := contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth
  have hD : ContDiffOn ℝ ∞ (fderivWithin ℝ χ closedStrip) closedStrip :=
    ((contDiffOn_infty_iff_fderivWithin uniqueDiffOn_closedStrip).1 hf).2
  have h := hf.prodMk ((hD.clm_apply (contDiffOn_const (c := (1, 0)))).prodMk
    (hD.clm_apply (contDiffOn_const (c := (0, 1)))))
  exact h.congr hJet

include hTube in
/-- The reference residual vanishes on the whole closed strip. Its edge
values follow from continuity of the same coefficient expression. -/
theorem trineSpatial_reference_zero (hmap : S.map 0 = u.map)
    (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ closedStrip, background w = trineSpatialResidualJetAt u.map T w)
    (U : Set Jets)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball (0 : Fibre) S.radius))
    (hbackground : background ∈ boundedCompositionDomain U) :
    ∀ w ∈ closedStrip, F (background w, 0) = 0 := by
  have h0 : EqOn (fun w ↦ F (background w, 0)) (fun _ ↦ 0) openStrip := by
    intro w hw
    change F (background w, 0) = 0
    rw [hJet w (Ioo_subset_Icc_self hw)]
    exact (trineSpatialResidualZeroth_eq_pair u T S hTube w hw 0
      (mem_ball_self S.radius_pos)
      (trineSpatialResidualDomain_mem_of_tube u T S hTube w 0
        (mem_ball_self S.radius_pos))).trans
      (S.pairZerothResidualInFrame_eq_zero_of_strip D u hmap hw)
  have hc : ContinuousOn (fun w ↦ F (background w, 0)) closedStrip :=
    hF.continuousOn.comp (background.continuous.continuousOn.prodMk continuousOn_const)
      (fun _ _ ↦ ⟨hbackground (subset_closure (mem_range_self _)), mem_ball_self S.radius_pos⟩)
  exact h0.of_subset_closure hc continuousOn_const (fun _ hw ↦ Ioo_subset_Icc_self hw)
    closedStrip_subset_closure

include hTube in
/-- Every completed regional state has the two literal native boundary
supports. The completed trace is obtained by density from the same core. -/
theorem trineSpatialTube_map_boundary_support (hδ : 0 ≤ δ)
    {b : StripW1p δ planes 4} (hb : b ∈ S.region) (side : Bool) (s : ℝ) :
    stripMap (S.map b) (s, if side then 1 else 0) ∈
      stripLabels globalTrine globalEquators side := by
  obtain ⟨read, hread, hTrace⟩ := exists_growingStrip_vanishingRepresentative δ hδ planes
  have hEq : S.core ⊆ {b | S.value b = read b} := by
    intro c hc
    obtain ⟨ξ, hξ, hjet⟩ := S.core_realized hc
    apply ZeroAtInftyContinuousMap.ext
    intro w
    exact (S.value_smooth ξ c hξ hjet w).trans (hread ξ c hξ hjet w).symm
  have hClosed : IsClosed {b | S.value b = read b} := isClosed_eq S.value.continuous read.continuous
  have hbEq : S.value b = read b := closure_minimal hEq hClosed (S.region_subset_closure_core hb)
  let w : Point := (s, if side then 1 else 0)
  have hw : w ∈ closedStrip := by cases side <;> simp [w, closedStrip]
  have hq : ((stripParameter w.1, chordParameter w.2) : Square) = trineSpatialEdge side s := by
    refine Prod.ext rfl ?_
    apply Subtype.ext
    cases side
    · exact congrArg Subtype.val (projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Icc 0 1 by norm_num))
    · exact congrArg Subtype.val (projIcc_of_mem zero_le_one (show (1 : ℝ) ∈ Icc 0 1 by norm_num))
  have hd : S.value b ⟨w, hw⟩ ∈ planes side s := by
    rw [hbEq]
    exact hTrace b side s
  change stripMap (S.map b) w ∈ _
  rw [S.stripMap_eq_tube hb hw, ← S.compactTube_pullback, hTube, hq]
  exact trineSpatialCompactTube_boundary u.map T (trineSpatialStripEdges u) side s _ hd

include hTube in
/-- Every zero of the actual completed section is smooth in the strip
interior, in both its coordinate value and physical map. -/
theorem trineSpatialSection_zero_smooth_interior
    (hmap : S.map 0 = u.map) (hδ : 0 ≤ δ)
    (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ closedStrip, background w = trineSpatialResidualJetAt u.map T w)
    (U : Set Jets) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball (0 : Fibre) S.radius))
    (hbackground : background ∈ boundedCompositionDomain U)
    (b : StripW1p δ planes 4) (hb : b ∈ S.region)
    (hsection : S.spatialSection background U hU G F hG hF b = 0) :
    ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → Fibre) openStrip ∧
      ContMDiffOn 𝓘(ℝ, Point) I₃ ∞ (stripMap (S.map b)) openStrip := by
  have hzero := trineSpatial_reference_zero u T S hTube hmap background hJet U hF hbackground
  have hvalue := S.spatialSection_zero_contDiffOn_interior background U hU G F hG hF
    hδ hbackground ((contDiffOn_trineSpatialJetBackground u T background hJet).mono
      (fun _ hw ↦ Ioo_subset_Icc_self hw)) hzero b hb hsection (by
        intro w hw
        rw [hJet w (Ioo_subset_Icc_self hw)]
        exact trineSpatialResidualPrincipal_square_neg u T S hTube w
          (Ioo_subset_Icc_self hw) _ (S.value_ball hb (closedStripValuePoint w)))
  refine ⟨hvalue, ?_⟩
  have hc := S.tube_smooth.comp ((contDiff_id.contDiffOn.prodMk hvalue).contMDiffOn)
    (show MapsTo (fun w : Point ↦ (w, S.fullBoundedValue b w)) openStrip
      (closedStrip ×ˢ ball (0 : Fibre) S.radius) from
        fun w hw ↦ ⟨Ioo_subset_Icc_self hw, S.value_ball hb (closedStripValuePoint w)⟩)
  exact hc.congr fun w hw ↦ S.stripMap_eq_tube_fullBoundedValue hb (Ioo_subset_Icc_self hw)

end JainFirst.Pairwise.TrineAmbient
