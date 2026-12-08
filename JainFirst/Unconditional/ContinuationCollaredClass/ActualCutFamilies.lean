module

public import JainFirst.Unconditional.ContinuationCollaredClass.CutHomotopy
public import JainFirst.Unconditional.ContinuationCollaredClass.TailConfinement
public import JainFirst.Pairwise.NativeContinuationEndpointActualSewing
import all JainFirst.StripCapsChart
import all JainFirst.StripCapsRadial
import all JainFirst.Pairwise.NativeContinuationEndpointActualChain
import all JainFirst.Pairwise.NativeContinuationEndpointSewnCaps

/-!
# Actual sewn cap and window families at moving physical cuts

All three maps below are the literal maps of the retained endpoint-cap
construction. Only their physical cuts vary. The chart, cap-centre point,
end clock, and transverse sewing parameter remain fixed.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCollaredClass

open Floer Pairwise.GraphTrace _root_.JainFirst.Pairwise Pairwise.NativeCylindricalSelectedComparison
  Pairwise.NativeContinuationEndpointChain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel ι))
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Width" => Icc (0 : ℝ) 1

variable {form : SmoothTwoForm
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    (CobordismFixedBoundaryAmbient (ι → UnitSphere))} {D : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(ChordInterval,CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  (u : ContinuationStrip D lower upper input output)
  {n : ℕ} (ψ : PartialDiffeomorph
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    𝓘(ℝ, BoundaryCoordinates n)
    (CobordismFixedBoundaryAmbient (ι → UnitSphere)) (BoundaryCoordinates n) ∞)
  {x : CobordismFixedBoundaryAmbient (ι → UnitSphere)}
  {L₀ L₁ : Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  (G : CenteredBoundaryGeometry ψ x L₀ L₁)
  (cut : C(ChordInterval,ℝ))
  (hconf : ∀ τ t, t ∈ Width → stripMap u.map (cut τ,t) ∈ ψ.source ∧
    ‖ψ (stripMap u.map (cut τ,t))‖ < G.radius)

include G hconf in
/-- Joint continuity is proved for the original radial formula, including
the whole transverse extension used by the endpoint sewing. -/
theorem continuous_actual_radial_cut_family :
    Continuous (fun q : ChordInterval × Square ↦
      stripChartCap ψ (stripMap u.map) (cut q.1)
        (q.2.1,2 * (q.2.2 : ℝ) - 1)) := by
  have ht : Continuous (fun q : ChordInterval × Square ↦
      Real.smoothTransition (2 * (q.2.2 : ℝ) - 1)) :=
    Real.smoothTransition.continuous.comp
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd.snd)).sub
        continuous_const)
  have hraw : Continuous (fun q : ChordInterval × Square ↦
      stripMap u.map (cut q.1,Real.smoothTransition (2 * (q.2.2 : ℝ) - 1))) :=
    u.continuous_stripMap.comp ((cut.continuous.comp continuous_fst).prodMk ht)
  have hchart : Continuous (fun q : ChordInterval × Square ↦
      ψ (stripMap u.map (cut q.1,Real.smoothTransition (2 * (q.2.2 : ℝ) - 1)))) :=
    ψ.contMDiffOn.continuousOn.comp_continuous hraw (fun q ↦
      (hconf q.1 _ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩).1)
  have hrad : Continuous (fun q : ChordInterval × Square ↦
      Real.smoothTransition q.2.1 •
        ψ (stripMap u.map (cut q.1,Real.smoothTransition (2 * (q.2.2 : ℝ) - 1)))) :=
    (Real.smoothTransition.continuous.comp
      (continuous_subtype_val.comp continuous_snd.fst)).smul hchart
  apply ψ.symm.contMDiffOn.continuousOn.comp_continuous hrad
  intro q
  apply G.ball_subset_target
  exact stripCapRadial_mem_ball
    (fun t ht ↦ (hconf q.1 t ht).2) (q.2.1,2 * (q.2.2 : ℝ) - 1)

/-- The literal original sewn cap evaluated along one continuous cut path. -/
def sewnRadialCutFamily (endClock : ℝ) : C(ChordInterval × Square,M) where
  toFun q := endpointSewnCap W endClock
    (stripChartCap ψ (stripMap u.map) (cut q.1)) (q.2.1,q.2.2)
  continuous_toFun := by
    have hmotion : Continuous (fun q : ChordInterval × Square ↦
        -((1 - Real.smoothTransition (2 * (q.2.2 : ℝ))) * endClock)) :=
      ((continuous_const.sub (Real.smoothTransition.continuous.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd.snd)))).mul
          continuous_const).neg
    exact (contMDiff_planarGaugeMotion W).continuous.comp
      (hmotion.prodMk (continuous_actual_radial_cut_family u ψ G cut hconf))

theorem sewnRadialCutFamily_centre (endClock : ℝ) (τ t : ChordInterval) :
    sewnRadialCutFamily W u ψ G cut hconf endClock (τ,(0,t)) =
      endpointShearedPath W endClock x (Real.smoothTransition (2 * (t : ℝ))) := by
  change endpointShearedPath W endClock
    (stripChartCap ψ (stripMap u.map) (cut τ) (0,2 * (t : ℝ) - 1))
    (Real.smoothTransition (2 * (t : ℝ))) = _
  rw [stripChartCap_zero ψ G.center_mem G.center_eq_zero]

theorem sewnRadialCutFamily_attaching (endClock : ℝ) (τ t : ChordInterval) :
    sewnRadialCutFamily W u ψ G cut hconf endClock (τ,(1,t)) =
      endpointSewnPath W endClock (fun r ↦ stripMap u.map (cut τ,r))
        (endpointSewnParameter t) := by
  apply endpointSewnCap_attaching W endClock
  exact stripChartCap_one ψ (fun t ht ↦ (hconf τ t ht).1)

theorem sewnRadialCutFamily_lower
    (endClock : ℝ) (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
    (hlabel : L₀ = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile endClock) L)
    (hlower : ∀ τ, stripMap u.map (cut τ,0) ∈ L₀)
    (τ s : ChordInterval) :
    sewnRadialCutFamily W u ψ G cut hconf endClock (τ,(s,0)) ∈
      cobordismFixedBoundaryLower W.outgoingProfile L := by
  apply endpointSewnCap_lower_mem W endClock L
    (fun r t ht ↦ stripChartCap_lower_transverse_plateau ψ (stripMap u.map) (cut τ) r t ht)
  intro r
  rw [← hlabel]
  exact stripChartCap_bottom_mem ψ G.lower_image
    (fun t ht ↦ (hconf τ t ht).1) (hlower τ) G.ball_subset_target
    (fun t ht ↦ (hconf τ t ht).2) r

theorem sewnRadialCutFamily_upper
    (endClock : ℝ) (hupper : ∀ τ, stripMap u.map (cut τ,1) ∈ L₁)
    (τ s : ChordInterval) :
    sewnRadialCutFamily W u ψ G cut hconf endClock (τ,(s,1)) ∈ L₁ := by
  change endpointSewnCap W endClock
    (stripChartCap ψ (stripMap u.map) (cut τ)) (s,1) ∈ L₁
  rw [endpointSewnCap_upper]
  exact stripChartCap_top_mem ψ G.upper_image
    (fun t ht ↦ (hconf τ t ht).1) (hupper τ) G.ball_subset_target
    (fun t ht ↦ (hconf τ t ht).2) s

variable (clock : ChordInterval → ℝ)
  (hclock : ContDiff ℝ ∞ (fun r : ℝ ↦ clock (stripParameter r)))
  (negativeCut positiveCut : C(ChordInterval,ℝ))

/-- The actual smooth finite window is jointly continuous when only its
two physical cut positions vary. -/
def sewnWindowCutFamily : C(ChordInterval × Square,M) where
  toFun q := actualSewnWindow W clock u (negativeCut q.1) (positiveCut q.1)
    (q.2.1,q.2.2)
  continuous_toFun := by
    have ha : Continuous (fun q : ChordInterval × Square ↦ negativeCut q.1) :=
      negativeCut.continuous.comp continuous_fst
    have hb : Continuous (fun q : ChordInterval × Square ↦ positiveCut q.1) :=
      positiveCut.continuous.comp continuous_fst
    have hs : Continuous (fun q : ChordInterval × Square ↦
        negativeCut q.1 + (positiveCut q.1 - negativeCut q.1) * (q.2.1 : ℝ)) :=
      ha.add ((hb.sub ha).mul (continuous_subtype_val.comp continuous_snd.fst))
    exact (contMDiff_actualSewnPhysicalMap W hclock u).continuous.comp
      (hs.prodMk (continuous_subtype_val.comp continuous_snd.snd))

/-- The complete sewn cap-centre path, with its original fixed transverse
flattening. It is not replaced by a constant chord. -/
def sewnCentrePath (endClock : ℝ) (x : M) : C(ChordInterval,M) :=
  ⟨fun t ↦ endpointShearedPath W endClock x (Real.smoothTransition (2 * (t : ℝ))),
    (contMDiff_endpointShearedPath W endClock x).continuous.comp
      (Real.smoothTransition.continuous.comp
        (continuous_const.mul continuous_subtype_val))⟩

/-- Only physical cutoff positions move; the endpoints of this path are
the two already retained cuts. -/
def affineCutPath (a b : ℝ) : C(ChordInterval,ℝ) :=
  ⟨fun τ ↦ (1 - (τ : ℝ)) * a + (τ : ℝ) * b,
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)⟩

@[simp] theorem affineCutPath_zero (a b : ℝ) : affineCutPath a b 0 = a := by
  simp [affineCutPath]

@[simp] theorem affineCutPath_one (a b : ℝ) : affineCutPath a b 1 = b := by
  simp [affineCutPath]

end JainFirst.Unconditional.ContinuationCollaredClass
