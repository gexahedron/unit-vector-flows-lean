module

public import JainFirst.NativeInterface.PolygonBodyLpPullback
public import JainFirst.NativeInterface.V2.PolygonBoundaryStableSource
import all JainFirst.NativeInterface.V2.HarmonicSourceInterior
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! A compact half-disc patch at an actual labelled polygon side. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface.PolygonBodyLocalization

open Floer V2.MarkedAffineSplice V2.DomainTree

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

local notation "Point" => (ℝ × ℝ)

/-- The closed Cayley half-disc stays inside one labelled arc and keeps its
upper strip edge outside the patch. -/
structure BoundaryPatch {n : ℕ} (d : Domain n) (i : Fin (n+1)) where
  positive : 1 ≤ n
  anchor : ℝ
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt_one : radius < 1
  pole_avoided : ∀ z ∈ closedBall (anchor : ℂ) radius, z + Complex.I ≠ 0
  surface_maps : MapsTo (fromOutputHalfPlane d)
    (closedBall (anchor : ℂ) radius ∩ {z | 0 ≤ z.im}) d.surface
  side_maps : ∀ s : ℝ, (s : ℂ) ∈ closedBall (anchor : ℂ) radius →
    fromOutputHalfPlane d s ∈ d.side i

namespace BoundaryPatch

variable {n : ℕ} {d : Domain n} {i : Fin (n+1)}

/-- A compact patch exists at every point of the original labelled side. -/
theorem exists_at (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ d.side i) :
    ∃ P : BoundaryPatch d i, fromOutputHalfPlane d P.anchor = z := by
  obtain ⟨r,U,hr,he,hPole,hSurface,hSide⟩ := exists_polygonBoundary_sourceHalfPlane_of_positive d hn hz
  obtain ⟨ε,hε,hU⟩ := Metric.mem_nhds_iff.mp (U.isOpen.mem_nhds hr)
  let ρ : ℝ := min (ε/2) (1/2)
  have hρ : 0 < ρ := lt_min (half_pos hε) (by norm_num)
  have hρ₁ : ρ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hρU : closedBall (r : ℂ) ρ ⊆ (U : Set ℂ) :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hε))).trans hU
  exact ⟨⟨hn,r,ρ,hρ,hρ₁,fun w hw ↦ hPole w (hρU hw),
    fun w hw ↦ hSurface ⟨hρU hw.1,hw.2⟩,fun s hs ↦ hSide s (hρU hs)⟩,he⟩

variable (P : BoundaryPatch d i)

def halfPlaneCoord (q : Point) : ℂ := Complex.equivRealProdCLM.symm q + (P.anchor : ℂ)

def chart (q : Point) : ℂ := fromOutputHalfPlane d (P.halfPlaneCoord q)

def inverse (z : ℂ) : Point :=
  Complex.equivRealProdCLM (outputHalfPlaneCoordinate d z - (P.anchor : ℂ))

def modelWindow : Set Point := P.halfPlaneCoord ⁻¹' ball (P.anchor : ℂ) P.radius

def modelSurface : Set Point := P.modelWindow ∩ closedStrip

def modelInterior : Set Point := P.modelWindow ∩ openStrip

def physicalWindow : Set ℂ :=
  (outputHalfPlaneCoordinate d) ⁻¹' ball (P.anchor : ℂ) P.radius

def physicalInterior : Set ℂ := P.physicalWindow ∩ openDisc

def physicalCompact : Set ℂ :=
  fromOutputHalfPlane d '' (closedBall (P.anchor : ℂ) P.radius ∩ {z | 0 ≤ z.im})

theorem halfPlaneCoord_im (q : Point) : (P.halfPlaneCoord q).im = q.2 := by
  simp [halfPlaneCoord,Complex.equivRealProdCLM_symm_apply]

theorem halfPlaneCoord_inverse (z : ℂ) :
    P.halfPlaneCoord (P.inverse z) = outputHalfPlaneCoordinate d z := by
  rw [halfPlaneCoord,inverse,Complex.equivRealProdCLM.symm_apply_apply,sub_add_cancel]

theorem halfPlaneCoord_contDiff : ContDiff ℝ ∞ P.halfPlaneCoord :=
  Complex.equivRealProdCLM.symm.contDiff.add contDiff_const

theorem isOpen_modelWindow : IsOpen P.modelWindow := isOpen_ball.preimage P.halfPlaneCoord_contDiff.continuous

theorem isOpen_modelInterior : IsOpen P.modelInterior :=
  P.isOpen_modelWindow.inter (isOpen_Ioo.preimage continuous_snd)

theorem modelInterior_subset_strip : P.modelInterior ⊆ openStrip := inter_subset_right

theorem modelInterior_subset_surface : P.modelInterior ⊆ P.modelSurface :=
  fun _ h ↦ ⟨h.1,Ioo_subset_Icc_self h.2⟩

theorem chart_contDiffAt {q : Point} (hq : q ∈ P.modelWindow) :
    ContDiffAt ℝ ∞ P.chart q :=
  (contDiffAt_fromOutputHalfPlane_of_positive d P.positive
    (P.pole_avoided _ (ball_subset_closedBall hq))).comp q P.halfPlaneCoord_contDiff.contDiffAt

theorem inverse_contDiffAt {z : ℂ} (hz : z ∈ d.surface) :
    ContDiffAt ℝ ∞ P.inverse z :=
  Complex.equivRealProdCLM.contDiff.contDiffAt.comp z
    ((outputHalfPlaneCoordinate_contDiffAt d hz).sub contDiffAt_const)

theorem isOpen_physicalInterior : IsOpen P.physicalInterior := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hS := DiscBoundaryExpansion.openDisc_subset_surface d hz.2
  exact inter_mem ((outputHalfPlaneCoordinate_contDiffAt d hS).continuousAt.preimage_mem_nhds
    (isOpen_ball.mem_nhds hz.1)) (isOpen_ball.mem_nhds hz.2)

theorem chart_mapsTo_surface : MapsTo P.chart P.modelSurface d.surface := by
  intro q hq
  apply P.surface_maps
  refine ⟨ball_subset_closedBall hq.1,?_⟩
  change 0 ≤ (P.halfPlaneCoord q).im
  rw [P.halfPlaneCoord_im]
  exact hq.2.1

theorem chart_mapsTo_side {s : ℝ} (hs : (s,0) ∈ P.modelWindow) : P.chart (s,0) ∈ d.side i := by
  have h : P.halfPlaneCoord (s,0) = ((s+P.anchor : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [halfPlaneCoord,Complex.equivRealProdCLM_symm_apply]
  change P.halfPlaneCoord (s,0) ∈ ball (P.anchor : ℂ) P.radius at hs
  rw [h] at hs
  rw [chart,h]
  exact P.side_maps _ (ball_subset_closedBall hs)

theorem upper_not_mem_modelWindow (s : ℝ) : (s,1) ∉ P.modelWindow := by
  intro h
  have ht : ‖P.halfPlaneCoord (s,1) - (P.anchor : ℂ)‖ < P.radius := by
    change P.halfPlaneCoord (s,1) ∈ ball (P.anchor : ℂ) P.radius at h
    rwa [mem_ball,dist_eq_norm] at h
  have hb := Complex.abs_im_le_norm (P.halfPlaneCoord (s,1) - (P.anchor : ℂ))
  rw [sub_im, P.halfPlaneCoord_im, ofReal_im, sub_zero, abs_one] at hb
  exact (not_lt_of_ge hb) (ht.trans P.radius_lt_one)

theorem chart_inverse {z : ℂ} (hz : z ∈ d.surface) : P.chart (P.inverse z) = z := by
  rw [chart, P.halfPlaneCoord_inverse, fromOutputHalfPlane_left d hz]

theorem inverse_chart {q : Point} (hq : 0 ≤ q.2) : P.inverse (P.chart q) = q := by
  have h := fromOutputHalfPlane_right d (w := P.halfPlaneCoord q)
    (by rwa [P.halfPlaneCoord_im])
  rw [inverse, chart,h,halfPlaneCoord,add_sub_cancel_right,Complex.equivRealProdCLM.apply_symm_apply]

private theorem inverse_modelWindow {z : ℂ} (hz : z ∈ P.physicalWindow) :
    P.inverse z ∈ P.modelWindow := by
  change P.halfPlaneCoord (P.inverse z) ∈ ball (P.anchor : ℂ) P.radius
  rwa [P.halfPlaneCoord_inverse]

theorem inverse_mapsTo_surface :
    MapsTo P.inverse (P.physicalWindow ∩ d.surface) P.modelSurface := by
  intro z hz
  refine ⟨P.inverse_modelWindow hz.1,?_⟩
  have he : (P.inverse z).2 = (outputHalfPlaneCoordinate d z).im := by
    rw [← P.halfPlaneCoord_im,P.halfPlaneCoord_inverse]
  refine ⟨by rw [he]; exact outputHalfPlaneCoordinate_im_nonneg d hz.2,?_⟩
  have h : ‖P.halfPlaneCoord (P.inverse z) - (P.anchor : ℂ)‖ < P.radius := by
    rw [P.halfPlaneCoord_inverse,← dist_eq_norm]
    exact hz.1
  have hB := Complex.abs_im_le_norm (P.halfPlaneCoord (P.inverse z) - (P.anchor : ℂ))
  rw [sub_im, P.halfPlaneCoord_im, ofReal_im, sub_zero] at hB
  exact ((abs_le.mp hB).2.trans_lt (h.trans P.radius_lt_one)).le

theorem inverse_mapsTo_interior : MapsTo P.inverse P.physicalInterior P.modelInterior := by
  intro z hz
  have hzS := DiscBoundaryExpansion.openDisc_subset_surface d hz.2
  have hq := P.inverse_mapsTo_surface (show z ∈ P.physicalWindow ∩ d.surface from ⟨hz.1,hzS⟩)
  have h₀ : 0 < (P.inverse z).2 := by
    rw [← P.halfPlaneCoord_im,P.halfPlaneCoord_inverse]
    exact V2.outputHalfPlaneCoordinate_im_pos d hz.2
  have h : ‖P.halfPlaneCoord (P.inverse z) - (P.anchor : ℂ)‖ < P.radius := by
    rw [P.halfPlaneCoord_inverse,← dist_eq_norm]
    exact hz.1
  have hB := Complex.abs_im_le_norm (P.halfPlaneCoord (P.inverse z) - (P.anchor : ℂ))
  rw [sub_im, P.halfPlaneCoord_im, ofReal_im, sub_zero] at hB
  exact ⟨hq.1, h₀, (abs_le.mp hB).2.trans_lt (h.trans P.radius_lt_one)⟩

theorem chart_mapsTo_interior : MapsTo P.chart P.modelInterior P.physicalInterior := by
  intro q hq
  have him : 0 < (P.halfPlaneCoord q).im := by simpa only [P.halfPlaneCoord_im] using hq.2.1
  have h₀ : P.chart q ∈ openDisc := V2.fromOutputHalfPlane_mem_open d him
  refine ⟨?_,h₀⟩
  change outputHalfPlaneCoordinate d (fromOutputHalfPlane d (P.halfPlaneCoord q)) ∈
    ball (P.anchor : ℂ) P.radius
  rw [fromOutputHalfPlane_right d him.le]
  exact hq.1

theorem isCompact_physicalCompact : IsCompact P.physicalCompact := by
  refine ((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_im)).image_of_continuousOn ?_
  intro z hz
  exact (contDiffAt_fromOutputHalfPlane_of_positive d P.positive
    (P.pole_avoided _ hz.1)).continuousAt.continuousWithinAt

theorem physicalCompact_subset_surface : P.physicalCompact ⊆ d.surface :=
  image_subset_iff.2 P.surface_maps

theorem physicalWindow_surface_subset_compact :
    P.physicalWindow ∩ d.surface ⊆ P.physicalCompact := by
  intro z hz
  exact ⟨outputHalfPlaneCoordinate d z,⟨ball_subset_closedBall hz.1,
    outputHalfPlaneCoordinate_im_nonneg d hz.2⟩,fromOutputHalfPlane_left d hz.2⟩

end BoundaryPatch

end JainFirst.NativeInterface.PolygonBodyLocalization
