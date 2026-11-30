module

public import JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport
public import JainFirst.Floer.PolygonCalculus
import all JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport
import all JainFirst.NativeInterface.V2.AffineDomainTransportCoordinates
import all JainFirst.NativeInterface.V2.AffineDomainTransportSurface
import all JainFirst.NativeInterface.V2.AffineDomainTransportPlane
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! Ambient guards for the actual moving-domain source derivative. -/

open Complex Filter Function Set TauCeti
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer DomainTree

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

/-- Away from the pole in the rotated disc, the literal finite coordinate
is smooth in both the actual domain and the source point. -/
theorem contDiffAt_outputHalfPlaneCoordinate_of_ne_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : E → Domain n}
    {z : E → ℂ} {x : E} (hd : ContDiffAt ℝ ∞ (fun a ↦ (d a).angle) x)
    (hz : ContDiffAt ℝ ∞ z x) (h : (outputFrame (d x)).toFun (z x) ≠ 1) :
    ContDiffAt ℝ ∞ (fun a ↦ outputHalfPlaneCoordinate (d a) (z a)) x :=
  (contDiffAt_inverseCayley h).comp x (contDiffAt_outputFrame_map hd hz)

/-- The inverse formula also has its ambient smoothness on the literal pole complement. -/
theorem contDiffAt_fromOutputHalfPlane_of_add_I_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : E → Domain n}
    {w : E → ℂ} {x : E} (hd : ContDiffAt ℝ ∞ (fun a ↦ (d a).angle) x)
    (hw : ContDiffAt ℝ ∞ w x) (h : w x + I ≠ 0) :
    ContDiffAt ℝ ∞ (fun a ↦ fromOutputHalfPlane (d a) (w a)) x := by
  have hθ : ContDiffAt ℝ ∞ (fun a ↦ (d a).angle 0) x := contDiffAt_pi.mp hd 0
  have hphase : ContDiffAt ℝ ∞ (fun a ↦ (d a).puncture 0) x :=
    (Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.comp x
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hθ).mul contDiffAt_const)
  simp only [fromOutputHalfPlane, outputFrame_invFun_eq]
  exact hphase.mul ((contDiffAt_cayley h).comp x hw)

end JainFirst.NativeInterface.V2.MarkedAffineSplice

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice DomainTree

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n)

local notation "A" => harmonicNormalizedSource hn d₀
local notation "B" => (Fin (n-2) → ℝ)

/-- The three Cayley denominators of the moving source transport and the
reference cylindrical frame are nonzero here. -/
def harmonicSourceAmbientGuard : Set (B × ℂ) :=
  {x | (outputFrame d₀.val).toFun x.2 ≠ 1 ∧
    outputHalfPlaneCoordinate d₀.val x.2 + I ≠ 0 ∧
    (A).planeTransport x.1 (outputHalfPlaneCoordinate d₀.val x.2) + I ≠ 0}

theorem harmonicSourceAmbientGuard_of_surface (p : B) {z : ℂ} (hz : z ∈ d₀.val.surface) :
    (p,z) ∈ harmonicSourceAmbientGuard hn d₀ := by
  have hW := outputHalfPlaneCoordinate_im_nonneg d₀.val hz
  exact ⟨(outputFrame_on_surface hz).2, add_I_ne_zero_of_im_nonneg hW,
    add_I_ne_zero_of_im_nonneg ((A).planeTransport_im_nonneg_iff p _ |>.2 hW)⟩

private theorem harmonicSourceAmbientGuard_input_contDiffAt {q : B × ℂ}
    (hq : (outputFrame d₀.val).toFun q.2 ≠ 1) :
    ContDiffAt ℝ ∞ (fun x : B × ℂ ↦ outputHalfPlaneCoordinate d₀.val x.2) q :=
  contDiffAt_outputHalfPlaneCoordinate_of_ne_one (d := fun _ : B × ℂ ↦ d₀.val)
    contDiffAt_const contDiffAt_snd hq

private theorem harmonicSourceAmbientGuard_output_contDiffAt {q : B × ℂ}
    (hq : (outputFrame d₀.val).toFun q.2 ≠ 1) :
    ContDiffAt ℝ ∞ (fun x : B × ℂ ↦
      (A).planeTransport x.1 (outputHalfPlaneCoordinate d₀.val x.2)) q :=
  ((A).planeTransport_contDiff (harmonicNormalizedSource_center_contDiff hn d₀)
    (harmonicNormalizedSource_radius_contDiff hn d₀)).contDiffAt.comp q
      (contDiffAt_fst.prodMk (harmonicSourceAmbientGuard_input_contDiffAt d₀ hq))

theorem isOpen_harmonicSourceAmbientGuard : IsOpen (harmonicSourceAmbientGuard hn d₀) := by
  apply isOpen_iff_mem_nhds.2
  intro q hq
  have h₁ : ContinuousAt (fun x : B × ℂ ↦ (outputFrame d₀.val).toFun x.2) q :=
    ((outputFrame_toFun_continuous d₀.val).comp continuous_snd).continuousAt
  have h₂ := (harmonicSourceAmbientGuard_input_contDiffAt d₀ hq.1).continuousAt.add (continuousAt_const (y := (I : ℂ)))
  have h₃ := (harmonicSourceAmbientGuard_output_contDiffAt hn d₀ hq.1).continuousAt.add (continuousAt_const (y := (I : ℂ)))
  filter_upwards [h₁.eventually_ne hq.1, h₂.eventually_ne hq.2.1, h₃.eventually_ne hq.2.2] with q' hq₁ hq₂ hq₃
  exact ⟨hq₁,hq₂,hq₃⟩

theorem harmonicSourceTransport_contDiffAt_of_guard {q : B × ℂ}
    (hq : q ∈ harmonicSourceAmbientGuard hn d₀) :
    ContDiffAt ℝ ∞ (fun x : B × ℂ ↦ (A).discTransport x.1 x.2) q :=
  contDiffAt_fromOutputHalfPlane_of_add_I_ne_zero
    ((harmonicNormalizedSource_angle_contDiff hn d₀).comp contDiff_fst).contDiffAt
    (harmonicSourceAmbientGuard_output_contDiffAt hn d₀ hq.1) hq.2.2

/-- Source-slot derivative of the actual transport. The coefficients can now
use it on an open subset of the finite-dimensional feature space. -/
def harmonicSourceSpatialDerivative (q : B × ℂ) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ ((A).discTransport q.1) q.2

theorem harmonicSourceSpatialDerivative_contDiffAt {q : B × ℂ}
    (hq : q ∈ harmonicSourceAmbientGuard hn d₀) :
    ContDiffAt ℝ ∞ (harmonicSourceSpatialDerivative hn d₀) q := by
  let F (x : B × ℂ) := (A).discTransport x.1
  let π (x : (B × ℂ) × ℂ) : B × ℂ := (x.1.1,x.2)
  have hπ : ContDiff ℝ ∞ π := (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have hT : ContDiffAt ℝ ∞ (fun x : B × ℂ ↦ (A).discTransport x.1 x.2) (π (q,q.2)) :=
    harmonicSourceTransport_contDiffAt_of_guard hn d₀ hq
  have h := hT.comp (q,q.2) (f := π) hπ.contDiffAt
  have hg : ContDiffAt ℝ ∞ (Function.uncurry F) (q,q.2) := h
  exact ContDiffAt.fderiv (f := F) hg contDiffAt_snd (by simp)


theorem harmonicSourceSpatialDerivative_eq_within (p : B) {z : ℂ} (hz : z ∈ d₀.val.surface) :
    harmonicSourceSpatialDerivative hn d₀ (p,z) = fderivWithin ℝ ((A).discTransport p) d₀.val.surface z := by
  have h := ((harmonicNormalizedSource_transport_contDiffAt hn d₀ p hz).comp z
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  exact (h.hasFDerivAt.hasFDerivWithinAt.fderivWithin (d₀.val.uniqueDiffOn_surface z hz)).symm

end JainFirst.NativeInterface.V2
