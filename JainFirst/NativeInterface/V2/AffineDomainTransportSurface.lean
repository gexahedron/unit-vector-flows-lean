module

public import JainFirst.NativeInterface.V2.AffineDomainTransportCoordinates
public import JainFirst.NativeInterface.V2.AffineDomainTransportInverse
import all JainFirst.NativeInterface.V2.AffineDomainTransportCoordinates
import all JainFirst.NativeInterface.V2.AffineDomainTransportPlane
import all JainFirst.NativeInterface.V2.AffineDomainTransportInverse
import all JainFirst.Floer.AffineAnchoredEndCharts

/-! Actual inverse source maps between the original punctured closed discs. -/

open Complex Function Set
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice.MovingAffineEnds

open Floer

set_option backward.isDefEq.respectTransparency false

variable {P : Type*} {n : ℕ} {hn : 1 ≤ n} (A : MovingAffineEnds P n hn)

theorem planeTransport_mapsTo {p : P} (hp : p ∈ A.transportParameters) :
    MapsTo (A.planeTransport p) (puncturedUpperPlane A.reference) (puncturedUpperPlane (A.domain p)) := by
  intro w hw
  refine ⟨(A.planeTransport_im_nonneg_iff p w).2 hw.1, fun i h ↦ hw.2 i ?_⟩
  apply (A.planeTransport_bijective hp).1
  rw [A.planeTransport_mark p i]
  exact h

theorem planeTransportInverse_mapsTo {p : P} (hp : p ∈ A.transportParameters) :
    MapsTo (A.planeTransportInverse p) (puncturedUpperPlane (A.domain p)) (puncturedUpperPlane A.reference) := by
  intro w hw
  have he := A.planeTransportInverse_right hp w
  refine ⟨(A.planeTransport_im_nonneg_iff p _).1 (he.symm ▸ hw.1), ?_⟩
  intro i h
  rw [h, A.planeTransport_mark p i] at he
  exact hw.2 i he.symm

/-- Actual source map in the original marked discs. -/
def discTransport (p : P) (z : ℂ) : ℂ :=
  fromOutputHalfPlane (A.domain p) (A.planeTransport p (outputHalfPlaneCoordinate A.reference z))

/-- Actual inverse source map in the original marked discs. -/
def discTransportInverse (p : P) (z : ℂ) : ℂ :=
  fromOutputHalfPlane A.reference (A.planeTransportInverse p (outputHalfPlaneCoordinate (A.domain p) z))

theorem discTransport_mapsTo {p : P} (hp : p ∈ A.transportParameters) :
    MapsTo (A.discTransport p) A.reference.surface (A.domain p).surface :=
  (fromOutputHalfPlane_mapsTo (A.domain p)).comp
    ((A.planeTransport_mapsTo hp).comp (outputHalfPlane_mapsTo A.reference))

theorem discTransportInverse_mapsTo {p : P} (hp : p ∈ A.transportParameters) :
    MapsTo (A.discTransportInverse p) (A.domain p).surface A.reference.surface :=
  (fromOutputHalfPlane_mapsTo A.reference).comp
    ((A.planeTransportInverse_mapsTo hp).comp (outputHalfPlane_mapsTo (A.domain p)))

theorem discTransportInverse_left {p : P} (hp : p ∈ A.transportParameters) :
    LeftInvOn (A.discTransportInverse p) (A.discTransport p) A.reference.surface := by
  intro z hz
  have hIm := ((A.planeTransport_mapsTo hp) (outputHalfPlane_mapsTo A.reference hz)).1
  rw [discTransport, discTransportInverse, fromOutputHalfPlane_right _ hIm,
    A.planeTransportInverse_left hp, fromOutputHalfPlane_left _ hz]

theorem discTransportInverse_right {p : P} (hp : p ∈ A.transportParameters) :
    RightInvOn (A.discTransportInverse p) (A.discTransport p) (A.domain p).surface := by
  intro z hz
  have hIm := ((A.planeTransportInverse_mapsTo hp) (outputHalfPlane_mapsTo (A.domain p) hz)).1
  rw [discTransport, discTransportInverse, fromOutputHalfPlane_right _ hIm,
    A.planeTransportInverse_right hp, fromOutputHalfPlane_left _ hz]

theorem discTransport_bijOn {p : P} (hp : p ∈ A.transportParameters) :
    BijOn (A.discTransport p) A.reference.surface (A.domain p).surface :=
  ⟨A.discTransport_mapsTo hp, (A.discTransportInverse_left hp).injOn,
    (A.discTransportInverse_right hp).surjOn (A.discTransportInverse_mapsTo hp)⟩

theorem discTransport_at_center (p : P) (hd : A.domain p = A.reference)
    (hc : ∀ i, (A.radii p).center i = A.referenceRadii.center i)
    (hr : ∀ i, (A.radii p).radius i = A.referenceRadii.radius i) :
    EqOn (A.discTransport p) id A.reference.surface := by
  intro z hz
  rw [discTransport, A.planeTransport_at_center p hc hr, hd, fromOutputHalfPlane_left _ hz]
  rfl

/-- The source map keeps the same `(s,t)` on each full originally selected end. -/
theorem discTransport_chart (p : P) (i : Fin (n+1)) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (i = 0))) :
    A.discTransport p ((A.referenceRadii.chart i).toFun q) = ((A.radii p).chart i).toFun q := by
  rw [discTransport, A.planeTransport_chart p i hq, fromOutputHalfPlane_left]
  exact ((A.radii p).chart i).mapsTo_surface hq

section Smooth

variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (hc : ∀ i, ContDiff ℝ ∞ (fun p ↦ (A.radii p).center i))
variable (hr : ∀ i, ContDiff ℝ ∞ (fun p ↦ (A.radii p).radius i))
variable (hd : ContDiff ℝ ∞ (fun p ↦ (A.domain p).angle))

include hc hr hd in
/-- The source map is jointly smooth in ambient coordinates at all source
points, including the boundary arcs. -/
theorem discTransport_contDiffAt (p : P) {z : ℂ} (hz : z ∈ A.reference.surface) :
    ContDiffAt ℝ ∞ (fun x : P × ℂ ↦ A.discTransport x.1 x.2) (p,z) := by
  let f : P × ℂ → P × ℂ := fun x ↦ (x.1, outputHalfPlaneCoordinate A.reference x.2)
  have hf : ContDiffAt ℝ ∞ f (p,z) := contDiffAt_fst.prodMk
    (contDiffAt_outputHalfPlaneCoordinate (d := fun _ : P × ℂ ↦ A.reference) contDiffAt_const contDiffAt_snd hz)
  have hW := (A.planeTransport_contDiff hc hr).contDiffAt.comp (p,z) hf
  have hIm := (A.planeTransport_im_nonneg_iff p (outputHalfPlaneCoordinate A.reference z)).2
    (outputHalfPlaneCoordinate_im_nonneg A.reference hz)
  exact contDiffAt_fromOutputHalfPlane (hd.comp contDiff_fst).contDiffAt hW hIm

include hc hr hd in
/-- Joint smoothness of the actual inverse on every moving closed surface. -/
theorem discTransportInverse_contDiffAt [CompleteSpace P] {p : P} (hp : p ∈ A.transportParameters)
    {z : ℂ} (hz : z ∈ (A.domain p).surface) :
    ContDiffAt ℝ ∞ (fun x : P × ℂ ↦ A.discTransportInverse x.1 x.2) (p,z) := by
  let f : P × ℂ → P × ℂ := fun x ↦ (x.1, outputHalfPlaneCoordinate (A.domain x.1) x.2)
  have hf : ContDiffAt ℝ ∞ f (p,z) := contDiffAt_fst.prodMk
    (contDiffAt_outputHalfPlaneCoordinate (hd.comp contDiff_fst).contDiffAt contDiffAt_snd hz)
  have hW := (A.planeTransportInverse_contDiffAt hc hr hp (f (p,z)).2).comp (p,z) hf
  have hIm := ((A.planeTransportInverse_mapsTo hp) (outputHalfPlane_mapsTo _ hz)).1
  exact contDiffAt_fromOutputHalfPlane (d := fun _ : P × ℂ ↦ A.reference) contDiffAt_const hW hIm

include hc hr hd in
theorem discTransport_contDiffOn (p : P) :
    ContDiffOn ℝ ∞ (A.discTransport p) A.reference.surface := by
  intro z hz
  exact ((A.discTransport_contDiffAt hc hr hd p hz).comp z
    (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt

include hc hr hd in
theorem discTransportInverse_contDiffOn [CompleteSpace P] {p : P} (hp : p ∈ A.transportParameters) :
    ContDiffOn ℝ ∞ (A.discTransportInverse p) (A.domain p).surface := by
  intro z hz
  exact ((A.discTransportInverse_contDiffAt hc hr hd hp hz).comp z
    (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt

end Smooth
end JainFirst.NativeInterface.V2.MarkedAffineSplice.MovingAffineEnds
