module

public import JainFirst.NativeInterface.V2.HarmonicSourceAmbient
import all JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport
import all JainFirst.NativeInterface.V2.AffineDomainTransportSurface
import all JainFirst.NativeInterface.V2.AffineDomainTransportCoordinates
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-! The literal source chart and its inverse preserve the interior of the original disc. -/

open Complex Function Set TauCeti

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n)

local notation "A" => harmonicNormalizedSource hn d₀
local notation "B" => (Fin (n-2) → ℝ)

private theorem outputHalfPlaneCoordinate_im_pos (d : Domain n) {z : ℂ} (hz : z ∈ openDisc) :
    0 < (outputHalfPlaneCoordinate d z).im :=
  bijOn_I_mul_one_add_div_one_sub_ball.mapsTo ((outputFrame d).interior hz)

private theorem fromOutputHalfPlane_mem_open (d : Domain n) {w : ℂ} (hw : 0 < w.im) :
    fromOutputHalfPlane d w ∈ openDisc :=
  (outputFrame d).interior_inv (bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hw)

theorem harmonicSourceTransport_mapsTo_openDisc (p : B) : MapsTo ((A).discTransport p) openDisc openDisc := by
  intro z hz
  let w := outputHalfPlaneCoordinate d₀.val z
  obtain ⟨c,hc,he⟩ := (A).exists_pos_im_planeTransport p w
  have hw : 0 < ((A).planeTransport p w).im := he.symm ▸ mul_pos hc (outputHalfPlaneCoordinate_im_pos d₀.val hz)
  exact fromOutputHalfPlane_mem_open ((A).domain p) hw

theorem harmonicSourceTransportInverse_mapsTo_openDisc {p : B} (hp : p ∈ (A).transportParameters) :
    MapsTo ((A).discTransportInverse p) openDisc openDisc := by
  intro z hz
  let w := outputHalfPlaneCoordinate ((A).domain p) z
  let v := (A).planeTransportInverse p w
  obtain ⟨c,hc,he⟩ := (A).exists_pos_im_planeTransport p v
  have hh := (A).planeTransportInverse_right hp w
  change (A).planeTransport p v = w at hh
  rw [hh] at he
  have h : 0 < c * v.im := he ▸ outputHalfPlaneCoordinate_im_pos ((A).domain p) hz
  exact fromOutputHalfPlane_mem_open d₀.val (lt_of_not_ge fun hv ↦
    (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hc.le hv)) h)

end JainFirst.NativeInterface.V2
