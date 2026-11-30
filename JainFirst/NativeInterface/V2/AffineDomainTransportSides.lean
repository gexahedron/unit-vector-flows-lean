module

public import JainFirst.NativeInterface.V2.AffineDomainTransportSurface
import all JainFirst.NativeInterface.V2.AffineDomainTransportCoordinates
import all JainFirst.NativeInterface.V2.AffineRealMarkSides
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.AffineDomainTransportPlane
import all JainFirst.NativeInterface.V2.AffineDomainTransportInverse
import all JainFirst.NativeInterface.V2.AffineDomainTransportSurface
import JainFirst.Floer.V4.Cards.NodesDomains
import Mathlib.Order.Interval.Set.OrderIso

/-! Literal transport of every indexed boundary arc of the punctured disc. -/

open Complex Function Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice.MovingAffineEnds

open Floer

set_option backward.isDefEq.respectTransparency false

variable {P : Type*} {n : ℕ} {hn : 1 ≤ n} (A : MovingAffineEnds P n hn)

private theorem ofReal_planeTransport_real (p : P) (x : ℝ) :
    ((A.planeTransport p (x : ℂ)).re : ℂ) = A.planeTransport p (x : ℂ) := by
  apply Complex.ext
  · exact ofReal_re _
  · rw [ofReal_im]
    exact ((A.planeTransport_im_eq_zero_iff p _).2 (ofReal_im _)).symm

private theorem planeTransport_real_surjective {p : P} (hp : p ∈ A.transportParameters) :
    Surjective (fun x : ℝ ↦ (A.planeTransport p (x : ℂ)).re) := by
  intro y
  let w := A.planeTransportInverse p (y : ℂ)
  have hMap : A.planeTransport p w = (y : ℂ) := A.planeTransportInverse_right hp _
  have hIm : w.im = 0 := (A.planeTransport_im_eq_zero_iff p w).1 (hMap.symm ▸ ofReal_im y)
  have hReal : (w.re : ℂ) = w := Complex.ext (ofReal_re _) ((ofReal_im _).trans hIm.symm)
  refine ⟨w.re, ?_⟩
  change (A.planeTransport p (w.re : ℂ)).re = y
  rw [hReal, hMap, ofReal_re]

private def realTransportOrderIso {p : P} (hp : p ∈ A.transportParameters) : ℝ ≃o ℝ where
  toEquiv := Equiv.ofBijective _ ⟨(A.planeTransport_real_strictMono hp).injective,
    A.planeTransport_real_surjective hp⟩
  map_rel_iff' := (A.planeTransport_real_strictMono hp).le_iff_le

private theorem realTransportOrderIso_mark {p : P} (hp : p ∈ A.transportParameters) (i : Fin n) :
    A.realTransportOrderIso hp (finiteCoordinate A.reference i) = finiteCoordinate (A.domain p) i := by
  change (A.planeTransport p (finiteCoordinate A.reference i : ℂ)).re = _
  rw [A.planeTransport_mark p i, ofReal_re]

private theorem realTransportOrderIso_interval {k : ℕ} {hk : 1 ≤ k+1}
    (B : MovingAffineEnds P (k+1) hk) {p : P} (hp : p ∈ B.transportParameters) (i : Fin (k+2)) :
    B.realTransportOrderIso hp '' (realBoundaryMarks B.reference).interval i =
      (realBoundaryMarks (B.domain p)).interval i := by
  cases i using Fin.cases with
  | zero =>
    rw [RealBoundaryMarks.interval, Fin.cases_zero, OrderIso.image_Ioi]
    change Ioi (B.realTransportOrderIso hp (finiteCoordinate B.reference (Fin.last k))) =
      Ioi (finiteCoordinate (B.domain p) (Fin.last k))
    rw [B.realTransportOrderIso_mark hp]
  | succ i =>
    by_cases hi : i.val = 0
    · simp only [RealBoundaryMarks.interval, Fin.cases_succ, ite_eq_left hi, OrderIso.image_Iio]
      change Iio (B.realTransportOrderIso hp (finiteCoordinate B.reference i)) =
        Iio (finiteCoordinate (B.domain p) i)
      rw [B.realTransportOrderIso_mark hp]
    · simp only [RealBoundaryMarks.interval, Fin.cases_succ, ite_eq_right hi, OrderIso.image_Ioo]
      change Ioo (B.realTransportOrderIso hp (finiteCoordinate B.reference (RealBoundaryMarks.previous i)))
        (B.realTransportOrderIso hp (finiteCoordinate B.reference i)) =
          Ioo (finiteCoordinate (B.domain p) (RealBoundaryMarks.previous i)) (finiteCoordinate (B.domain p) i)
      rw [B.realTransportOrderIso_mark hp, B.realTransportOrderIso_mark hp]

private theorem discTransport_image_side_succ {k : ℕ} {hk : 1 ≤ k+1}
    (B : MovingAffineEnds P (k+1) hk) {p : P} (hp : p ∈ B.transportParameters) (i : Fin (k+2)) :
    B.discTransport p '' B.reference.side i = (B.domain p).side i := by
  let w := outputHalfPlaneCoordinate (B.domain p)
  have hI := (outputHalfPlane_bijOn (B.domain p)).2.1
  apply (hI.image_eq_image_iff (((B.discTransport_mapsTo hp).mono
    (PolygonDomain.side_subset_surface _ i) Subset.rfl).image_subset) (PolygonDomain.side_subset_surface _ i)).1
  have hw : EqOn (fun z ↦ w (B.discTransport p z))
      (fun z ↦ B.planeTransport p (outputHalfPlaneCoordinate B.reference z)) (B.reference.side i) := by
    intro z hz
    have hDom := PolygonDomain.side_subset_surface B.reference i hz
    have hIm := ((B.planeTransport_mapsTo hp) (outputHalfPlane_mapsTo B.reference hDom)).1
    exact fromOutputHalfPlane_right _ hIm
  have he : (fun x : ℝ ↦ B.planeTransport p (x : ℂ)) =
      (fun x : ℝ ↦ (B.realTransportOrderIso hp x : ℂ)) := by
    funext x
    exact (B.ofReal_planeTransport_real p x).symm
  change w '' (B.discTransport p '' B.reference.side i) = w '' (B.domain p).side i
  rw [image_image w (B.discTransport p), hw.image_eq,
    ← image_image (B.planeTransport p) (outputHalfPlaneCoordinate B.reference) (B.reference.side i),
    outputHalfPlane_image_side B.reference, outputHalfPlane_image_side (B.domain p),
    image_image (B.planeTransport p) Complex.ofReal, he,
    ← image_image Complex.ofReal (B.realTransportOrderIso hp), B.realTransportOrderIso_interval hp]

/-- Side `i` is carried onto side `i`, including the wrapped side before the output. -/
theorem discTransport_image_side {p : P} (hp : p ∈ A.transportParameters) (i : Fin (n+1)) :
    A.discTransport p '' A.reference.side i = (A.domain p).side i := by
  cases n with
  | zero => omega
  | succ k => exact A.discTransport_image_side_succ hp i

theorem discTransport_mapsTo_side {p : P} (hp : p ∈ A.transportParameters) (i : Fin (n+1)) :
    MapsTo (A.discTransport p) (A.reference.side i) ((A.domain p).side i) := by
  intro z hz
  rw [← A.discTransport_image_side hp i]
  exact mem_image_of_mem _ hz

theorem discTransportInverse_image_side {p : P} (hp : p ∈ A.transportParameters) (i : Fin (n+1)) :
    A.discTransportInverse p '' (A.domain p).side i = A.reference.side i := by
  rw [← A.discTransport_image_side hp i]
  exact (A.discTransportInverse_left hp).image_image' (PolygonDomain.side_subset_surface _ i)

theorem discTransportInverse_mapsTo_side {p : P} (hp : p ∈ A.transportParameters) (i : Fin (n+1)) :
    MapsTo (A.discTransportInverse p) ((A.domain p).side i) (A.reference.side i) := by
  intro z hz
  rw [← A.discTransportInverse_image_side hp i]
  exact mem_image_of_mem _ hz

end JainFirst.NativeInterface.V2.MarkedAffineSplice.MovingAffineEnds
