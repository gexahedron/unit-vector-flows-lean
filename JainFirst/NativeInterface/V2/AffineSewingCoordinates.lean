module

public import JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.Floer.Disc
import all JainFirst.Floer.Polygon
import all JainFirst.Floer.V4.Coherence
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Finite real marks and affine sewing coordinates

Every list of strictly increasing finite marks gives an actual disc with
the remaining mark at infinity. Positive affine maps give their disc
rescalings and compose in path order.
-/

open Complex Filter Function Metric Set TauCeti
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

/-- The point on the circle in the Cayley coordinate of a finite real mark. -/
@[expose] def realBoundaryPoint (x : ℝ) : ℂ := ((x : ℂ) - I) / ((x : ℂ) + I)

theorem realBoundaryPoint_tendsto_atTop :
    Tendsto realBoundaryPoint atTop (𝓝 1) := by
  have harctan : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hangle : Tendsto boundaryCayleyAngle atTop (𝓝 (2 * Real.pi)) := by
    change Tendsto (fun x ↦ 2 * (Real.arctan x + Real.pi / 2)) atTop (𝓝 (2 * Real.pi))
    have he : (2 : ℝ) * (Real.pi / 2 + Real.pi / 2) = 2 * Real.pi := by ring
    simpa only [he] using (harctan.add_const (Real.pi / 2)).const_mul 2
  have hphase : Continuous phase := by unfold phase; fun_prop
  have hphaseLimit : phase (2 * Real.pi) = 1 := by
    rw [← zero_add (2 * Real.pi), phase_add_turn]
    simp [phase]
  have h := hphase.continuousAt.tendsto.comp hangle
  rw [hphaseLimit] at h
  change Tendsto (fun x ↦ realBoundaryPoint x) atTop (𝓝 1)
  simpa only [Function.comp_def, phase_boundaryCayleyAngle, realCayley, cayley, realBoundaryPoint] using h

/-- A finite ordered configuration with an additional output at infinity. -/
structure RealBoundaryMarks (n : ℕ) where
  coordinate : Fin (n + 1) → ℝ
  ordered : StrictMono coordinate

namespace RealBoundaryMarks

variable {n : ℕ} (m : RealBoundaryMarks n)

/-- The actual domain of this list of boundary marks. -/
@[expose] def domain : Domain (n + 1) where
  angle := Fin.cases 0 (boundaryCayleyAngle ∘ m.coordinate)
  angle_nonneg i := Fin.cases le_rfl (fun j ↦ (boundaryCayleyAngle_mem _).1.le) i
  angle_lt i := Fin.cases Real.two_pi_pos (fun j ↦ (boundaryCayleyAngle_mem _).2) i
  ordered := by
    intro i j hij
    refine Fin.cases ?_ (fun i ↦ ?_) i j hij
    · intro j
      refine Fin.cases (fun h ↦ (lt_irrefl _ h).elim) (fun j _ ↦ ?_) j
      exact (boundaryCayleyAngle_mem (m.coordinate j)).1
    · intro j
      refine Fin.cases (fun h ↦ (Fin.not_lt_zero _ h).elim) (fun j h ↦ ?_) j
      exact strictMono_boundaryCayleyAngle (m.ordered (Fin.succ_lt_succ_iff.mp h))

theorem puncture_zero : m.domain.puncture 0 = 1 := by
  change Complex.exp ((0 : ℂ) * I) = 1
  simp

theorem puncture_succ (i : Fin (n + 1)) :
    m.domain.puncture i.succ = realBoundaryPoint (m.coordinate i) :=
  phase_boundaryCayleyAngle _

/-- The preceding finite index when the given mark is later than the first. -/
@[expose] def previous (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩

/-- The real interval of the side preceding a mark. -/
@[expose] def interval (i : Fin (n + 1 + 1)) : Set ℝ :=
  Fin.cases (Ioi (m.coordinate (Fin.last n)))
    (fun j ↦ if j.val = 0 then Iio (m.coordinate j)
      else Ioo (m.coordinate (previous j)) (m.coordinate j)) i

theorem side_eq_image (i : Fin (n + 1 + 1)) :
    m.domain.side i = realBoundaryPoint '' m.interval i := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change phase '' Ioo (boundaryCayleyAngle (m.coordinate (Fin.last n)) - 2 * Real.pi) 0 =
      realBoundaryPoint '' Ioi (m.coordinate (Fin.last n))
    rw [phase_image_to_turn (boundaryCayleyAngle_mem _), boundaryCayleyCoordinate_angle]
    rfl
  · unfold Floer.PolygonDomain.side
    rw [ite_eq_right (by simp : j.succ.val ≠ 0)]
    by_cases hj : j.val = 0
    · have hj' : j = 0 := Fin.ext hj
      subst j
      change phase '' Ioo 0 (boundaryCayleyAngle (m.coordinate 0)) =
        realBoundaryPoint '' (if (0 : Fin (n + 1)).val = 0 then Iio (m.coordinate 0)
          else Ioo (m.coordinate (previous 0)) (m.coordinate 0))
      rw [phase_image_from_zero (boundaryCayleyAngle_mem _), boundaryCayleyCoordinate_angle]
      rfl
    · let k : Fin (n + 1 + 1) := ⟨j.succ.val - 1, (Nat.sub_le _ _).trans_lt j.succ.isLt⟩
      have hk : k = (previous j).succ := Fin.ext (by simp only [k, previous, Fin.val_succ]; omega)
      change phase '' Ioo (m.domain.angle k) (boundaryCayleyAngle (m.coordinate j)) =
        realBoundaryPoint '' (if j.val = 0 then Iio (m.coordinate j)
          else Ioo (m.coordinate (previous j)) (m.coordinate j))
      rw [hk, ite_eq_right hj]
      change phase '' Ioo (boundaryCayleyAngle (m.coordinate (previous j)))
        (boundaryCayleyAngle (m.coordinate j)) = _
      rw [phase_image_between (boundaryCayleyAngle_mem _) (boundaryCayleyAngle_mem _),
        boundaryCayleyCoordinate_angle, boundaryCayleyCoordinate_angle]
      rfl

/-- Strictly increasing changes of the real marks transport the matching side. -/
theorem mem_interval_iff {m' : RealBoundaryMarks n} {f : ℝ → ℝ} (hf : StrictMono f)
    (hmarks : ∀ i, m'.coordinate i = f (m.coordinate i)) (i : Fin (n + 1 + 1)) (x : ℝ) :
    f x ∈ m'.interval i ↔ x ∈ m.interval i := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change m'.coordinate (Fin.last n) < f x ↔ m.coordinate (Fin.last n) < x
    rw [hmarks, hf.lt_iff_lt]
  · by_cases hj : j = 0
    · subst j
      change f x < m'.coordinate 0 ↔ x < m.coordinate 0
      rw [hmarks, hf.lt_iff_lt]
    · simp [interval, hj, hmarks, hf.lt_iff_lt]

/-- Real interval transport gives the labelled sides of a component limit. -/
theorem componentLimit {O : Type} {r s : ℕ}
    (X : Fin (r + 2) → O) (Y : Fin (s + 2) → O) (ms : ℕ → RealBoundaryMarks r)
    (m : RealBoundaryMarks s) (φ : ℕ → DiscAutomorphism) (f : ℕ → ℝ → ℝ)
    (hforward : ∀ k x, (φ k).toFun (realBoundaryPoint x) = realBoundaryPoint (f k x))
    (π : Fin (r + 2) → Fin (s + 2)) (j : Fin (s + 2) → Fin (r + 2))
    (hπ : Surjective π) (hπ₀ : π 0 = 0)
    (hmark : ∀ i, Tendsto (fun k ↦ (φ k).invFun ((ms k).domain.puncture i)) atTop
      (𝓝 (m.domain.puncture (π i))))
    (hinterval : ∀ i x, x ∈ m.interval i → ∀ᶠ k in atTop, f k x ∈ (ms k).interval (j i))
    (hlabels : ∀ i, FloerGeometry.sideLabels X (j i) = FloerGeometry.sideLabels Y i) :
    Floer.V4.ComponentLimit X Y (fun k ↦ (ms k).domain) m.domain φ π := by
  refine ⟨hπ, hπ₀, hmark, ?_⟩
  intro i z hz
  rw [m.side_eq_image] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  filter_upwards [hinterval i x hx] with k hk
  refine ⟨j i, ?_, hlabels i⟩
  rw [hforward, (ms k).side_eq_image]
  exact mem_image_of_mem _ hk

end RealBoundaryMarks

/-- An oriented real affine change of half-plane coordinate. -/
structure BoundaryAffine where
  scale : ℝ
  scale_pos : 0 < scale
  offset : ℝ

namespace BoundaryAffine

/-- The real action on finite marks. -/
@[expose] def apply (f : BoundaryAffine) (x : ℝ) : ℝ := f.scale * x + f.offset

/-- Composition in the order of the path through the component tree. -/
@[expose] def trans (f g : BoundaryAffine) : BoundaryAffine :=
  ⟨g.scale * f.scale, mul_pos g.scale_pos f.scale_pos, g.scale * f.offset + g.offset⟩

theorem trans_apply (f g : BoundaryAffine) (x : ℝ) : (f.trans g).apply x = g.apply (f.apply x) := by
  unfold trans apply
  ring

/-- The positive affine map in the disc, fixing the point at infinity. -/
def gauge (f : BoundaryAffine) : DiscAutomorphism :=
  (scaleDisc f.scale f.scale_pos).trans (UnaryStrip.translateDisc f.offset)

theorem gauge_one (f : BoundaryAffine) : f.gauge.toFun 1 = 1 := by
  simp only [gauge, DiscAutomorphism.trans, comp_apply, scaleDisc_one, UnaryStrip.translateDisc_one]

private theorem gauge_cayley (f : BoundaryAffine) {z : ℂ} (hz : 0 ≤ z.im) :
    f.gauge.toFun (cayley z) = cayley ((f.scale : ℂ) * z + f.offset) := by
  have hne : cayley z ≠ 1 := fun h ↦ (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hz).2 h
  have hIm : 0 ≤ ((f.scale : ℂ) * z).im := by
    simpa only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] using mul_nonneg f.scale_pos.le hz
  simp only [gauge, DiscAutomorphism.trans, comp_apply, scaleDisc_eq_cayley _ _ hne]
  change (UnaryStrip.translateDisc f.offset).toFun (cayley ((f.scale : ℂ) * inverseCayley (cayley z))) = _
  rw [inverseCayley_cayley hz]
  exact UnaryStrip.translateDisc_cayley _ hIm

theorem gauge_real (f : BoundaryAffine) (x : ℝ) :
    f.gauge.toFun (realBoundaryPoint x) = realBoundaryPoint (f.apply x) := by
  simpa only [realBoundaryPoint, apply, ofReal_add, ofReal_mul, cayley] using f.gauge_cayley (z := (x : ℂ)) (by simp)

theorem strictMono_apply (f : BoundaryAffine) : StrictMono f.apply := by
  intro x y hxy
  change f.scale * x + f.offset < f.scale * y + f.offset
  linarith [mul_lt_mul_of_pos_left hxy f.scale_pos]

/-- Composition of affine maps is realized by composition of the actual disc gauges. -/
theorem gauge_trans (f g : BoundaryAffine) {z : ℂ} (hz : z ∈ closedDisc) :
    (f.trans g).gauge.toFun z = g.gauge.toFun (f.gauge.toFun z) := by
  by_cases h1 : z = 1
  · subst z
    simp only [gauge_one]
  · let w := inverseCayley z
    have hw : 0 ≤ w.im := inverseCayley_im_nonneg hz h1
    have hfw : 0 ≤ ((f.scale : ℂ) * w + f.offset).im := by
      simpa only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] using mul_nonneg f.scale_pos.le hw
    have hEq := cayley_inverseCayley h1
    change cayley w = z at hEq
    rw [← hEq, (f.trans g).gauge_cayley hw, f.gauge_cayley hw, g.gauge_cayley hfw]
    unfold trans
    push_cast
    congr 1
    ring

end BoundaryAffine

namespace RealBoundaryMarks

/-- Pull the parent markers and side intervals through actual affine disc gauges. -/
theorem componentLimit_of_affine {O : Type} {r s : ℕ}
    (X : Fin (r + 2) → O) (Y : Fin (s + 2) → O) (ms pulled : ℕ → RealBoundaryMarks r)
    (m : RealBoundaryMarks s) (f : ℕ → BoundaryAffine)
    (hcoordinates : ∀ k i, (ms k).coordinate i = (f k).apply ((pulled k).coordinate i))
    (π : Fin (r + 2) → Fin (s + 2)) (j : Fin (s + 2) → Fin (r + 2))
    (hπ : Surjective π) (hπ₀ : π 0 = 0)
    (hmark : ∀ i, Tendsto (fun k ↦ (pulled k).domain.puncture i) atTop (𝓝 (m.domain.puncture (π i))))
    (hinterval : ∀ i x, x ∈ m.interval i → ∀ᶠ k in atTop, x ∈ (pulled k).interval (j i))
    (hlabels : ∀ i, FloerGeometry.sideLabels X (j i) = FloerGeometry.sideLabels Y i) :
    Floer.V4.ComponentLimit X Y (fun k ↦ (ms k).domain) m.domain (fun k ↦ (f k).gauge) π := by
  refine componentLimit X Y ms m (fun k ↦ (f k).gauge) (fun k ↦ (f k).apply)
    (fun k ↦ (f k).gauge_real) π j hπ hπ₀ ?_ ?_ hlabels
  · intro i
    have hmap (k : ℕ) : (f k).gauge.toFun ((pulled k).domain.puncture i) = (ms k).domain.puncture i := by
      refine Fin.cases ?_ (fun a ↦ ?_) i
      · rw [puncture_zero, puncture_zero, BoundaryAffine.gauge_one]
      · rw [puncture_succ, puncture_succ, hcoordinates, BoundaryAffine.gauge_real]
    convert hmark i using 1
    funext k
    rw [← hmap k]
    exact (f k).gauge.inverse.1 (sphere_subset_closedBall ((pulled k).domain.puncture_mem_discBoundary i))
  · intro i x hx
    filter_upwards [hinterval i x hx] with k hk
    exact ((pulled k).mem_interval_iff (f k).strictMono_apply (hcoordinates k) (j i) x).2 hk

end RealBoundaryMarks

end JainFirst.NativeInterface.V2

