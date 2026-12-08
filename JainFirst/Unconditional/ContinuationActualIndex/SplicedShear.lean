module

public import JainFirst.Unconditional.ContinuationActualIndex.FrozenClock

/-! A single smooth explicit transport, at the exact two frozen physical
chords, for the same original planar part of the continuation frame.
The model transport is an elementary shear matrix in the planar block
and identity in every spherical block. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 GraphTrace
open JainFirst.Unconditional.ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 3900000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ

variable {D : Type}

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))

def continuationIndexPlanarNilpotent : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight Complex.I

/-- The physical derivative of the cylindrical shear on the one real
planar coordinate, as a family of linear maps on the complete fibre. -/
def continuationIndexFibreShear (a : ℝ) : Fibre →L[ℝ] Fibre :=
  (((ContinuousLinearMap.id ℝ ℂ) + a • continuationIndexPlanarNilpotent).prodMap
    (ContinuousLinearMap.id ℝ (R² × R²))).prodMap
    (ContinuousLinearMap.id ℝ (D → R²))

private theorem continuationIndexFibreShear_re_im (a : ℝ) (x : Fibre) :
    ((continuationIndexFibreShear a x).1.1.re,
      (continuationIndexFibreShear a x).1.1.im) = (x.1.1.re, x.1.1.im + a * x.1.1.re) := by
  let y := x.1.1 + (a : ℂ) * ((x.1.1.re : ℂ) * Complex.I)
  change (y.re,y.im) = (x.1.1.re, x.1.1.im + a * x.1.1.re)
  simp [y,Complex.mul_re,Complex.mul_im]

/-- Opposite shear gives the exact fibre inverse, not an approximate
inverse on a compact subdomain. -/
theorem continuationIndexFibreShear_inverse (a : ℝ) (x : Fibre) :
    continuationIndexFibreShear (-a) (continuationIndexFibreShear a x) = x := by
  apply Prod.ext
  · apply Prod.ext
    · apply Complex.ext
      · exact (Prod.mk.inj (continuationIndexFibreShear_re_im (-a)
          (continuationIndexFibreShear a x))).1.trans
          (Prod.mk.inj (continuationIndexFibreShear_re_im a x)).1
      · rw [(Prod.mk.inj (continuationIndexFibreShear_re_im (-a)
          (continuationIndexFibreShear a x))).2,
          (Prod.mk.inj (continuationIndexFibreShear_re_im a x)).1,
          (Prod.mk.inj (continuationIndexFibreShear_re_im a x)).2]
        ring
    · rfl
  · rfl

/-- The exact two plateau end gauges extend on the original strip
without invoking a chosen global complex chart. -/
def continuationIndexSplicedShear (am ap : ℝ) (z : Point) : Fibre →L[ℝ] Fibre :=
  continuationIndexFibreShear
    (z.2 * ((1 - Real.smoothTransition z.1) * am + Real.smoothTransition z.1 * ap))

def selectedPlanarProfileDerivative {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR) (x : ℂ) : ℝ :=
  deriv (fun s ↦ cylindricalTestIncomingProfile W.C W.H s -
    cylindricalTestOutgoingProfile W.C W.H s) x.re

variable [Fintype D]

private theorem continuationIndexFibreShear_eq_physical
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
    (x : Target) (r : ℝ) (a : Fibre) :
    continuationIndexFibreShear (r * selectedPlanarProfileDerivative W x.1.1) a =
      mfderiv I I (planarGaugeMotion W r) x a := by
  rw [planarGaugeMotion_derivative]
  apply Prod.ext
  · apply Prod.ext
    · apply Complex.ext
      · exact (Prod.mk.inj (continuationIndexFibreShear_re_im _ a)).1.trans
          (Prod.mk.inj (cylindrical_shear_fderiv_re_im W.C W.H r x.1.1 a.1.1)).1.symm
      · rw [(Prod.mk.inj (continuationIndexFibreShear_re_im _ a)).2,
          (Prod.mk.inj (cylindrical_shear_fderiv_re_im W.C W.H r x.1.1 a.1.1)).2]
        simp only [selectedPlanarProfileDerivative]
        ring
    · rfl
  · rfl

/-- The splice agrees on both actual complete semi-infinite ends with
the complementary derivative based at their literal zero-H chords.
The constants are read from those physical chords and true endpoint
clock values, not assigned model numbers. -/
theorem continuationIndexSplicedShear_physicalTails
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
    (κm κp : ℝ) (xm xp : Target) :
    let ym := planarGaugeMotion W (-κm) xm
    let yp := planarGaugeMotion W (-κp) xp
    let am := κm * selectedPlanarProfileDerivative W ym.1.1
    let ap := κp * selectedPlanarProfileDerivative W yp.1.1
    (∀ z : Point, z.1 ≤ 0 → ∀ b : Fibre,
      continuationIndexSplicedShear am ap z b =
        mfderiv I I (planarGaugeMotion W (z.2 * κm)) ym b) ∧
    (∀ z : Point, 1 ≤ z.1 → ∀ b : Fibre,
      continuationIndexSplicedShear am ap z b =
        mfderiv I I (planarGaugeMotion W (z.2 * κp)) yp b) := by
  dsimp only
  constructor
  · intro z hz b
    unfold continuationIndexSplicedShear
    rw [Real.smoothTransition.zero_of_nonpos hz]
    simp only [sub_zero,one_mul,zero_mul,add_zero,← mul_assoc]
    exact continuationIndexFibreShear_eq_physical W _ _ b
  · intro z hz b
    unfold continuationIndexSplicedShear
    rw [Real.smoothTransition.one_of_one_le hz]
    simp only [sub_self,zero_mul,one_mul,zero_add,← mul_assoc]
    exact continuationIndexFibreShear_eq_physical W _ _ b

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.continuationIndexSplicedShear_physicalTails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.continuationIndexSplicedShear_physicalTails
