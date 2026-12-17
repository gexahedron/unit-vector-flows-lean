module

public import JainFirst.Unconditional.ContinuationActualIndex.FrozenRotation
public import JainFirst.Pairwise.MixedStageCobordismRelativeProductRotation
public import JainFirst.Unconditional.ContinuationActualIndex.SplicedShear
public import JainFirst.Floer.V4.PairExistence.StripTransportConstantEnd
import all JainFirst.Unconditional.ContinuationActualIndex.SplicedShear

/-! At a stationary physical chord the full originally selected rotation
and tapered coordinate gauge are constant after the complementary real
shear. Neither spherical block is changed. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 GraphTrace
open JainFirst.Unconditional.ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4300000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "face" b => (ite (b = true) chordFinish chordStart)

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))

variable (c : C(Square, ℂ)) (v₀ v₁ : C(Square, UnitSphere)) (v : C(Square, D → UnitSphere))
  (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁) (T : StripProductTransport v)

local notation "u" => (ContinuousMap.prodMk (ContinuousMap.prodMk c (ContinuousMap.prodMk v₀ v₁)) v)
local notation "F" => (mixedStageCobordismRelativeProductRotationFrame D c v₀ v₁ v T₀ T₁ T)

/-- The planar gain can move through the original product rotation because
that rotation is exactly identity on the planar block. -/
theorem selectedProductRotation_commutes_planarIndexShear (q : Square) (a : ℝ) (w : Fibre) :
    ((F).frame q (continuationIndexFibreShear a w) : Fibre) =
      continuationIndexFibreShear a ((F).frame q w) := by
  rw [mixedStageCobordismRelativeProductRotationFrame_apply,
    mixedStageCobordismRelativeProductRotationFrame_apply]
  rfl

/-- At the two true fixed physical end fibres, the same selected
spherical rotation has no time change even though the auxiliary planar
centre follows the original graph. -/
theorem selectedProductRotation_const_on_frozen_spheres
    (hCert : ∀ k, SphereStripCertifiedTails (stripSphereCoordinate v k) (T.coords k).matrix)
    (b : Bool) {x : Target}
    (h₀ : ∀ t : ChordInterval, v₀ (face b,t) = x.1.2.1)
    (h₁ : ∀ t : ChordInterval, v₁ (face b,t) = x.1.2.2)
    (hD : ∀ t : ChordInterval, v (face b,t) = x.2)
    (t t' : ChordInterval) (w : Fibre) :
    ((F).frame (face b,t) w : Fibre) = ((F).frame (face b,t') w : Fibre) := by
  rw [mixedStageCobordismRelativeProductRotationFrame_apply,
    mixedStageCobordismRelativeProductRotationFrame_apply]
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · exact certifiedSphereFrame_const_on_physicalEnd v₀ T₀ b h₀ t t' w.1.2.1
      · exact certifiedSphereFrame_const_on_physicalEnd v₁ T₁ b h₁ t t' w.1.2.2
  · exact stripProductTransport_tangentFromModel_const_end v T hCert b hD t t' w.2

/-- The exact two-sided plateau fibre shear normalizes the original
moving chart's frozen physical derivative. Both clocks and the base
point are the literal selected ones. -/
theorem selectedFrozenRotation_complementary_shear_derivative_constant
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward b : Bool)
    (clockFace : ChordInterval)
    (hCert : ∀ k, SphereStripCertifiedTails (stripSphereCoordinate v k) (T.coords k).matrix)
    (x : Target)
    (hAt : ∀ t : ChordInterval, u (face b,t) =
      planarGaugeMotion W (-taperedGaugeClock forward (clockFace,t)) x)
    (t : ChordInterval) (w : Fibre) :
    let κ := movingBoundaryClock forward clockFace
    let x₀ := planarGaugeMotion W (-κ) x
    let a := κ * selectedPlanarProfileDerivative W x₀.1.1
    let q : Square := (face b,t)
    let q₀ : Square := (face b,chordStart)
    mfderiv I I (planarGaugeMotion W (taperedGaugeClock forward (clockFace,t))) (u q)
      ((F).frame q (continuationIndexFibreShear ((t : ℝ) * a) w)) =
      mfderiv I I (planarGaugeMotion W κ) (u q₀) ((F).frame q₀ w) := by
  dsimp only
  let κ := movingBoundaryClock forward clockFace
  let x₀ := planarGaugeMotion W (-κ) x
  let a := κ * selectedPlanarProfileDerivative W x₀.1.1
  let q : Square := (face b,t)
  let q₀ : Square := (face b,chordStart)
  have h₀ (z : ChordInterval) : v₀ (face b,z) = x.1.2.1 :=
    congrArg (fun p : Target ↦ p.1.2.1) (hAt z)
  have h₁ (z : ChordInterval) : v₁ (face b,z) = x.1.2.2 :=
    congrArg (fun p : Target ↦ p.1.2.2) (hAt z)
  have hD (z : ChordInterval) : v (face b,z) = x.2 :=
    congrArg (fun p : Target ↦ p.2) (hAt z)
  have hFrame : ((F).frame q w : Fibre) = ((F).frame q₀ w : Fibre) :=
    selectedProductRotation_const_on_frozen_spheres c v₀ v₁ v T₀ T₁ T hCert b h₀ h₁ hD t chordStart w
  have hAt₀ : u q₀ = x₀ := by
    change u (face b,chordStart) = _
    rw [hAt chordStart]
    change planarGaugeMotion W (-taperedGaugeClock forward (clockFace,chordStart)) x =
      planarGaugeMotion W (-movingBoundaryClock forward clockFace) x
    simp [taperedGaugeClock]
  have hShear (d : Fibre) : continuationIndexFibreShear ((t : ℝ) * a) d =
      mfderiv I I (planarGaugeMotion W ((t : ℝ) * κ)) x₀ d := by
    change continuationIndexFibreShear ((t : ℝ) * (κ * selectedPlanarProfileDerivative W x₀.1.1)) d = _
    rw [← mul_assoc]
    exact continuationIndexFibreShear_eq_physical W x₀ ((t : ℝ) * κ) d
  let τ := taperedGaugeClock forward (clockFace,t)
  let f (z : Target) (v : Fibre) : Fibre := mfderiv I I (planarGaugeMotion W τ) z v
  let f₀ (z : Target) (v : Fibre) : Fibre := mfderiv I I (planarGaugeMotion W κ) z v
  let A := continuationIndexFibreShear (D := D) ((t : ℝ) * a)
  let z₀ : Fibre := (F).frame q₀ w
  change f (u q) ((F).frame q (A w)) = f₀ (u q₀) z₀
  calc
    _ = f (u q) (A ((F).frame q w)) :=
      congrArg (f (u q)) (selectedProductRotation_commutes_planarIndexShear c v₀ v₁ v T₀ T₁ T q ((t : ℝ) * a) w)
    _ = f (u q) (A z₀) := congrArg (fun z : Fibre ↦ f (u q) (A z)) hFrame
    _ = f (planarGaugeMotion W (-τ) x) (mfderiv I I (planarGaugeMotion W ((t : ℝ) * κ)) x₀ z₀) :=
      congrArg₂ f (hAt t) (hShear z₀)
    _ = f₀ x₀ z₀ := (selectedFrozenEnd_taperedGauge_derivative_constant W forward clockFace t x z₀ 0).2.1
    _ = f₀ (u q₀) z₀ := congrArg (fun z ↦ f₀ z z₀) hAt₀.symm

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedFrozenRotation_complementary_shear_derivative_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedFrozenRotation_complementary_shear_derivative_constant
