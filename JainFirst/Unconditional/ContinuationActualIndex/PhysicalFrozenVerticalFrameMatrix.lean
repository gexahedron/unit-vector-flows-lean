module

public import JainFirst.Unconditional.ContinuationActualIndex.PhysicalVerticalFrameCore
public import JainFirst.Unconditional.ContinuationActualIndex.FrozenRotationShear

/-!
# Literal selected rotation witness in the original physical chart

A specified full product rotation witness on the exact pulled-back centre
normalizes the actual original tapered physical vertical frame on its
frozen chord. The one chosen frame is recovered from its exact matrices
using the original immersion; no independent frame is chosen.
-/

@[expose] public noncomputable section

open Manifold TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2400000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "face" d => ite (d = true) chordFinish chordStart

/-- Use the specified selected product matrices on the exact pulled-back
centre. This identifies the physical complementary shear before any
changes of operator weight or normalization of spectral coordinates. -/
theorem retainedMovingPhysicalVerticalFrame_comp_shear_of_exactMatrix
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward d : Bool)
    (u : C(Square,Target))
    (F : CobordismFixedBoundaryAmbientFrame incl (planarGaugePullbackCenter W forward u))
    (x : Target) (hEnd : ∀ t, u (face d,t) = x) (t : ChordInterval) (w : Fibre) :
    let v := planarGaugePullbackCenter W forward u
    let c : C(Square,ℂ) := ⟨fun q ↦ (v q).1.1,v.continuous.fst.fst⟩
    let v₀ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.1,v.continuous.fst.snd.fst⟩
    let v₁ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.2,v.continuous.fst.snd.snd⟩
    let f : C(Square,D → UnitSphere) := ⟨fun q ↦ (v q).2,v.continuous.snd⟩
    ∀ (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁) (Td : StripProductTransport f),
    (∀ j, SphereStripCertifiedTails (stripSphereCoordinate f j) (Td.coords j).matrix) →
    (∀ q, F.matrix q = (mixedStageCobordismRelativeProductRotationFrame D c v₀ v₁ f T₀ T₁ Td).matrix q) →
    let κ := movingBoundaryClock forward (face d)
    let x₀ := planarGaugeMotion W (-κ) x
    let gain := κ * selectedPlanarProfileDerivative W x₀.1.1
    (retainedMovingPhysicalVerticalFrame W forward u F (face d,t)
      (continuationIndexFibreShear ((t : ℝ)*gain) w) : Fibre) =
      (retainedMovingPhysicalVerticalFrame W forward u F (face d,chordStart) w : Fibre) := by
  dsimp only
  intro T₀ T₁ Td hCert hMat
  let v := planarGaugePullbackCenter W forward u
  let c : C(Square,ℂ) := ⟨fun q ↦ (v q).1.1,v.continuous.fst.fst⟩
  let v₀ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.1,v.continuous.fst.snd.fst⟩
  let v₁ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.2,v.continuous.fst.snd.snd⟩
  let f : C(Square,D → UnitSphere) := ⟨fun q ↦ (v q).2,v.continuous.snd⟩
  let G := mixedStageCobordismRelativeProductRotationFrame D c v₀ v₁ f T₀ T₁ Td
  have hF (q : Square) (y : Fibre) : (F.frame q y : Fibre) = (G.frame q y : Fibre) := by
    let L := mfderiv I 𝓘(ℝ, A) incl (v q)
    apply (incl).isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (v q)
    change L (F.frame q y) = L (G.frame q y)
    calc
      _ = F.matrix q y := (F.matrix_eq q y).symm
      _ = G.matrix q y := DFunLike.congr_fun (hMat q) y
      _ = _ := G.matrix_eq q y
  have hAt (τ : ChordInterval) :
      ((c.prodMk (v₀.prodMk v₁)).prodMk f) (face d,τ) =
        planarGaugeMotion W (-taperedGaugeClock forward (face d,τ)) x := by
    change planarGaugeMotion W (-taperedGaugeClock forward (face d,τ)) (u (face d,τ)) = _
    rw [hEnd τ]
  have hClock : taperedGaugeClock forward (face d,chordStart) = movingBoundaryClock forward (face d) := by
    simp [taperedGaugeClock]
  let q : Square := (face d,t)
  let q₀ : Square := (face d,chordStart)
  let κ := movingBoundaryClock forward (face d)
  let x₀ := planarGaugeMotion W (-κ) x
  let gain := κ * selectedPlanarProfileDerivative W x₀.1.1
  let A' := continuationIndexFibreShear (D := D) ((t : ℝ) * gain)
  let P (a : Square) (y : Fibre) : Fibre :=
    mfderiv I I (planarGaugeMotion W (taperedGaugeClock forward a)) (v a) y
  let P₀ (y : Fibre) : Fibre := mfderiv I I (planarGaugeMotion W κ) (v q₀) y
  have hP₀ (y : Fibre) : P q₀ y = P₀ y :=
    congrArg (fun s : ℝ ↦ (mfderiv I I (planarGaugeMotion W s) (v q₀) y : Fibre)) hClock
  change (retainedMovingPhysicalVerticalFrame W forward u F q (A' w) : Fibre) =
    (retainedMovingPhysicalVerticalFrame W forward u F q₀ w : Fibre)
  calc
    _ = P q (F.frame q (A' w)) := retainedMovingPhysicalVerticalFrame_apply W forward u F q (A' w)
    _ = P q (G.frame q (A' w)) := congrArg (P q) (hF q (A' w))
    _ = P₀ (G.frame q₀ w) := selectedFrozenRotation_complementary_shear_derivative_constant
      c v₀ v₁ f T₀ T₁ Td W forward d (face d) hCert x hAt t w
    _ = P q₀ (G.frame q₀ w) := (hP₀ _).symm
    _ = P q₀ (F.frame q₀ w) := congrArg (P q₀) (hF q₀ w).symm
    _ = _ := (retainedMovingPhysicalVerticalFrame_apply W forward u F q₀ w).symm

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingPhysicalVerticalFrame_comp_shear_of_exactMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingPhysicalVerticalFrame_comp_shear_of_exactMatrix
