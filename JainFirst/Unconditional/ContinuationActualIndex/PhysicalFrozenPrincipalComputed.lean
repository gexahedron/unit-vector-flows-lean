module

public import JainFirst.Unconditional.ContinuationActualIndex.PhysicalFrozenVerticalFrameMatrix
public import JainFirst.Pairwise.HamiltonianImageContinuationChartCompactness

/-!
# The computed normalized principal of the actual frozen moving chart

The complementary shear transports the actual physical coefficient to
the native ACS in the retained frozen chord-start frame. In particular
there is no separate spectral ACS to choose, and the true transverse
time and the original frame are both retained.
-/

@[expose] public noncomputable section

open Manifold TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2000000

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
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "face" d => ite (d = true) chordFinish chordStart

/-- The frozen end symbol is already in the same product tangent fibre.
This equality uses the exact selected coefficient at every time, not a
constant approximation to the ACS and not an independently chosen chart. -/
theorem retainedMovingPhysicalPrincipal_comp_shear_of_exactMatrix
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward d : Bool)
    (u : C(Square,Target))
    (F : CobordismFixedBoundaryAmbientFrame incl (planarGaugePullbackCenter W forward u))
    {form : SmoothTwoForm I Target} (C₀ : ContinuationData form) (s₀ : ℝ)
    (hEnd : ∀ t, u (face d,t) = u (face d,chordStart)) (t : ChordInterval) (w : Fibre) :
    let v := planarGaugePullbackCenter W forward u
    let c : C(Square,ℂ) := ⟨fun q ↦ (v q).1.1,v.continuous.fst.fst⟩
    let v₀ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.1,v.continuous.fst.snd.fst⟩
    let v₁ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.2,v.continuous.fst.snd.snd⟩
    let f : C(Square,D → UnitSphere) := ⟨fun q ↦ (v q).2,v.continuous.snd⟩
    ∀ (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁) (Td : StripProductTransport f),
    (∀ j, SphereStripCertifiedTails (stripSphereCoordinate f j) (Td.coords j).matrix) →
    (∀ q, F.matrix q = (mixedStageCobordismRelativeProductRotationFrame D c v₀ v₁ f T₀ T₁ Td).matrix q) →
    let q : Square := (face d,t)
    let q₀ : Square := (face d,chordStart)
    let x := u q₀
    let κ := movingBoundaryClock forward (face d)
    let gain := κ * selectedPlanarProfileDerivative W (planarGaugeMotion W (-κ) x).1.1
    let Eₜ := retainedMovingPhysicalVerticalFrame W forward u F q
    let E₀ := retainedMovingPhysicalVerticalFrame W forward u F q₀
    let Jₜ := (C₀.targetStructure (s₀,(t : ℝ)) (u q)).transport Eₜ.symm.toLinearEquiv
    let J₀ := (C₀.targetStructure (s₀,(t : ℝ)) x).transport E₀.symm.toLinearEquiv
    Jₜ (continuationIndexFibreShear ((t : ℝ)*gain) w) =
      continuationIndexFibreShear ((t : ℝ)*gain) (J₀ w) := by
  dsimp only
  intro T₀ T₁ Td hCert hMat
  let q : Square := (face d,t)
  let q₀ : Square := (face d,chordStart)
  let x := u q₀
  let κ := movingBoundaryClock forward (face d)
  let gain := κ * selectedPlanarProfileDerivative W (planarGaugeMotion W (-κ) x).1.1
  let Eₜ : Fibre ≃L[ℝ] Fibre := retainedMovingPhysicalVerticalFrame W forward u F q
  let E₀ : Fibre ≃L[ℝ] Fibre := retainedMovingPhysicalVerticalFrame W forward u F q₀
  let A := continuationIndexFibreShear (D := D) ((t : ℝ)*gain)
  let Jₜ : Fibre →ₗ[ℝ] Fibre := (C₀.targetStructure (s₀,(t : ℝ)) (u q)).toLinearMap
  let J₀ : Fibre →ₗ[ℝ] Fibre := (C₀.targetStructure (s₀,(t : ℝ)) x).toLinearMap
  have hFrame (y : Fibre) : Eₜ (A y) = E₀ y :=
    retainedMovingPhysicalVerticalFrame_comp_shear_of_exactMatrix W forward d u F x hEnd t y T₀ T₁ Td hCert hMat
  have hJ (y : Fibre) : Jₜ y = J₀ y :=
    congrArg (fun p : Target ↦ (C₀.targetStructure (s₀,(t : ℝ)) p y : Fibre)) (hEnd t)
  apply Eₜ.injective
  change Eₜ (Eₜ.symm (Jₜ (Eₜ (A w)))) = Eₜ (A (E₀.symm (J₀ (E₀ w))))
  simp only [Eₜ.apply_symm_apply,hFrame,E₀.apply_symm_apply,hJ]

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingPhysicalPrincipal_comp_shear_of_exactMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingPhysicalPrincipal_comp_shear_of_exactMatrix
