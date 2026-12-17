module

public import JainFirst.Unconditional.ContinuationActualIndex.PhysicalVerticalFrameCore
public import JainFirst.Unconditional.ContinuationActualIndex.PhysicalRotationForm

/-!
# The original moving physical frame has one constant native symplectic form

Use the exact specified product matrices of the chosen original frame.
The real tapered action and those same rotations preserve the original
physical form, so the native compatible principal transport can use one
fixed form, with no separately chosen coordinate or weight.
-/

@[expose] public noncomputable section

open Manifold TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis GraphTrace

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
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "mid" => stripTransportMidpoint
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))

/-- With the exact product rotation matrices of the original chart, the
literal physical frame at every compactified point reads the single
constant physical midpoint pairing. -/
theorem retainedMovingPhysicalVerticalFrame_form_of_exactMatrix
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
    (u : C(Square,Target))
    (F : CobordismFixedBoundaryAmbientFrame incl (planarGaugePullbackCenter W forward u))
    (hω : (ωE).IsNondegenerate) (q : Square) :
    let v := planarGaugePullbackCenter W forward u
    let c : C(Square,ℂ) := ⟨fun q ↦ (v q).1.1,v.continuous.fst.fst⟩
    let v₀ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.1,v.continuous.fst.snd.fst⟩
    let v₁ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.2,v.continuous.fst.snd.snd⟩
    let f : C(Square,D → UnitSphere) := ⟨fun q ↦ (v q).2,v.continuous.snd⟩
    ∀ (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁) (Td : StripProductTransport f),
    (∀ a, F.matrix a = (mixedStageCobordismRelativeProductRotationFrame D c v₀ v₁ f T₀ T₁ Td).matrix a) →
    (hω.symplecticFormAt (u q)).transport
      (retainedMovingPhysicalVerticalFrame W forward u F q).symm.toLinearEquiv =
      hω.symplecticFormAt (v (mid,mid)) := by
  dsimp only
  intro T₀ T₁ Td hMat
  let v := planarGaugePullbackCenter W forward u
  let c : C(Square,ℂ) := ⟨fun q ↦ (v q).1.1,v.continuous.fst.fst⟩
  let v₀ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.1,v.continuous.fst.snd.fst⟩
  let v₁ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.2,v.continuous.fst.snd.snd⟩
  let f : C(Square,D → UnitSphere) := ⟨fun q ↦ (v q).2,v.continuous.snd⟩
  let G := mixedStageCobordismRelativeProductRotationFrame D c v₀ v₁ f T₀ T₁ Td
  have hF (y : Fibre) : (F.frame q y : Fibre) = (G.frame q y : Fibre) := by
    let L := mfderiv I 𝓘(ℝ, A) incl (v q)
    apply (incl).isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (v q)
    change L (F.frame q y) = L (G.frame q y)
    calc
      _ = F.matrix q y := (F.matrix_eq q y).symm
      _ = G.matrix q y := DFunLike.congr_fun (hMat q) y
      _ = _ := G.matrix_eq q y
  let τ := taperedGaugeClock forward q
  let m := planarGaugeMotion (D := D) W τ
  let B (w : Fibre) : Fibre := mfderiv I I m (v q) (G.frame q w)
  let E := retainedMovingPhysicalVerticalFrame W forward u F q
  have hE (w : Fibre) : (E w : Fibre) = B w :=
    (retainedMovingPhysicalVerticalFrame_apply W forward u F q w).trans
      (congrArg (fun z : Fibre ↦ (mfderiv I I m (v q) z : Fibre)) (hF w))
  have hCentre : u q = m (v q) := (planarGaugePullbackCenter_push W forward u q).symm
  apply SymplecticForm.toBilinForm_injective
  apply LinearMap.ext
  intro y
  apply LinearMap.ext
  intro z
  change ((hω.symplecticFormAt (u q)).transport E.symm.toLinearEquiv) y z =
    hω.symplecticFormAt (v (mid,mid)) y z
  rw [SymplecticForm.transport_apply]
  change hω.symplecticFormAt (u q) (E y) (E z) = hω.symplecticFormAt (v (mid,mid)) y z
  erw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
    SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
  let a (p : Target) (z w : Fibre) : ℝ := (ωE).eval₂ p z w
  change a (u q) (E y) (E z) = a (v (mid,mid)) y z
  calc
    _ = a (u q) (B y) (B z) := congrArg₂ (a (u q)) (hE y) (hE z)
    _ = a (m (v q)) (B y) (B z) := congrArg (fun p ↦ a p (B y) (B z)) hCentre
    _ = _ := selectedPhysicalRotation_taperedGauge_area W forward c v₀ v₁ f T₀ T₁ Td q y z

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingPhysicalVerticalFrame_form_of_exactMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingPhysicalVerticalFrame_form_of_exactMatrix
