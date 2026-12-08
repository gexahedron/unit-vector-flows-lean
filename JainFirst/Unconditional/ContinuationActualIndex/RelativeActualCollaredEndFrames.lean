module
public import JainFirst.Unconditional.ContinuationActualIndex.PhysicalFrozenVerticalFrameMatrix

/-! The actual inverse-tapered centre has a possibly nonconstant planar
path even at a zero-H physical stationary chord. The same selected
product-rotation frame and true native complex-coordinate derivative are
nevertheless constant in their complex model across both finite-width
end faces. -/

@[expose] public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4200000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "X" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rₘ" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Fₘ" => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "face" d => ite (d = true) chordFinish chordStart

/-- Both original inverse gauges send the same physical matching end to
the same entire collared path. This does not assert stationarity after
pullback and does not change the clock or either endpoint. -/
theorem selectedInverseGaugeEnd_eq_of_samePhysicalEnd
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward d : Bool)
    (u v : C(Square,X)) (he : ∀ t, u (face d,t) = v (face d,t)) :
    ∀ t, planarGaugePullbackCenter W forward u (face d,t) =
      planarGaugePullbackCenter W forward v (face d,t) := by
  intro t
  change planarGaugeMotion W (-taperedGaugeClock forward (face d,t)) (u (face d,t)) =
    planarGaugeMotion W (-taperedGaugeClock forward (face d,t)) (v (face d,t))
  rw [he t]

/-- The identical selected original product rotation gives a single
complex frame matrix along the whole physical stationary end. No
unchanging auxiliary planar point is asserted or assumed. -/
theorem selectedCollaredRawComplexFrame_const_on_physicalEnd
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward d : Bool)
    (u : C(Square,X)) (x : X) (hEnd : ∀ t, u (face d,t) = x)
    (F : CobordismFixedBoundaryAmbientFrame incl (planarGaugePullbackCenter W forward u))
    (e : Rₘ ≃L[ℝ] Fₘ) (he : mixedStageCobordismRelativeRoundReadout D F e) :
    let v := planarGaugePullbackCenter W forward u
    let c : C(Square,ℂ) := ⟨fun q ↦ (v q).1.1,v.continuous.fst.fst⟩
    let v₀ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.1,v.continuous.fst.snd.fst⟩
    let v₁ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.2,v.continuous.fst.snd.snd⟩
    let f : C(Square,D → UnitSphere) := ⟨fun q ↦ (v q).2,v.continuous.snd⟩
    ∀ (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁) (Td : StripProductTransport f),
    (∀ j, SphereStripCertifiedTails (stripSphereCoordinate f j) (Td.coords j).matrix) →
    (∀ q, F.matrix q = (mixedStageCobordismRelativeProductRotationFrame D c v₀ v₁ f T₀ T₁ Td).matrix q) →
    ∀ t t', mixedStageCobordismRelativeComplexFrame D F e he (face d,t) =
      mixedStageCobordismRelativeComplexFrame D F e he (face d,t') := by
  dsimp only
  intro T₀ T₁ Td hCert hMat t t'
  let v := planarGaugePullbackCenter W forward u
  let c : C(Square,ℂ) := ⟨fun q ↦ (v q).1.1,v.continuous.fst.fst⟩
  let v₀ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.1,v.continuous.fst.snd.fst⟩
  let v₁ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.2,v.continuous.fst.snd.snd⟩
  let f : C(Square,D → UnitSphere) := ⟨fun q ↦ (v q).2,v.continuous.snd⟩
  let G := mixedStageCobordismRelativeProductRotationFrame D c v₀ v₁ f T₀ T₁ Td
  have hF (q : Square) (y : Rₘ) : (F.frame q y : Rₘ) = (G.frame q y : Rₘ) := by
    let L := mfderiv I 𝓘(ℝ, A) incl (v q)
    apply (incl).isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (v q)
    change L (F.frame q y) = L (G.frame q y)
    calc
      _ = F.matrix q y := (F.matrix_eq q y).symm
      _ = G.matrix q y := DFunLike.congr_fun (hMat q) y
      _ = _ := G.matrix_eq q y
  have hS (τ : ChordInterval) : (v (face d,τ)).1.2 = x.1.2 := by
    change (u (face d,τ)).1.2 = x.1.2
    exact congrArg (fun p : X ↦ p.1.2) (hEnd τ)
  have hD (τ : ChordInterval) : (v (face d,τ)).2 = x.2 := by
    change (u (face d,τ)).2 = x.2
    exact congrArg (fun p : X ↦ p.2) (hEnd τ)
  have h₀ (τ : ChordInterval) : v₀ (face d,τ) = x.1.2.1 :=
    congrArg Prod.fst (hS τ)
  have h₁ (τ : ChordInterval) : v₁ (face d,τ) = x.1.2.2 :=
    congrArg Prod.snd (hS τ)
  have hGeom (y : Rₘ) : (F.frame (face d,t) y : Rₘ) = F.frame (face d,t') y := by
    rw [hF,hF]
    exact selectedProductRotation_const_on_frozen_spheres c v₀ v₁ f T₀ T₁ Td
      hCert d h₀ h₁ hD t t' y
  apply ContinuousLinearEquiv.ext
  funext z
  rw [mixedStageCobordismRelativeComplexFrame_apply, mixedStageCobordismRelativeComplexFrame_apply]
  change mixedStageCobordismRelativeComplexCoordinateFrame D (v (face d,t))
      (F.frame (face d,t) (e.symm z)) =
    mixedStageCobordismRelativeComplexCoordinateFrame D (v (face d,t'))
      (F.frame (face d,t') (e.symm z))
  rw [show (F.frame (face d,t) (e.symm z) : Rₘ) = F.frame (face d,t') (e.symm z)
      from hGeom (e.symm z),
    mixedStageCobordismRelativeComplexCoordinateFrame_prod,
    mixedStageCobordismRelativeComplexCoordinateFrame_prod, hS t, hS t', hD t, hD t']

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedInverseGaugeEnd_eq_of_samePhysicalEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selectedInverseGaugeEnd_eq_of_samePhysicalEnd

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedCollaredRawComplexFrame_const_on_physicalEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selectedCollaredRawComplexFrame_const_on_physicalEnd

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

