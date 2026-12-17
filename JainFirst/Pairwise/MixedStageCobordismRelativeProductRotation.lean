module

public import JainFirst.Pairwise.MixedStageCobordismRelativeComplexFrame
public import JainFirst.Pairwise.MixedStageCobordismRelativeSphereRotation
public import JainFirst.Pairwise.NativeCylindricalTraceMaslovCore
public import JainFirst.Pairwise.NativeLiftedEdgeCollar
import all JainFirst.SphereProductMaslovSections
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSymplecticFrame

/-!
# The actual planar and spherical rotation frame in one round complex model

Keep the same certified finite-rotation derivatives that enter the native
weighted chart. At the fixed midpoint, product stereographic coordinates
identify the real model with the full native complex determinant model.
In those fixed coordinates the exact frame is complex-linear everywhere.
-/

public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

variable (D : Type) [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rest" => (D → UnitSphere)
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Rₘ" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Fₘ" => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Yₘ" => ((ℂ × RiemannSphereProduct) × (D → OnePoint ℂ))
local notation "Iℝ" => 𝓘(ℝ, ℂ)
local notation "Iₛ" => 𝓡 2
local notation "Iₘ" => ModelWithCorners.prod
  (ModelWithCorners.prod Iℝ (ModelWithCorners.prod Iₛ Iₛ)) (sphereProductModel D)
local notation "mid" => stripTransportMidpoint

local instance mixedStageCobordismRelativeProductRotationChartedSpaceInst : ChartedSpace Fₘ Yₘ :=
  prodChartedSpace (ℂ × (ℂ × ℂ)) (ℂ × RiemannSphereProduct) (D → ℂ) (D → OnePoint ℂ)

/-- The four factor maps of the full actual coordinate differential, in
the original planar/pair/remaining order. -/
theorem mixedStageCobordismRelativeComplexCoordinateFrame_prod (p : Target) (x : Rₘ) :
    mixedStageCobordismRelativeComplexCoordinateFrame D p x =
      ((x.1.1, (mixedStageCobordismRelativeSphereCoordinateFrame p.1.2.1 x.1.2.1,
        mixedStageCobordismRelativeSphereCoordinateFrame p.1.2.2 x.1.2.2)),
        sphereProductComplexCoordinateFrame D p.2 x.2) := by
  let L : UnitSphere → OnePoint ℂ := TiltedTorus.sphereCoordinates.symm
  let R : Rest → (D → OnePoint ℂ) := potentialSphereCoordinates D
  have he : (mixedStageCobordismRelativeComplexCoordinates D : Target → Yₘ) =
      Prod.map (Prod.map (id : ℂ → ℂ) (Prod.map L L)) R := by
    funext y
    rw [mixedStageCobordismRelativeComplexCoordinates_apply, cylindricalTraceRiemannCoordinates_apply]
    rfl
  rw [mixedStageCobordismRelativeComplexCoordinateFrame_apply, he,
    modelWithCornersSelf_prod (E := ℂ × (ℂ × ℂ)) (F := D → ℂ),
    modelWithCornersSelf_prod (E := ℂ) (F := ℂ × ℂ),
    modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
  -- Read the derivative as a product of the actual factor derivatives.
  have hL : MDifferentiable Iₛ Iℝ L :=
    TiltedTorus.sphereCoordinates.symm.contMDiff.mdifferentiable (by simp)
  have hR : MDifferentiable (sphereProductModel D) 𝓘(ℝ, D → ℂ) R :=
    (potentialSphereCoordinates D).contMDiff.mdifferentiable (by simp)
  rw [mfderiv_prodMap ((mdifferentiableAt_id).prodMap ((hL p.1.2.1).prodMap (hL p.1.2.2))) (hR p.2),
    mfderiv_prodMap mdifferentiableAt_id ((hL p.1.2.1).prodMap (hL p.1.2.2)),
    mfderiv_prodMap (hL p.1.2.1) (hL p.1.2.2), mfderiv_id,
    mixedStageCobordismRelativeSphereCoordinateFrame_apply,
    mixedStageCobordismRelativeSphereCoordinateFrame_apply,
    sphereProductComplexCoordinateFrame_apply]
  rfl

variable (c : C(Square, ℂ)) (u₀ u₁ : C(Square, UnitSphere)) (v : C(Square, D → UnitSphere))

local notation "u" => (ContinuousMap.prodMk (ContinuousMap.prodMk c (ContinuousMap.prodMk u₀ u₁)) v)
local notation "b₀" => (u₀ (mid, mid))
local notation "b₁" => (u₁ (mid, mid))

/-- The selected fixed complex model of all original physical factors at
the chosen midpoint. The planar factor is unchanged. -/
@[expose] def mixedStageCobordismRelativeFixedModel : Rₘ ≃L[ℝ] Fₘ :=
  ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr
    ((mixedStageCobordismRelativeSphereCoordinateFrame b₀).prodCongr
      (mixedStageCobordismRelativeSphereCoordinateFrame b₁))).prodCongr
    (stripModelComplexCoordinates v)

variable (T₀ : SphereStripTransport u₀) (T₁ : SphereStripTransport u₁) (T : StripProductTransport v)

/-- Exact product of the literal factor derivatives used in the certified
weighted native chart. No invented linearization frame is substituted. -/
def mixedStageCobordismRelativeProductRotationFrame :
    CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u :=
  ((cobordismFixedBoundary_complexFrame c).prodMap
    ((mixedStageCobordismRelativeCertifiedSphereFrame u₀ T₀).prodMap (mixedStageCobordismRelativeCertifiedSphereFrame u₁ T₁))).prodMap
    (mixedStageCobordismRelativeCertifiedSphereProductFrame v T)

local notation "F" => mixedStageCobordismRelativeProductRotationFrame D c u₀ u₁ v T₀ T₁ T
local notation "e" => mixedStageCobordismRelativeFixedModel D u₀ u₁ v

theorem mixedStageCobordismRelativeProductRotationFrame_apply (q : Square) (x : Rₘ) :
    (F).frame q x =
      ((x.1.1, ((mixedStageCobordismRelativeCertifiedSphereFrame u₀ T₀).frame q x.1.2.1,
        (mixedStageCobordismRelativeCertifiedSphereFrame u₁ T₁).frame q x.1.2.2)), T.tangentFromModel q x.2) := by
  unfold mixedStageCobordismRelativeProductRotationFrame
  change ((x.1.1, ((mixedStageCobordismRelativeCertifiedSphereFrame u₀ T₀).frame q x.1.2.1,
    (mixedStageCobordismRelativeCertifiedSphereFrame u₁ T₁).frame q x.1.2.2)),
    (mixedStageCobordismRelativeCertifiedSphereProductFrame v T).frame q x.2) = _
  rw [mixedStageCobordismRelativeCertifiedSphereProductFrame_apply]

/-- The actual selected native frame has one fixed complex readout on the
entire compactification. This is a consequence of the finite rotations. -/
theorem mixedStageCobordismRelativeProductRotationFrame_roundReadout :
    mixedStageCobordismRelativeRoundReadout D (F) (e) := by
  intro q z
  change mixedStageCobordismRelativeComplexCoordinateFrame D (u q)
      ((F).frame q ((e).symm (Complex.I • z))) =
    Complex.I • mixedStageCobordismRelativeComplexCoordinateFrame D (u q) ((F).frame q ((e).symm z))
  rw [mixedStageCobordismRelativeProductRotationFrame_apply,
    mixedStageCobordismRelativeProductRotationFrame_apply,
    mixedStageCobordismRelativeComplexCoordinateFrame_prod,
    mixedStageCobordismRelativeComplexCoordinateFrame_prod]
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · exact mixedStageCobordismRelativeCertifiedSphereFrame_readout u₀ T₀ q z.1.2.1
      · exact mixedStageCobordismRelativeCertifiedSphereFrame_readout u₁ T₁ q z.1.2.2
  · let h := stripModelComplexCoordinates_intertwines v
    change sphereProductComplexCoordinateFrame D (v q)
        (T.tangentFromModel q ((stripModelComplexCoordinates v).symm (Complex.I • z.2))) =
      Complex.I • sphereProductComplexCoordinateFrame D (v q)
        (T.tangentFromModel q ((stripModelComplexCoordinates v).symm z.2))
    simpa only [StripProductTransport.complexTangentFrame_apply] using
      (T.complexTangentFrame (stripModelComplexCoordinates v) h q).map_smul Complex.I z.2

/-- The selected constant model is symplectic in the literal product form
on the entire strip, not merely at its two ends. -/
theorem mixedStageCobordismRelativeProductRotationFrame_area
    (q : Square) (x y : Rₘ) :
    (nativeLiftedCollarForm.prod (sphereProductForm D)).eval₂ (u q)
      ((F).frame q x) ((F).frame q y) =
      (nativeLiftedCollarForm.prod (sphereProductForm D)).eval₂ (u (mid, mid)) x y := by
  rw [mixedStageCobordismRelativeProductRotationFrame_apply,
    mixedStageCobordismRelativeProductRotationFrame_apply]
  simp only [SmoothTwoForm.eval₂_prod, Manifold.tangentSpaceProdEquiv_apply]
  let E (p : ℂ) : ℝ := stdComplexSymplecticForm.constSmooth.eval₂ p x.1.1 y.1.1
  let S₀ := mixedStageCobordismRelativeCertifiedSphereFrame u₀ T₀
  let S₁ := mixedStageCobordismRelativeCertifiedSphereFrame u₁ T₁
  change E (c q) +
      (sphereAreaForm.eval₂ (u₀ q) (S₀.frame q x.1.2.1) (S₀.frame q y.1.2.1) +
        sphereAreaForm.eval₂ (u₁ q) (S₁.frame q x.1.2.2) (S₁.frame q y.1.2.2)) +
      (sphereProductForm D).eval₂ (v q) (T.tangentFromModel q x.2) (T.tangentFromModel q y.2) =
    E (c (mid, mid)) + (sphereAreaForm.eval₂ b₀ x.1.2.1 y.1.2.1 +
      sphereAreaForm.eval₂ b₁ x.1.2.2 y.1.2.2) +
      (sphereProductForm D).eval₂ (v (mid, mid)) x.2 y.2
  have hE (p : ℂ) : E p = stdComplexSymplecticForm x.1.1 y.1.1 :=
    SymplecticForm.fromTangentSpace_constSmooth_apply stdComplexSymplecticForm p _ _
  rw [hE, hE, mixedStageCobordismRelativeCertifiedSphereFrame_area u₀ T₀,
    mixedStageCobordismRelativeCertifiedSphereFrame_area u₁ T₁,
    StripProductTransport.tangentFromModel_eval₂ v T, StripProductTransport.modelSymplecticForm,
    SymplecticForm.transport_apply, SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
  rfl

end JainFirst.Pairwise
