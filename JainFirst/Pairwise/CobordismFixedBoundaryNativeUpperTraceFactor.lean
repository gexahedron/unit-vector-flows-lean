module

public import JainFirst.Pairwise.CobordismFixedBoundaryIncomingTraceFactor
public import JainFirst.Pairwise.CylindricalGraphFredholmEnds

/-! The exact upper trace on the native cylindrical ends in the
original planar and compact product frame. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold
open JainFirst.Floer JainFirst.Native.StripAnalysis

namespace JainFirst.Pairwise.CylindricalGraphFredholm

open Floer.V4 GraphTrace NativeInterface.V2 NativeCylindricalGraph
  NativeCylindricalReindex NativeCylindricalOriginalEnds
  GraphCoefficients.NativeVertexSupport CylindricalGraphBraneAttachment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)

local notation "RD" => RemainingDart edge
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "IP" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "IC" => (ModelWithCorners.prod IP (sphereProductModel RD))
local notation "IA" => (ModelWithCorners.prod (ModelWithCorners.prod Iℂ IP) (sphereProductModel RD))
local notation "Pair" => UnitSphere × UnitSphere
local notation "F" => (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
  (RD → EuclideanSpace ℝ (Fin 2))

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The actual upper brane tangent on the open native end is the
horizontal line times the tangent of the retained compact end in the
same product frame. This applies at every point of the end window, not
just at an intersection with the lower brane. -/
theorem nativeUpperTracePlane_horizontal (s : Finset E) (i : Fin 3)
    (he : i = 1 → edge ∉ s)
    (p : endCylinderDomain edge hR W s i)
    (q : cylindricalTrace hR × NativeStageCarrier (remainingActive edge s))
    (hpq : horizontalEndEmbedding edge hR W s i p.val = upperEmbedding edge hR s q)
    (e : F ≃L[ℝ] TangentSpace IC
      (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s i) p.val.2))
    (m t : ℝ) :
    let height := (nativeCylindricalSelectedEndPoint W i).im
    let P' := compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s i)
    let a := (Diffeomorph.prodAssocOfModels Iℂ IP (sphereProductModel RD) ℂ Pair (RD → UnitSphere) ∞).symm
    let x := ((cobordismFixedPlanarEmbedding (contDiff_const (c := height))).prodMap P') p.val
    let frame := (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr e
    (mfderiv (ModelWithCorners.prod IT (nativeStageModel (remainingActive edge s))) IA
      (upperEmbedding edge hR s) q).range.comap
      (frame.trans (a.mfderivToContinuousLinearEquiv (by simp) x)).toContinuousLinearMap.toLinearMap =
      (incomingPlanarSlopePlanes m true t).prod
        ((mfderiv (nativeStageModel (endIndex edge s i).1) IC P' p.val.2).range.comap
          e.toContinuousLinearMap.toLinearMap) := by
  dsimp only
  rw [← horizontalEnd_tangent_eq_upper edge hR W s i he p q hpq]
  let height := (nativeCylindricalSelectedEndPoint W i).im
  let P' := compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s i)
  have hh : HasDerivAt (fun _ : ℝ ↦ height) 0 p.val.1 := hasDerivAt_const _ _
  have h := cobordismFixedBoundary_lowerTracePlane_slope
    (contDiff_const (c := height)) P' p.val hh e
  have hline : incomingPlanarSlopePlanes 0 false 0 = incomingPlanarSlopePlanes m true t := by
    rw [incomingPlanarSlopePlanes_lower, incomingPlanarSlopePlanes_upper]
    change Submodule.span ℝ ({1 + (0 : ℂ) * Complex.I} : Set ℂ) = Submodule.span ℝ {(1 : ℂ)}
    simp
  rw [hline] at h
  exact h

end JainFirst.Pairwise.CylindricalGraphFredholm

/-- info: 'JainFirst.Pairwise.CylindricalGraphFredholm.nativeUpperTracePlane_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.CylindricalGraphFredholm.nativeUpperTracePlane_horizontal
