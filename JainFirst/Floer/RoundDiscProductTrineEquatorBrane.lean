module

public import JainFirst.Floer.RoundDiscProductEquatorLiftedChart
public import JainFirst.Floer.RoundTrineDiscEndpointAcceptance
import all JainFirst.Floer.RoundDiscProductConstantEquator
import all JainFirst.Floer.RoundDiscProductEquatorCoordinates
import all JainFirst.NativeInterface.V2.Data
import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

/-! Native brane presentations for the exact one-constant-round-factor case. -/

@[expose] public noncomputable section

open Complex Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 105000

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩

local notation "V" => EuclideanSpace ℝ (Fin 1)
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "T" => RoundTrineAmbientModel
local notation "V₂" => EuclideanSpace ℝ (Fin 2)
local notation "Iₚ" => triangleModel.prod (𝓡 2)
local notation "Iₕ" => ModelWithCorners.prod 𝓘(ℝ, Fin 3 → ℝ) (𝓡 1)
local notation "e" => (fun a : Circle ↦ Subtype.val (roundDiscSphereEquatorPoint a))

/-- The actual smooth circle model for the equator in the round sphere. -/
def roundDiscEquatorEndpointBrane : BraneData (𝓡 2) UnitSphere where
  modelSpace := V
  chartSpace := V
  model := 𝓡 1
  carrier := Circle
  embedding := e

/-- The actual native product brane attached to the physical trine–equator map. -/
def roundTrineEquatorEndpointBrane : BraneData (E := T × V₂) (H := ModelProd (ModelProd V₂ (ModelProd V₂ V₂)) V₂) Iₚ (TrineProduct × UnitSphere) where
  modelSpace := (Fin 3 → ℝ) × V
  chartSpace := ModelProd (Fin 3 → ℝ) V
  model := Iₕ
  carrier := TrineLevel × Circle
  embedding := fun p ↦ (p.1.val, e p.2)

/-- The circle presentation covers exactly the real equator used by the tube. -/
theorem roundDiscEquatorEndpointBrane_support :
    roundDiscEquatorEndpointBrane.support = roundDiscSphereEquator := by
  ext p
  change (∃ a : Circle, e a = p) ↔ p ∈ roundDiscSphereEquator
  constructor
  · rintro ⟨a, rfl⟩
    exact (roundDiscSphereEquatorPoint a).property
  · intro hp
    obtain ⟨a, ha⟩ := surjective_roundDiscSphereEquatorPoint ⟨p, hp⟩
    exact ⟨a, congrArg Subtype.val ha⟩

/-- The exact supports in the actual native product brane, with its own
intrinsic trine and circle manifold models. -/
theorem roundTrineEquatorEndpointBrane_support :
    roundTrineEquatorEndpointBrane.support = triangle ×ˢ roundDiscSphereEquator := by
  ext p
  change (∃ z : TrineLevel × Circle, (z.1.val, e z.2) = p) ↔ p.1 ∈ triangle ∧ p.2 ∈ roundDiscSphereEquator
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z.1.property, (roundDiscSphereEquatorPoint z.2).property⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨c, hc⟩ := surjective_roundDiscSphereEquatorPoint ⟨p.2, h₂⟩
    exact ⟨(⟨p.1, h₁⟩, c), Prod.ext rfl (congrArg Subtype.val hc)⟩

/-- The prescribed circle parametrization is smooth in the true round
sphere and the native circle manifolds, not just in affine coordinates. -/
theorem contMDiff_roundDiscEquatorEndpointBrane : ContMDiff (𝓡 1) (𝓡 2) ∞ e := by
  have hψ : OnePoint.affineChart ∈ IsManifold.maximalAtlas Iℂ ∞ (OnePoint ℂ) := by
    rw [← OnePoint.chartAt_coe (0 : ℂ)]
    exact IsManifold.chart_mem_maximalAtlas (I := Iℂ) (n := ∞) _
  have hC : ContMDiff Iℂ Iℂ ∞ ((↑) : ℂ → OnePoint ℂ) := by
    rw [← contMDiffOn_univ]
    have h := contMDiffOn_symm_of_mem_maximalAtlas hψ
    exact (h.mono (by intro z _; simp)).congr (fun z _ ↦ (OnePoint.affineChart_symm_apply z).symm)
  exact TiltedTorus.sphereCoordinates.contMDiff.comp (hC.comp (contMDiff_coe_sphere (n := 1)))

end JainFirst.NativeInterface.V2
