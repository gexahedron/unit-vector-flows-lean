module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialHeightField
public import JainFirst.Floer.V4.PairExistence.GraphBlendedAxes
public import JainFirst.Floer.V4.PairExistence.GraphAxisSmooth
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension
import all JainFirst.Floer.V4.PairExistence.GraphAxisRotation
import all JainFirst.Floer.V4.PairExistence.ChordEndRealization
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialHeightField
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.V4.PairExistence.HeightPairFlow
import all JainFirst.Floer.V4.PairExistence.RoundReference
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.NativeInterface.V2.Application

/-!
# Constant compatible axes span every actual graph tangent

For each graph brane, fixed compatible axes form a finite-dimensional
subspace of the real rotation axes. Their true velocities at a point
give precisely the actual embedded tangent subspace at that point.
-/

public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp LieAlgebra.Orthogonal
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

section EmbeddedCurve

variable {F H M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [MetricSpace M] [ChartedSpace H M]

private theorem tangentAt_of_curve (B : BraneData I M)
    [B.model.Boundaryless] [IsManifold B.model ∞ B.carrier]
    (hB : IsSmoothEmbedding B.model I ∞ B.embedding)
    (f : ℝ → M) (x : M) (hx : x ∈ B.support) (hzero : f 0 = x)
    (hf : ContMDiffAt 𝓘(ℝ) I ∞ f 0) (hmem : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ B.support) :
    B.TangentAt x (mfderiv 𝓘(ℝ) I f 0 1) := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨c, hc, hc₀, hEq⟩ := IsImmersionAt.exists_contMDiffAt_comp_eventuallyEq
    (hB.isImmersion.isImmersionAt p) hB.isEmbedding hf (hzero.trans hp.symm) hmem
  have hd := hEq.mfderiv_eq (I := 𝓘(ℝ)) (I' := I)
  rw [mfderiv_comp _ (hc₀.symm ▸ (hB.isImmersion.contMDiff p).mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp)), hc₀] at hd
  rw [tangentAt_iff_mem_tangent B hB.isEmbedding.injective p hp]
  exact ⟨mfderiv 𝓘(ℝ) B.model c 0 1, DFunLike.congr_fun hd (1 : ℝ)⟩

end EmbeddedCurve

private theorem graphAxisRotation_deriv_zero {D : Type} [Fintype D]
    (a : D → Fin 3 → ℝ) (y : D → UnitSphere) :
    (fun t : ℝ ↦ graphAxisRotation a t y) 0 = y ∧
      mfderiv 𝓘(ℝ) (sphereProductModel D) (fun t : ℝ ↦ graphAxisRotation a t y) 0 (1 : ℝ) =
        (sphereProductForm D).hamiltonianVectorField (sphereProductHeight (fun d ↦ toLp 2 (a d))) y := by
  let b : D → Vec3 := fun d ↦ toLp 2 (a d)
  let A := sphereHeightStripData (roundReferenceStripData D) b
  let f (t : ℝ) := graphAxisRotation a t y
  have hflow : (fun t : ℝ ↦ chordFlow A 0 t y) = f := by
    funext t
    rw [chordFlow_eq_productRotation_of_height A b (by rfl), sub_zero]
    rfl
  constructor
  · change f 0 = y
    rw [← congrFun hflow 0, chordFlow_self]
  · have hD := (chordFlow_hasMFDerivAt A (sphereProductForm_isSymplectic D).isNondegenerate 0 0 y).mfderiv
    rw [chordFlow_self, hflow] at hD
    have he := DFunLike.congr_fun hD (1 : ℝ)
    change mfderiv 𝓘(ℝ) (sphereProductModel D) f 0 (1 : ℝ) =
      (1 : ℝ) • (sphereProductForm D).hamiltonianVectorField (sphereProductHeight b) y at he
    simpa only [one_smul] using he

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (label : V2.Label)

local notation "D" => Dart E
local notation "R³" => (Fin 3 → ℝ)
local notation "Raw" => (D → R³)
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Ambient" => (D → Vec3)
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "B" => NativeInterface.V2.graphBranes G φ label
local notation "σ" => sphereProductForm D
local notation "dι" => mfderiv Iₛ Iₐ (sphereProductInclusion D)

/-- A fixed vector space of axes for each concrete brane support. -/
def graphCompatibleAxisModule : Submodule ℝ Raw where
  carrier := {a | GraphAxisCompatible G φ label a}
  zero_mem' := by cases label <;> simp [GraphAxisCompatible]
  add_mem' := by
    intro a b ha hb
    change GraphAxisCompatible G φ label (a + b)
    cases label
    · intro j i
      change a (φ j i).val + b (φ j i).val = a (φ j 0).val + b (φ j 0).val
      exact congrArg₂ (· + ·) (ha j i) (hb j i)
    · intro e
      change a (e, true) + b (e, true) = a (e, false) + b (e, false)
      exact congrArg₂ (· + ·) (ha e) (hb e)
    · intro d
      exact ⟨by simp [Pi.add_apply, (ha d).1, (hb d).1],
        by simp [Pi.add_apply, (ha d).2, (hb d).2]⟩
  smul_mem' := by
    intro c a ha
    change GraphAxisCompatible G φ label (c • a)
    cases label
    · intro j i
      exact congrArg (c • ·) (ha j i)
    · intro e
      exact congrArg (c • ·) (ha e)
    · intro d
      exact ⟨by simp [Pi.smul_apply, (ha d).1], by simp [Pi.smul_apply, (ha d).2]⟩

/-- Physical infinitesimal rotation, linear in the complete vector of axes. -/
def graphAxisAmbientVelocity (x : Ambient) : Raw →ₗ[ℝ] Ambient :=
  LinearMap.pi fun d ↦
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
    e.symm.toLinearEquiv.toLinearMap.comp
      ((crossProduct.flip (ofLp (x d))).comp (LinearMap.proj d))

omit [Fintype E] in
theorem graphAxisAmbientVelocity_eq_heightField (x : Ambient) (a : Raw) :
    graphAxisAmbientVelocity x a = spatialAmbientHeightField D (fun d ↦ toLp 2 (a d)) x := by
  funext d
  change toLp 2 (a d ⨯₃ ofLp (x d)) = toLp 2
    (((soThreeEquiv ℝ (ofLp (toLp 2 (a d)))) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ofLp (x d))
  rw [ofLp_toLp, coe_soThreeEquiv, crossProductMatrix_mulVec]

private theorem graphBranes_boundaryless : ((B).model).Boundaryless := by
  cases label <;> dsimp [graphBranes] <;> infer_instance

private theorem graphAxisRotation_time_smooth (a : Raw) (y : P) :
    ContMDiff 𝓘(ℝ) Iₛ ∞ (fun t : ℝ ↦ graphAxisRotation a t y) := by
  let b : Ambient := fun d ↦ toLp 2 (a d)
  let A := sphereHeightStripData (roundReferenceStripData D) b
  have harg : ContMDiff 𝓘(ℝ) ((𝓘(ℝ).prod 𝓘(ℝ)).prod Iₛ) ∞
      (fun t : ℝ ↦ (((0 : ℝ), t), y)) :=
    ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id).prodMk (contMDiff_const (c := y))
  have hflow := (chordFlow_contMDiff A (sphereProductForm_isSymplectic D).isNondegenerate).comp harg
  refine hflow.congr ?_
  intro t
  change graphAxisRotation a t y = chordFlow A 0 t y
  rw [chordFlow_eq_productRotation_of_height A b (by rfl), sub_zero]
  rfl

/-- Every fixed compatible vector of axes gives a true tangent to the
literal graph brane support. -/
theorem hamiltonianVectorField_mem_graphTangentAt_of_axis (y : P) (hy : y ∈ (B).support)
    (a : Raw) (ha : GraphAxisCompatible G φ label a) :
    (B).TangentAt y ((σ).hamiltonianVectorField (sphereProductHeight (fun d ↦ toLp 2 (a d))) y) := by
  let ℓ : BraneData Iₛ P := graphBranes G φ label
  have hValid := graphBranes_valid G φ label
  let : IsManifold ℓ.model ∞ ℓ.carrier := hValid.1
  let : ℓ.model.Boundaryless := graphBranes_boundaryless G φ label
  have hB : IsSmoothEmbedding ℓ.model Iₛ ∞ ℓ.embedding := hValid.2.1.isSmoothEmbedding
  let f : ℝ → P := fun t ↦ graphAxisRotation a t y
  have hD := graphAxisRotation_deriv_zero a y
  have hy' : y ∈ V2.graphLabels G label := (graphBranes_support G φ label) ▸ hy
  have hf : ContMDiff 𝓘(ℝ) Iₛ ∞ f := graphAxisRotation_time_smooth a y
  have hsup : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ ℓ.support :=
    Filter.Eventually.of_forall fun t ↦ (graphBranes_support G φ label).symm ▸
      graphAxisRotation_mem_graphLabels G φ label a ha t y hy'
  have hT := tangentAt_of_curve ℓ hB f y hy hD.1 hf.contMDiffAt hsup
  exact (congrArg (fun v : Fibre ↦ ℓ.TangentAt y v) hD.2).mp hT

/-- The fixed compatible axes exhaust all actual graph tangents, in the
literal ambient physical coordinates. -/
theorem graphTangentAt_iff_exists_compatible_axis (y : P) (hy : y ∈ (B).support)
    (v : TangentSpace Iₛ y) :
    (B).TangentAt y v ↔ ∃ a : graphCompatibleAxisModule G φ label,
      graphAxisAmbientVelocity (sphereProductInclusion D y) a = dι y v := by
  constructor
  · intro hv
    let a := graphBraneRotationAxis G φ label (fun d ↦ ofLp (y d : Vec3)) (dartRawTangent y v)
    have ha := graphBraneRotationAxis_compatible_of_tangentAt G φ label y v hv
    refine ⟨⟨a, ha⟩, ?_⟩
    funext d
    apply ofLp_injective (p := 2)
    rw [sphereProductInclusion_mfderiv_apply]
    change ofLp (toLp 2 (a d ⨯₃ ofLp (y d : Vec3))) = dartRawTangent y v d
    rw [ofLp_toLp]
    exact graphBraneRotationAxis_cross G φ label y v d
  · rintro ⟨a, ha⟩
    let v₀ := (σ).hamiltonianVectorField (sphereProductHeight (fun d ↦ toLp 2 (a.val d))) y
    have hav : dι y v₀ = dι y v := by
      rw [← ha, graphAxisAmbientVelocity_eq_heightField, spatialAmbientHeightField_eq]
    let L : Fibre →L[ℝ] Ambient := dι y
    have hn (w : Fibre) : ‖L w‖ = ‖w‖ := norm_mvfderiv_sphereProductInclusion D y w
    have hi := (AddMonoidHomClass.isometry_of_norm L hn).injective
    have he : (show Fibre from v₀) = (show Fibre from v) := hi hav
    exact he ▸ hamiltonianVectorField_mem_graphTangentAt_of_axis G φ label y hy _ a.property

end JainFirst.Floer.V4
