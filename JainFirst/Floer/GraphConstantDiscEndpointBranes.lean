module

public import JainFirst.Antidiagonal
public import JainFirst.NativeInterface.V2.Data
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.NativeInterface.V2.Data

/-!
# The original antidiagonal carrier and ambient pair norm

The inactive edge is parametrized by its original sphere, with the
literal embedding `x ↦ (x, -x)`. Its physical ambient norm is read by the
two coordinatewise sphere inclusions; the equality uses the project's
actual sphere tangent norm and the actual product maximum norm.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

local notation "I₂" => ModelWithCorners.prod (𝓡 2) (𝓡 2)
local notation "A₂" => Vec3 × Vec3
local notation "F₂" => EuclideanSpace ℝ (Fin 2)

local instance graphConstantDiscEndpointSphereFinrank :
    Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩

/-- The literal original antidiagonal sphere as an intrinsic brane. -/
def graphConstantDiscEndpointAntidiagonalBrane : BraneData I₂ (UnitSphere × UnitSphere) where
  modelSpace := F₂
  chartSpace := F₂
  model := 𝓡 2
  carrier := UnitSphere
  embedding := fun x ↦ (x, -x)

theorem graphConstantDiscEndpointAntidiagonalBrane_support :
    graphConstantDiscEndpointAntidiagonalBrane.support =
      {x : UnitSphere × UnitSphere | x.2 = -x.1} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rfl
  · intro hx
    exact ⟨x.1, Prod.ext rfl hx.symm⟩

/-- Smooth embeddedness is supplied by the already proved original
Lagrangian antidiagonal embedding. -/
theorem graphConstantDiscEndpointAntidiagonalBrane_isSmoothEmbedding :
    IsSmoothEmbedding graphConstantDiscEndpointAntidiagonalBrane.model I₂ ∞
      graphConstantDiscEndpointAntidiagonalBrane.embedding :=
  isLagrangianEmbedding_antidiagonal.isSmoothEmbedding

/-- The actual ambient inclusion of the two sphere factors. -/
def graphConstantDiscEndpointPairInclusion : UnitSphere × UnitSphere → A₂ :=
  Prod.map (↑) (↑)

theorem graphConstantDiscEndpointPairInclusion_contMDiff :
    ContMDiff I₂ 𝓘(ℝ, A₂) ∞ graphConstantDiscEndpointPairInclusion := by
  have h : ContMDiff (𝓡 2) 𝓘(ℝ, Vec3) ∞ ((↑) : UnitSphere → Vec3) := contMDiff_coe_sphere
  simpa +instances only [graphConstantDiscEndpointPairInclusion, ModelProd,
    ← modelWithCornersSelf_prod, chartedSpaceSelf_prod] using h.prodMap h

/-- The derivative of the literal sphere-pair inclusion is isometric
for the native tangent norm used in the physical endpoint predicate. -/
theorem norm_mvfderiv_graphConstantDiscEndpointPairInclusion
    (p : UnitSphere × UnitSphere) (v : TangentSpace I₂ p) :
    ‖mvfderiv I₂ graphConstantDiscEndpointPairInclusion p v‖ =
      ‖tangentSpaceCastModel I₂ p v‖ := by
  let c : UnitSphere → Vec3 := (↑)
  have hc : ContMDiff (𝓡 2) 𝓘(ℝ, Vec3) ∞ c := contMDiff_coe_sphere
  have hproj (l : A₂ →L[ℝ] Vec3) (q : UnitSphere × UnitSphere → UnitSphere)
      (hl : (l : A₂ → Vec3) ∘ graphConstantDiscEndpointPairInclusion = c ∘ q)
      (hq : MDifferentiableAt I₂ (𝓡 2) q p) :
      l (mvfderiv I₂ graphConstantDiscEndpointPairInclusion p v) =
        mvfderiv (𝓡 2) c (q p) (mfderiv I₂ (𝓡 2) q p v) := by
    have h := mfderiv_comp_apply p l.differentiableAt.mdifferentiableAt
      ((graphConstantDiscEndpointPairInclusion_contMDiff p).mdifferentiableAt (by simp)) v
    rw [hl, ContinuousLinearMap.mfderiv_eq] at h
    exact h.symm.trans (mfderiv_comp_apply p ((hc (q p)).mdifferentiableAt (by simp)) hq v)
  have h₁ := hproj (ContinuousLinearMap.fst ℝ Vec3 Vec3) Prod.fst rfl mdifferentiableAt_fst
  have h₂ := hproj (ContinuousLinearMap.snd ℝ Vec3 Vec3) Prod.snd rfl mdifferentiableAt_snd
  rw [mfderiv_fst] at h₁
  rw [mfderiv_snd] at h₂
  have hd : mvfderiv I₂ graphConstantDiscEndpointPairInclusion p v =
      (mvfderiv (𝓡 2) c p.1 v.1, mvfderiv (𝓡 2) c p.2 v.2) := Prod.ext h₁ h₂
  rw [hd]
  change _ = ‖(show F₂ × F₂ from v)‖
  simp only [Prod.norm_def, c, Floer.V4.norm_mvfderiv_unitSphere_coe]
  rfl

end JainFirst.NativeInterface.V2
