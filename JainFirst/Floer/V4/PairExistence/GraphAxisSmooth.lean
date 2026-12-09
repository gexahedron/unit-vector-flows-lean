module

public import JainFirst.Floer.V4.PairExistence.GraphAxisRotation
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
public import Mathlib.Analysis.SpecialFunctions.Exponential
import all JainFirst.Floer.V4.PairExistence.GraphAxisRotation

/-!
# Joint smoothness of the actual round rotation exponential

The ambient matrix formula is smooth for arbitrary positions and axes.
On the actual sphere product it agrees with the jointly smooth
rotation, so it can also be used off the compact set of strip data.
-/

public noncomputable section

open Function Manifold Matrix NormedSpace Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator BigOperators

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

theorem contDiff_mulVec_three {n : ℕ∞ω} :
    ContDiff ℝ n (fun z : M₃ × R³ ↦ z.1 *ᵥ z.2) := by
  apply contDiff_pi.2
  intro i
  rw [show (fun z : M₃ × R³ ↦ (z.1 *ᵥ z.2) i) =
      (fun z ↦ ∑ j, z.1 i j * z.2 j) from rfl]
  apply ContDiff.sum
  intro j _
  let L : M₃ →L[ℝ] ℝ :=
    (show M₃ →ₗ[ℝ] ℝ from
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }).toContinuousLinearMap
  exact (L.contDiff.comp contDiff_fst).mul (by fun_prop)

/-- An unrestricted ambient version of the sphere-coordinate exponential. -/
def sphereAxisAmbient (a : R³) (t : ℝ) (x : Vec3) : Vec3 :=
  toLp 2 (exp (t • crossProductMatrix ℝ a) *ᵥ ofLp x)

theorem contDiff_sphereAxisAmbient {n : ℕ∞ω} :
    ContDiff ℝ n (fun z : (R³ × ℝ) × Vec3 ↦ sphereAxisAmbient z.1.1 z.1.2 z.2) := by
  let L := (crossProductMatrix ℝ).toContinuousLinearMap
  let Q := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have hA : ContDiff ℝ n (fun z : (R³ × ℝ) × Vec3 ↦ (z.1.2 • L z.1.1 : M₃)) :=
    (show ContDiff ℝ n (fun z : (R³ × ℝ) × Vec3 ↦ z.1.2) by fun_prop).smul
      (L.contDiff.comp (by fun_prop))
  have he := (NormedSpace.contDiff_exp ℝ (A := M₃) (k := n)).comp hA
  exact Q.symm.contDiff.comp (contDiff_mulVec_three.comp
    (he.prodMk (Q.contDiff.comp contDiff_snd)))

variable {D : Type} [Fintype D]

local notation "P" => (D → UnitSphere)
local notation "Raw" => (D → R³)
local notation "Iₛ" => sphereProductModel D

theorem sphereAxisAmbient_eq_graphAxisRotation (a : Raw) (t : ℝ) (x : P) (d : D) :
    sphereAxisAmbient (a d) t (x d : Vec3) = (graphAxisRotation a t x d : Vec3) := by
  apply ofLp_injective (p := 2)
  rw [graphAxisRotation_coordinates, sphereAxisAmbient, ofLp_toLp]

/-- The genuinely parametrized rotation of the sphere product is smooth
in the axes, time and actual sphere point. -/
theorem contMDiff_graphAxisRotation_joint :
    ContMDiff (((𝓘(ℝ, Raw)).prod (𝓘(ℝ))).prod Iₛ) Iₛ ∞
      (fun z : (Raw × ℝ) × P ↦ graphAxisRotation z.1.1 z.1.2 z.2) := by
  let Iₐ := ((𝓘(ℝ, Raw)).prod (𝓘(ℝ))).prod Iₛ
  let : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩
  apply contMDiff_pi_iff.2
  intro d
  let f (z : (Raw × ℝ) × P) := sphereAxisAmbient (z.1.1 d) z.1.2 (z.2 d : Vec3)
  have hinput : ContMDiff Iₐ 𝓘(ℝ, (R³ × ℝ) × Vec3) ∞
      (fun z : (Raw × ℝ) × P ↦ ((z.1.1 d, z.1.2), (z.2 d : Vec3))) := by
    have h₁ : ContMDiff Iₐ 𝓘(ℝ, R³) ∞ (fun z : (Raw × ℝ) × P ↦ z.1.1 d) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ R³) d).contDiff.contMDiff.comp
        (contMDiff_fst.comp contMDiff_fst)
    have h₂ : ContMDiff Iₐ 𝓘(ℝ) ∞ (fun z : (Raw × ℝ) × P ↦ z.1.2) :=
      contMDiff_snd.comp contMDiff_fst
    have h₃ : ContMDiff Iₐ 𝓘(ℝ, Vec3) ∞ (fun z : (Raw × ℝ) × P ↦ (z.2 d : Vec3)) :=
      contMDiff_coe_sphere.comp ((contMDiff_apply (i := d)).comp contMDiff_snd)
    have h₁₂ : ContMDiff Iₐ 𝓘(ℝ, R³ × ℝ) ∞ (fun z : (Raw × ℝ) × P ↦ (z.1.1 d, z.1.2)) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact h₁.prodMk h₂
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h₁₂.prodMk h₃
  have hf : ContMDiff Iₐ 𝓘(ℝ, Vec3) ∞ f := contDiff_sphereAxisAmbient.contMDiff.comp hinput
  have hmem (z : (Raw × ℝ) × P) : f z ∈ Metric.sphere (0 : Vec3) 1 := by
    rw [show f z = (graphAxisRotation z.1.1 z.1.2 z.2 d : Vec3) from
      sphereAxisAmbient_eq_graphAxisRotation _ _ _ _]
    exact (graphAxisRotation z.1.1 z.1.2 z.2 d).property
  have he : (fun z : (Raw × ℝ) × P ↦ graphAxisRotation z.1.1 z.1.2 z.2 d) =
      Set.codRestrict f _ hmem := by
    funext z
    exact Subtype.ext (sphereAxisAmbient_eq_graphAxisRotation _ _ _ _).symm
  rw [he]
  exact hf.codRestrict_sphere hmem

end JainFirst.Floer.V4
