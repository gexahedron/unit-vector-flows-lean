module

public import JainFirst.Floer.V4.PairExistence.GraphBlendedAxes
public import JainFirst.Floer.V4.PairExistence.GraphAxisSmooth
import all JainFirst.Floer.V4.PairExistence.GraphAxisRotation
import all JainFirst.Floer.V4.PairExistence.GraphBlendedAxes

/-!
# The finite-dimensional formula for the moving round graph tube

Exponentiate the two-sided axis lift at the actual straightened point
and restore the literal Hamiltonian flow. The same formula extends to
arbitrary finite-dimensional feature vectors for the section calculus.
-/

public noncomputable section

open Function Manifold Matrix NormedSpace Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000

local notation "R³" => (Fin 3 → ℝ)

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (X Y : Option V2.Label)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → R³)
local notation "Height" => (fun d ↦ ofLp (roundGraphHeightAxes G φ X Y d))
local notation "L" X => V2.decoratedLabels G X
local notation "B" X => NativeInterface.V2.graphBranes G φ (V2.decoration X)

/-- The actual graph tube formula with arbitrary physical direction coordinates. -/
def roundGraphRawTube (t : ℝ) (x : P) (v : Raw) : P :=
  graphAxisRotation Height t (graphAxisRotation
    (graphBlendedRotationAxis G φ X Y t (fun d ↦ ofLp (x d : Vec3)) v) 1 x)

/-- The same formula in unrestricted ambient feature variables. -/
def roundGraphAmbientTube (t : ℝ) (x v : Raw) (d : D) : Vec3 :=
  sphereAxisAmbient (Height d) t (sphereAxisAmbient
    (graphBlendedRotationAxis G φ X Y t x v d) 1 (toLp 2 (x d)))

theorem roundGraphAmbientTube_eq_rawTube (t : ℝ) (x : P) (v : Raw) (d : D) :
    roundGraphAmbientTube G φ X Y t (fun d ↦ ofLp (x d : Vec3)) v d =
      (roundGraphRawTube G φ X Y t x v d : Vec3) := by
  let a := graphBlendedRotationAxis G φ X Y t (fun d ↦ ofLp (x d : Vec3)) v
  rw [roundGraphAmbientTube, toLp_ofLp, sphereAxisAmbient_eq_graphAxisRotation a 1 x d]
  exact sphereAxisAmbient_eq_graphAxisRotation Height t (graphAxisRotation a 1 x) d

theorem contDiff_roundGraphAmbientTube {n : ℕ∞ω} :
    ContDiff ℝ n (fun z : ℝ × (Raw × Raw) ↦ roundGraphAmbientTube G φ X Y z.1 z.2.1 z.2.2) := by
  apply contDiff_pi.2
  intro d
  let Q := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have hv : ContDiff ℝ n (fun z : ℝ × (Raw × Raw) ↦
      graphBlendedRotationAxis G φ X Y z.1 z.2.1 z.2.2 d) :=
    contDiffOn_univ.mp <| (contDiffOn_pi.1
      ((contDiff_graphBlendedRotationAxis G φ X Y).contDiffOn)) d
  have hx : ContDiff ℝ n (fun z : ℝ × (Raw × Raw) ↦ Q.symm (z.2.1 d)) :=
    Q.symm.contDiff.comp (by fun_prop)
  have hInner := contDiff_sphereAxisAmbient.comp ((hv.prodMk (contDiff_const (c := (1 : ℝ)))).prodMk hx)
  exact contDiff_sphereAxisAmbient.comp (((contDiff_const (c := Height d)).prodMk contDiff_fst).prodMk hInner)

set_option maxHeartbeats 2300000 in
/-- The true graph tube is smooth in time, the sphere point and the
physical direction coordinates. -/
theorem contMDiff_roundGraphRawTube :
    ContMDiff ((𝓘(ℝ)).prod ((Iₛ).prod 𝓘(ℝ, Raw))) Iₛ ∞
      (fun z : ℝ × (P × Raw) ↦ roundGraphRawTube G φ X Y z.1 z.2.1 z.2.2) := by
  let I' := (𝓘(ℝ)).prod ((Iₛ).prod 𝓘(ℝ, Raw))
  have ht : ContMDiff I' 𝓘(ℝ) ∞ (fun z : ℝ × (P × Raw) ↦ z.1) := contMDiff_fst
  have hx : ContMDiff I' Iₛ ∞ (fun z : ℝ × (P × Raw) ↦ z.2.1) :=
    contMDiff_fst.comp contMDiff_snd
  have hr : ContMDiff I' 𝓘(ℝ, Raw) ∞ (fun z : ℝ × (P × Raw) ↦ fun d ↦ ofLp (z.2.1 d : Vec3)) :=
    contMDiff_pi_module_iff.2 fun d ↦ contMDiff_unitSphere_raw.comp (contMDiff_apply.comp hx)
  have hv : ContMDiff I' 𝓘(ℝ, Raw) ∞ (fun z : ℝ × (P × Raw) ↦ z.2.2) :=
    contMDiff_snd.comp contMDiff_snd
  have hp : ContMDiff I' 𝓘(ℝ, Raw × Raw) ∞ (fun z : ℝ × (P × Raw) ↦
      ((fun d ↦ ofLp (z.2.1 d : Vec3)), z.2.2)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hr.prodMk hv
  have hq : ContMDiff I' 𝓘(ℝ, ℝ × (Raw × Raw)) ∞
      (fun z : ℝ × (P × Raw) ↦ (z.1, (fun d ↦ ofLp (z.2.1 d : Vec3)), z.2.2)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact ht.prodMk hp
  let f (z : ℝ × (P × Raw)) : D → Vec3 :=
    roundGraphAmbientTube G φ X Y z.1 (fun d ↦ ofLp (z.2.1 d : Vec3)) z.2.2
  have hf : ContMDiff I' 𝓘(ℝ, D → Vec3) ∞ f :=
    (contDiff_roundGraphAmbientTube G φ X Y).contMDiff.comp hq
  apply contMDiff_pi_iff.2
  intro d
  let g (z : ℝ × (P × Raw)) : Vec3 := f z d
  have hg : ContMDiff I' 𝓘(ℝ, Vec3) ∞ g :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Dart E ↦ Vec3) d).contDiff.contMDiff.comp hf
  have he (z : ℝ × (P × Raw)) :
      g z = (roundGraphRawTube G φ X Y z.1 z.2.1 z.2.2 d : Vec3) :=
    roundGraphAmbientTube_eq_rawTube G φ X Y z.1 z.2.1 z.2.2 d
  have hmem (z : ℝ × (P × Raw)) : g z ∈ Metric.sphere (0 : Vec3) 1 := by
    rw [he z]
    exact (roundGraphRawTube G φ X Y z.1 z.2.1 z.2.2 d).property
  have hcod : (fun z : ℝ × (P × Raw) ↦ roundGraphRawTube G φ X Y z.1 z.2.1 z.2.2 d) =
      Set.codRestrict g _ hmem := funext fun z ↦ Subtype.ext (he z).symm
  rw [hcod]
  let : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩
  exact hg.codRestrict_sphere hmem

/-- The zero direction recovers the central point in the original Hamiltonian frame. -/
theorem roundGraphRawTube_zero (t : ℝ) (x : P) :
    roundGraphRawTube G φ X Y t x 0 = chordFlow (roundGraphHeightPairData G φ X Y) 0 t x := by
  have hz : graphBlendedRotationAxis G φ X Y t (fun d ↦ ofLp (x d : Vec3)) 0 =
      (0 : Raw) := by
    simpa only [zero_smul] using graphBlendedRotationAxis_smul G φ X Y t
      (fun d ↦ ofLp (x d : Vec3)) (0 : Raw) 0
  have h₀ : graphAxisRotation (0 : Raw) 1 x = x := graphAxisRotation_zero_axis 1 x
  rw [roundGraphRawTube, hz, h₀, roundGraphHeight_chordFlow_eq_axisRotation]

/-- The derivative along each real line through the central direction is
the actual forward rotation of the physical tangent. -/
theorem hasDerivAt_roundGraphRawTube_direction_zero (t : ℝ) (x : P) (w : TangentSpace Iₛ x)
    (d : D) :
    HasDerivAt (fun s : ℝ ↦ ofLp (roundGraphRawTube G φ X Y t x
        (s • dartRawTangent x w) d : Vec3))
      ((exp (t • crossProductMatrix ℝ (Height d))) *ᵥ dartRawTangent x w d) 0 := by
  let a := graphBlendedRotationAxis G φ X Y t (fun i ↦ ofLp (x i : Vec3)) (dartRawTangent x w)
  let R := exp (t • crossProductMatrix ℝ (Height d))
  let A : R³ →L[ℝ] R³ := R.mulVecLin.toContinuousLinearMap
  have h := hasDerivAt_graphAxisRotation_coordinate_zero a x d
  have h' := A.hasFDerivAt.comp_hasDerivAt 0 h
  have he : (fun s : ℝ ↦ ofLp (roundGraphRawTube G φ X Y t x (s • dartRawTangent x w) d : Vec3)) =
      A ∘ (fun s : ℝ ↦ ofLp (graphAxisRotation a s x d : Vec3)) := by
    funext s
    rw [roundGraphRawTube, graphBlendedRotationAxis_smul, graphAxisRotation_smul_axis, one_mul,
      graphAxisRotation_coordinates]
    rfl
  rw [he]
  have hc : a d ⨯₃ ofLp (x d : Vec3) = dartRawTangent x w d :=
    graphBlendedRotationAxis_cross G φ X Y t x w d
  rw [hc] at h'
  change HasDerivAt (A ∘ fun s : ℝ ↦ ofLp (graphAxisRotation a s x d : Vec3))
    (A (dartRawTangent x w d)) 0
  exact h'

end JainFirst.Floer.V4
