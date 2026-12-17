module

public import JainFirst.Pairwise.MixedStageBoundaryRotation
public import JainFirst.Pairwise.MixedStageRoundData
public import JainFirst.Floer.V4.PairExistence.GraphBlendedAxes
public import JainFirst.Floer.V4.PairExistence.GraphAxisSmooth
import all JainFirst.Floer.V4.PairExistence.GraphAxisRotation
import all JainFirst.Floer.V4.PairExistence.GraphBlendedAxes
import all JainFirst.Floer.V4.PairExistence.TrineRotationAxisLift
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.HeightPairFlow
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.TiltedTorusRotations

import all JainFirst.Pairwise.MixedStageBoundaryRotation
import all JainFirst.Pairwise.MixedStageRoundData

/-!
# The actual nonlinear moving-frame fibre map for mixed stages

The vertex trine lift and the stage lift give the same physical tangent
in untwisted coordinates. In the upper frame the cross-product axis
transforms by the actual time-one rotation, so exponentiating preserves
both literal curved branes, and the smooth ambient formula retains the
actual Hamiltonian flow and its derivative.
-/

public noncomputable section

open Function Manifold Matrix NormedSpace Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 170000

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → R³)
local notation "σ" => sphereProductForm D
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex

omit [Fintype E] in
/-- The upper lift is the cross-product axis, which commutes with the exact
orientation-preserving height rotation. -/
theorem mixedStageBoundaryAxes_rotation (R : D → SO₃) (x v : Raw) :
    mixedStageBoundaryAxes (fun d ↦ (R d : M₃) *ᵥ x d) (fun d ↦ (R d : M₃) *ᵥ v d) =
      fun d ↦ (R d : M₃) *ᵥ mixedStageBoundaryAxes x v d := by
  funext d
  exact Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup (R d).property (x d) (v d)

/-- The two actual tangent lifts are interpolated in the straightened frame. -/
def mixedStageBlendedAxes (t : ℝ) (x v : Raw) : Raw :=
  (1 - t) • graphBraneRotationAxis G φ .vertex x v + t • mixedStageBoundaryAxes x v

omit [Fintype V] in
theorem contDiff_mixedStageBlendedAxes {n : ℕ∞ω} :
    ContDiff ℝ n (fun z : ℝ × (Raw × Raw) ↦ mixedStageBlendedAxes G φ z.1 z.2.1 z.2.2) := by
  have hUpper : ContDiff ℝ n (fun z : Raw × Raw ↦ mixedStageBoundaryAxes z.1 z.2) := by
    apply contDiff_pi.2
    intro d
    exact (contDiff_crossProduct (n := n)).fun_comp
      ((show ContDiff ℝ n (fun z : Raw × Raw ↦ z.1 d) by fun_prop).prodMk
        (show ContDiff ℝ n (fun z : Raw × Raw ↦ z.2 d) by fun_prop))
  have hLower : ContDiff ℝ n (fun z : ℝ × (Raw × Raw) ↦
      graphBraneRotationAxis G φ .vertex z.2.1 z.2.2) :=
    (contDiff_graphBraneRotationAxis (n := n) G φ .vertex).comp contDiff_snd
  exact ((contDiff_const.sub contDiff_fst).smul hLower).add
    (contDiff_fst.smul (hUpper.comp contDiff_snd))

omit [Fintype V] [Fintype E] in
theorem mixedStageBlendedAxes_smul (t : ℝ) (x v : Raw) (s : ℝ) :
    mixedStageBlendedAxes G φ t x (s • v) = s • mixedStageBlendedAxes G φ t x v := by
  have h : mixedStageBoundaryAxes x (s • v) = s • mixedStageBoundaryAxes x v := by
    funext d
    exact (crossProduct (x d)).map_smul s (v d)
  rw [mixedStageBlendedAxes, graphBraneRotationAxis_smul, h,
    mixedStageBlendedAxes, smul_add, smul_comm (1 - t) s, smul_comm t s]

omit [Fintype V] in
theorem mixedStageBlendedAxes_cross (t : ℝ) (x : P) (v : TangentSpace Iₛ x) (d : D) :
    mixedStageBlendedAxes G φ t (fun j ↦ ofLp (x j : Vec3)) (dartRawTangent x v) d ⨯₃
      ofLp (x d : Vec3) = dartRawTangent x v d := by
  have h : mixedStageBoundaryAxes (fun j ↦ ofLp (x j : Vec3)) (dartRawTangent x v) d
      ⨯₃ ofLp (x d : Vec3) = dartRawTangent x v d := by
    simpa only [sphereRotationAxis, zero_smul, add_zero, mixedStageBoundaryAxes] using
      sphereRotationAxis_cross (ofLp (x d : Vec3)) (dartRawTangent x v d) 0
        (unitSphere_dotProduct_self (x d)) (sphereRawTangent_dotProduct (x d) (v d))
  simp only [mixedStageBlendedAxes, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, graphBraneRotationAxis_cross,
    h, ← add_smul, sub_add_cancel, one_smul]

local notation "Height" v:max => (fun d ↦ ofLp (v d))

/-- The literal native Hamiltonian of the selected mixed datum is the stated
product of round rotations. -/
theorem mixedStage_chordFlow_eq_axisRotation (a : D → Vec3) (t : ℝ) :
    chordFlow (I := Iₛ) (M := P) (mixedStageRoundData a) 0 t = graphAxisRotation (Height a) t := by
  rw [chordFlow_eq_productRotation_of_height (mixedStageRoundData a) a (by rfl), sub_zero]
  simp only [graphAxisRotation, toLp_ofLp]

/-- The actual graph tube formula with arbitrary physical direction coordinates. -/
def mixedStageRawTube (a : D → Vec3) (t : ℝ) (x : P) (v : Raw) : P :=
  graphAxisRotation (Height a) t (graphAxisRotation
    (mixedStageBlendedAxes G φ t (fun d ↦ ofLp (x d : Vec3)) v) 1 x)

/-- The same formula in unrestricted ambient feature variables. -/
def mixedStageAmbientTube (a : D → Vec3) (t : ℝ) (x v : Raw) (d : D) : Vec3 :=
  sphereAxisAmbient ((Height a) d) t (sphereAxisAmbient
    (mixedStageBlendedAxes G φ t x v d) 1 (toLp 2 (x d)))

omit [Fintype V] in
theorem mixedStageAmbientTube_eq_rawTube (a : D → Vec3) (t : ℝ) (x : P) (v : Raw) (d : D) :
    mixedStageAmbientTube G φ a t (fun d ↦ ofLp (x d : Vec3)) v d =
      (mixedStageRawTube G φ a t x v d : Vec3) := by
  let axis := mixedStageBlendedAxes G φ t (fun d ↦ ofLp (x d : Vec3)) v
  rw [mixedStageAmbientTube, toLp_ofLp, sphereAxisAmbient_eq_graphAxisRotation axis 1 x d]
  exact sphereAxisAmbient_eq_graphAxisRotation (Height a) t (graphAxisRotation axis 1 x) d

omit [Fintype V] in
theorem contDiff_mixedStageAmbientTube (a : D → Vec3) {n : ℕ∞ω} :
    ContDiff ℝ n (fun z : ℝ × (Raw × Raw) ↦ mixedStageAmbientTube G φ a z.1 z.2.1 z.2.2) := by
  apply contDiff_pi.2
  intro d
  let Q := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have hv : ContDiff ℝ n (fun z : ℝ × (Raw × Raw) ↦
      mixedStageBlendedAxes G φ z.1 z.2.1 z.2.2 d) :=
    contDiffOn_univ.mp <| (contDiffOn_pi.1
      ((contDiff_mixedStageBlendedAxes G φ).contDiffOn)) d
  have hx : ContDiff ℝ n (fun z : ℝ × (Raw × Raw) ↦ Q.symm (z.2.1 d)) :=
    Q.symm.contDiff.comp (by fun_prop)
  have hInner := contDiff_sphereAxisAmbient.comp ((hv.prodMk (contDiff_const (c := (1 : ℝ)))).prodMk hx)
  exact contDiff_sphereAxisAmbient.comp (((contDiff_const (c := (Height a) d)).prodMk contDiff_fst).prodMk hInner)

set_option maxHeartbeats 2300000 in
omit [Fintype V] in
/-- The true graph tube is smooth in time, the sphere point and the
physical direction coordinates. -/
theorem contMDiff_mixedStageRawTube (a : D → Vec3) :
    ContMDiff ((𝓘(ℝ)).prod ((Iₛ).prod 𝓘(ℝ, Raw))) Iₛ ∞
      (fun z : ℝ × (P × Raw) ↦ mixedStageRawTube G φ a z.1 z.2.1 z.2.2) := by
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
    mixedStageAmbientTube G φ a z.1 (fun d ↦ ofLp (z.2.1 d : Vec3)) z.2.2
  have hf : ContMDiff I' 𝓘(ℝ, D → Vec3) ∞ f :=
    (contDiff_mixedStageAmbientTube G φ a).contMDiff.comp hq
  apply contMDiff_pi_iff.2
  intro d
  let g (z : ℝ × (P × Raw)) : Vec3 := f z d
  have hg : ContMDiff I' 𝓘(ℝ, Vec3) ∞ g :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Dart E ↦ Vec3) d).contDiff.contMDiff.comp hf
  have he (z : ℝ × (P × Raw)) :
      g z = (mixedStageRawTube G φ a z.1 z.2.1 z.2.2 d : Vec3) :=
    mixedStageAmbientTube_eq_rawTube G φ a z.1 z.2.1 z.2.2 d
  have hmem (z : ℝ × (P × Raw)) : g z ∈ Metric.sphere (0 : Vec3) 1 := by
    rw [he z]
    exact (mixedStageRawTube G φ a z.1 z.2.1 z.2.2 d).property
  have hcod : (fun z : ℝ × (P × Raw) ↦ mixedStageRawTube G φ a z.1 z.2.1 z.2.2 d) =
      Set.codRestrict g _ hmem := funext fun z ↦ Subtype.ext (he z).symm
  rw [hcod]
  let : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩
  exact hg.codRestrict_sphere hmem

omit [Fintype V] in
/-- The zero direction recovers the central point in the original Hamiltonian frame. -/
theorem mixedStageRawTube_zero (a : D → Vec3) (t : ℝ) (x : P) :
    mixedStageRawTube G φ a t x 0 = chordFlow (I := Iₛ) (M := P) (mixedStageRoundData a) 0 t x := by
  have hz : mixedStageBlendedAxes G φ t (fun d ↦ ofLp (x d : Vec3)) 0 =
      (0 : Raw) := by
    simpa only [zero_smul] using mixedStageBlendedAxes_smul G φ t
      (fun d ↦ ofLp (x d : Vec3)) (0 : Raw) 0
  have h₀ : graphAxisRotation (0 : Raw) 1 x = x := graphAxisRotation_zero_axis 1 x
  rw [mixedStageRawTube, hz, h₀, mixedStage_chordFlow_eq_axisRotation]

omit [Fintype V] in
/-- The derivative along each real line through the central direction is
the actual forward rotation of the physical tangent. -/
theorem hasDerivAt_mixedStageRawTube_direction_zero (a : D → Vec3) (t : ℝ) (x : P) (w : TangentSpace Iₛ x)
    (d : D) :
    HasDerivAt (fun s : ℝ ↦ ofLp (mixedStageRawTube G φ a t x
        (s • dartRawTangent x w) d : Vec3))
      ((exp (t • crossProductMatrix ℝ ((Height a) d))) *ᵥ dartRawTangent x w d) 0 := by
  let axis := mixedStageBlendedAxes G φ t (fun i ↦ ofLp (x i : Vec3)) (dartRawTangent x w)
  let R := exp (t • crossProductMatrix ℝ ((Height a) d))
  let A : R³ →L[ℝ] R³ := R.mulVecLin.toContinuousLinearMap
  have h := hasDerivAt_graphAxisRotation_coordinate_zero axis x d
  have h' := A.hasFDerivAt.comp_hasDerivAt 0 h
  have he : (fun s : ℝ ↦ ofLp (mixedStageRawTube G φ a t x (s • dartRawTangent x w) d : Vec3)) =
      A ∘ (fun s : ℝ ↦ ofLp (graphAxisRotation axis s x d : Vec3)) := by
    funext s
    rw [mixedStageRawTube, mixedStageBlendedAxes_smul, graphAxisRotation_smul_axis, one_mul,
      graphAxisRotation_coordinates]
    rfl
  rw [he]
  have hc : axis d ⨯₃ ofLp (x d : Vec3) = dartRawTangent x w d :=
    mixedStageBlendedAxes_cross G φ t x w d
  rw [hc] at h'
  change HasDerivAt (A ∘ fun s : ℝ ↦ ofLp (graphAxisRotation axis s x d : Vec3))
    (A (dartRawTangent x w d)) 0
  exact h'

/-- The lower endpoint stays in the exact graph vertex support. -/
theorem mixedStageRawTube_lower (a : D → Vec3) (x : P) (v : TangentSpace Iₛ x)
    (hx : x ∈ G.vertexConstraint) (hv : (B₀).TangentAt x v) :
    mixedStageRawTube G φ a 0 x (dartRawTangent x v) ∈ G.vertexConstraint := by
  have hz : ∀ y : P, graphAxisRotation (Height a) 0 y = y := by
    intro y
    rw [← mixedStage_chordFlow_eq_axisRotation]
    exact chordFlow_self (mixedStageRoundData a) 0 y
  rw [mixedStageRawTube, hz]
  simp only [mixedStageBlendedAxes, sub_zero, one_smul, zero_smul, add_zero]
  exact graphAxisRotation_mem_graphLabels G φ .vertex _
    (graphBraneRotationAxis_compatible_of_tangentAt G φ .vertex x v hv) 1 x hx

omit [Fintype V] in
/-- The upper endpoint uses the real time-one height rotation and stays on
its actual intermediate stage, for every tangent of that upper brane. -/
theorem mixedStageRawTube_upper [DecidableEq E] (a : D → Vec3) (stage : Finset E) (x : P)
    (v : TangentSpace Iₛ x)
    (hv : (nativeStageBrane stage).TangentAt (graphAxisRotation (Height a) 1 x)
      (mfderiv Iₛ Iₛ (graphAxisRotation (Height a) 1) x v)) :
    mixedStageRawTube G φ a 1 x (dartRawTangent x v) ∈ edgeStage stage := by
  let R (d : D) : SO₃ := sphereHeightRotation (a d) 1
  let y := TiltedTorus.productRotation R x
  let w := mfderiv Iₛ Iₛ (TiltedTorus.productRotation R) x v
  have hR : graphAxisRotation (Height a) 1 = TiltedTorus.productRotation R := by
    simp only [graphAxisRotation, toLp_ofLp, R]
  have hv' : (nativeStageBrane stage).TangentAt y w := by
    change (nativeStageBrane stage).TangentAt (TiltedTorus.productRotation R x)
      (mfderiv Iₛ Iₛ (TiltedTorus.productRotation R) x v)
    rw [← hR]
    exact hv
  have hx (d : D) : (R d : M₃) *ᵥ ofLp (x d : Vec3) = ofLp (y d : Vec3) :=
    (TiltedTorus.sphereRotation_coordinates (R d) (x d)).symm
  have hV (d : D) : (R d : M₃) *ᵥ dartRawTangent x v d = dartRawTangent y w d :=
    (dartRawTangent_productRotation R x v d).symm
  rw [mixedStageRawTube, hR]
  simp only [mixedStageBlendedAxes, sub_self, zero_smul, one_smul, zero_add]
  rw [graphAxisRotation_equivariant, ← mixedStageBoundaryAxes_rotation, funext hx, funext hV]
  exact mixedStageBoundaryAxes_tangentAt stage y w hv' 1

end JainFirst.Pairwise
