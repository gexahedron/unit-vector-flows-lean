module

public import JainFirst.Floer.V4.PairExistence.GraphBraneRotationLift
public import JainFirst.Floer.V4.PairExistence.GraphAxisConjugation
public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.PairExistence
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.Floer.V4.PairExistence.GraphAxisRotation
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.TiltedTorusRotations

/-!
# A simultaneous rotation lift for both boundaries of the selected graph pair

The lower lift and the conjugated upper lift produce the same tangent
velocity in the straightened frame. Their transverse interpolation
therefore exponentiates to a fibre map with both exact brane boundaries.
-/

public noncomputable section

open Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → R³)
local notation "B" X => NativeInterface.V2.graphBranes G φ (V2.decoration X)
local notation "L" X => V2.decoratedLabels G X

/-- Physical coordinates of a native product tangent transform by the
actual product rotation matrices. -/
theorem dartRawTangent_productRotation (R : D → SO₃) (x : P) (v : TangentSpace Iₛ x) (d : D) :
    dartRawTangent (TiltedTorus.productRotation R x)
      (mfderiv Iₛ Iₛ (TiltedTorus.productRotation R) x v) d =
        (R d : M₃) *ᵥ dartRawTangent x v d := by
  change sphereRawTangent (TiltedTorus.sphereRotation (R d) (x d))
    (mfderiv Iₛ Iₛ (TiltedTorus.productRotation R) x v d) = _
  rw [TiltedTorus.mfderiv_productRotation]
  exact sphereRawTangent_sphereRotation (R d) (x d) (v d)

theorem graphBraneRotationAxis_compatible_of_tangentAt (X : V2.Label)
    (x : P) (v : TangentSpace Iₛ x) (hv : (graphBranes G φ X).TangentAt x v) :
    GraphAxisCompatible G φ X (graphBraneRotationAxis G φ X
      (fun d ↦ ofLp (x d : Vec3)) (dartRawTangent x v)) := by
  obtain ⟨a, rfl, hv⟩ := hv
  change v ∈ ((graphBranes G φ X).tangent a).map
    (LinearMap.id (R := ℝ) (M := D → EuclideanSpace ℝ (Fin 2))) at hv
  rw [Submodule.map_id] at hv
  obtain ⟨w, rfl⟩ := hv
  cases X
  · exact graphBraneRotationAxis_compatible G φ .vertex a w
  · exact graphBraneRotationAxis_compatible G φ .edge a w
  · exact graphBraneRotationAxis_compatible G φ .torus a w

/-- The selected time-one height rotation at the upper boundary. -/
def graphHeightUpperRotation (X Y : Option V2.Label) : D → SO₃ :=
  fun d ↦ sphereHeightRotation (roundGraphHeightAxes G φ X Y d) 1

theorem roundGraphHeight_chordFlow_eq_axisRotation (X Y : Option V2.Label) (t : ℝ) :
    chordFlow (roundGraphHeightPairData G φ X Y) 0 t =
      graphAxisRotation (fun d ↦ ofLp (roundGraphHeightAxes G φ X Y d)) t := by
  rw [chordFlow_eq_productRotation_of_height _ _
      (roundGraphHeightPairData_vectorField G φ X Y), sub_zero]
  simp only [graphAxisRotation, toLp_ofLp]

theorem roundGraphHeight_timeOne_eq_productRotation (X Y : Option V2.Label) :
    chordFlow (roundGraphHeightPairData G φ X Y) 0 1 =
      TiltedTorus.productRotation (graphHeightUpperRotation G φ X Y) := by
  rw [chordFlow_eq_productRotation_of_height _ _
      (roundGraphHeightPairData_vectorField G φ X Y), sub_zero]
  rfl

/-- The exact ambient pullback of the upper lift by the fixed time-one
rotation. -/
def graphUpperRotationAxis (X Y : Option V2.Label) (x v : Raw) : Raw :=
  let R := graphHeightUpperRotation G φ X Y
  let a := graphBraneRotationAxis G φ (V2.decoration Y)
    (fun d ↦ (R d : M₃) *ᵥ x d) (fun d ↦ (R d : M₃) *ᵥ v d)
  fun d ↦ ((R d)⁻¹ : SO₃).val *ᵥ a d

/-- Interpolation of the two support-preserving lifts in straightened coordinates. -/
def graphBlendedRotationAxis (X Y : Option V2.Label) (t : ℝ) (x v : Raw) : Raw :=
  (1 - t) • graphBraneRotationAxis G φ (V2.decoration X) x v +
    t • graphUpperRotationAxis G φ X Y x v

theorem contDiff_graphBlendedRotationAxis (X Y : Option V2.Label) {n : ℕ∞ω} :
    ContDiff ℝ n (fun z : ℝ × (Raw × Raw) ↦ graphBlendedRotationAxis G φ X Y z.1 z.2.1 z.2.2) := by
  let R := graphHeightUpperRotation G φ X Y
  let U (d : D) : R³ →L[ℝ] R³ := (R d : M₃).mulVecLin.toContinuousLinearMap
  let W (d : D) : R³ →L[ℝ] R³ := ((R d)⁻¹ : SO₃).val.mulVecLin.toContinuousLinearMap
  have hU : ContDiff ℝ n (fun v : Raw ↦ fun d ↦ U d (v d)) :=
    contDiff_pi.2 fun d ↦ (U d).contDiff.comp (by fun_prop)
  have hL : ContDiff ℝ n (fun v : Raw ↦ fun d ↦ W d (v d)) :=
    contDiff_pi.2 fun d ↦ (W d).contDiff.comp (by fun_prop)
  have hUpper : ContDiff ℝ n (fun z : Raw × Raw ↦ graphUpperRotationAxis G φ X Y z.1 z.2) :=
    hL.comp ((contDiff_graphBraneRotationAxis G φ (V2.decoration Y)).comp
      ((hU.comp contDiff_fst).prodMk (hU.comp contDiff_snd)))
  have hLower : ContDiff ℝ n (fun z : ℝ × (Raw × Raw) ↦
      graphBraneRotationAxis G φ (V2.decoration X) z.2.1 z.2.2) :=
    (contDiff_graphBraneRotationAxis (n := n) G φ (V2.decoration X)).comp contDiff_snd
  exact ((contDiff_const.sub contDiff_fst).smul hLower).add
    (contDiff_fst.smul (hUpper.comp contDiff_snd))

theorem graphUpperRotationAxis_smul (X Y : Option V2.Label) (x v : Raw) (s : ℝ) :
    graphUpperRotationAxis G φ X Y x (s • v) = s • graphUpperRotationAxis G φ X Y x v := by
  let R := graphHeightUpperRotation G φ X Y
  have he : (fun d ↦ (R d : M₃) *ᵥ (s • v) d) = s • (fun d ↦ (R d : M₃) *ᵥ v d) := by
    funext d
    exact (R d : M₃).mulVecLin.map_smul s (v d)
  dsimp only [graphUpperRotationAxis]
  rw [he, graphBraneRotationAxis_smul]
  funext d
  exact (((R d)⁻¹ : SO₃).val).mulVecLin.map_smul s _

theorem graphBlendedRotationAxis_smul (X Y : Option V2.Label) (t : ℝ) (x v : Raw) (s : ℝ) :
    graphBlendedRotationAxis G φ X Y t x (s • v) = s • graphBlendedRotationAxis G φ X Y t x v := by
  rw [graphBlendedRotationAxis, graphBraneRotationAxis_smul, graphUpperRotationAxis_smul,
    graphBlendedRotationAxis, smul_add, smul_comm (1 - t) s, smul_comm t s]

theorem graphUpperRotationAxis_cross (X Y : Option V2.Label)
    (x : P) (v : TangentSpace Iₛ x) (d : D) :
    graphUpperRotationAxis G φ X Y (fun j ↦ ofLp (x j : Vec3)) (dartRawTangent x v) d ⨯₃
      ofLp (x d : Vec3) = dartRawTangent x v d := by
  let R := graphHeightUpperRotation G φ X Y
  let y := TiltedTorus.productRotation R x
  let w := mfderiv Iₛ Iₛ (TiltedTorus.productRotation R) x v
  let a := graphBraneRotationAxis G φ (V2.decoration Y)
    (fun j ↦ ofLp (y j : Vec3)) (dartRawTangent y w)
  have hx (j : D) : (R j : M₃) *ᵥ ofLp (x j : Vec3) = ofLp (y j : Vec3) :=
    (TiltedTorus.sphereRotation_coordinates (R j) (x j)).symm
  have hv (j : D) : (R j : M₃) *ᵥ dartRawTangent x v j = dartRawTangent y w j :=
    (dartRawTangent_productRotation R x v j).symm
  have hAxis : graphUpperRotationAxis G φ X Y (fun j ↦ ofLp (x j : Vec3))
      (dartRawTangent x v) d = ((R d)⁻¹ : SO₃).val *ᵥ a d := by
    unfold graphUpperRotationAxis
    rw [funext hx, funext hv]
  let M : M₃ := (R d : M₃)
  have hM : M ∈ SO₃ := (R d).property
  have hinj : Injective (fun w : R³ ↦ M *ᵥ w) := by
    intro u w hw
    have h := congrArg (fun z ↦ ((R d)⁻¹ : SO₃).val *ᵥ z) hw
    have hInv (z : R³) : ((R d)⁻¹ : SO₃).val *ᵥ ((R d : M₃) *ᵥ z) = z := by
      simpa only [inv_inv] using graphRotation_mulVec_inv_mulVec (R d)⁻¹ z
    change ((R d)⁻¹ : SO₃).val *ᵥ ((R d : M₃) *ᵥ u) =
      ((R d)⁻¹ : SO₃).val *ᵥ ((R d : M₃) *ᵥ w) at h
    rwa [hInv, hInv] at h
  apply hinj
  rw [hAxis]
  change M *ᵥ ((((R d)⁻¹ : SO₃).val *ᵥ a d) ⨯₃ ofLp (x d : Vec3)) =
    M *ᵥ dartRawTangent x v d
  rw [← Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hM,
    show M *ᵥ ((R d)⁻¹ : SO₃).val *ᵥ a d = a d from
      graphRotation_mulVec_inv_mulVec (R d) (a d),
    show M *ᵥ ofLp (x d : Vec3) = ofLp (y d : Vec3) from hx d,
    show M *ᵥ dartRawTangent x v d = dartRawTangent y w d from hv d]
  exact graphBraneRotationAxis_cross G φ _ y w d

theorem graphBlendedRotationAxis_cross (X Y : Option V2.Label) (t : ℝ)
    (x : P) (v : TangentSpace Iₛ x) (d : D) :
    graphBlendedRotationAxis G φ X Y t (fun j ↦ ofLp (x j : Vec3)) (dartRawTangent x v) d ⨯₃
      ofLp (x d : Vec3) = dartRawTangent x v d := by
  simp only [graphBlendedRotationAxis, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, graphBraneRotationAxis_cross,
    graphUpperRotationAxis_cross, ← add_smul, sub_add_cancel, one_smul]

/-- The lower value of the simultaneous fibre map is on the literal first
graph support for each actual lower brane tangent. -/
theorem graphBlendedRotationAxis_lower (X Y : Option V2.Label)
    (x : P) (v : TangentSpace Iₛ x) (hx : x ∈ L X)
    (hv : (B X).TangentAt x v) :
    graphAxisRotation
      (graphBlendedRotationAxis G φ X Y 0 (fun d ↦ ofLp (x d : Vec3)) (dartRawTangent x v)) 1 x ∈
      L X := by
  simp only [graphBlendedRotationAxis, sub_zero, one_smul, zero_smul, add_zero]
  exact graphAxisRotation_mem_graphLabels G φ _ _
    (graphBraneRotationAxis_compatible_of_tangentAt G φ _ x v hv) 1 x hx

/-- The upper value of the simultaneous fibre map follows the actual
Hamiltonian time-one rotation into the literal second support. -/
theorem graphBlendedRotationAxis_upper (X Y : Option V2.Label)
    (x : P) (v : TangentSpace Iₛ x)
    (hx : TiltedTorus.productRotation (graphHeightUpperRotation G φ X Y) x ∈ L Y)
    (hv : (B Y).TangentAt
      (TiltedTorus.productRotation (graphHeightUpperRotation G φ X Y) x)
      (mfderiv Iₛ Iₛ (TiltedTorus.productRotation (graphHeightUpperRotation G φ X Y)) x v)) :
    TiltedTorus.productRotation (graphHeightUpperRotation G φ X Y)
      (graphAxisRotation
        (graphBlendedRotationAxis G φ X Y 1 (fun d ↦ ofLp (x d : Vec3)) (dartRawTangent x v)) 1 x) ∈
      L Y := by
  let R := graphHeightUpperRotation G φ X Y
  let y := TiltedTorus.productRotation R x
  let w := mfderiv Iₛ Iₛ (TiltedTorus.productRotation R) x v
  let a := graphBraneRotationAxis G φ (V2.decoration Y)
    (fun d ↦ ofLp (y d : Vec3)) (dartRawTangent y w)
  have hx' (d : D) : (R d : M₃) *ᵥ ofLp (x d : Vec3) = ofLp (y d : Vec3) :=
    (TiltedTorus.sphereRotation_coordinates (R d) (x d)).symm
  have hv' (d : D) : (R d : M₃) *ᵥ dartRawTangent x v d = dartRawTangent y w d :=
    (dartRawTangent_productRotation R x v d).symm
  simp only [graphBlendedRotationAxis, sub_self, zero_smul, one_smul, zero_add]
  rw [graphAxisRotation_equivariant]
  have he : (fun d ↦ (R d : M₃) *ᵥ graphUpperRotationAxis G φ X Y
      (fun j ↦ ofLp (x j : Vec3)) (dartRawTangent x v) d) = a := by
    funext d
    unfold graphUpperRotationAxis
    rw [funext hx', funext hv']
    exact graphRotation_mulVec_inv_mulVec (R d) (a d)
  rw [he]
  exact graphAxisRotation_mem_graphLabels G φ _ _
    (graphBraneRotationAxis_compatible_of_tangentAt G φ _ y w hv) 1 y hx

end JainFirst.Floer.V4
