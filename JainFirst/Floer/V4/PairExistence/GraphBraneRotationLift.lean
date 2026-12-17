module

public import JainFirst.Floer.V4.PairExistence.SphereRawTransport
public import JainFirst.Floer.V4.PairExistence.GraphAxisRotation
public import JainFirst.Floer.V4.PairExistence.PairExistence
import all JainFirst.Floer.V4.PairExistence.GraphAxisRotation
import all JainFirst.Floer.V4.PairExistence.TrineRotationAxisLift
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.Floer.V4.PairExistence.PairExistence
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.Floer.V5.BraneParameters

/-!
# One smooth axis lift for each actual graph brane

The lift is polynomial in the ambient point and linear in the ambient
velocity. At a tangent of the literal regular-level, antidiagonal, or
equator parametrization, the lifted axis preserves the corresponding
brane when exponentiated.
-/

public noncomputable section

open Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold BigOperators

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local notation "R³" => (Fin 3 → ℝ)

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → R³)

/-- The smooth ambient rotation axis for the indicated brane. -/
def graphBraneRotationAxis (X : V2.Label) (x v : Raw) (d : D) : R³ :=
  match X with
  | .vertex =>
    let q := (vertexDartEquiv G φ).symm d
    trineRotationAxis (fun j ↦ x (φ q.1 j).val) (fun j ↦ v (φ q.1 j).val) q.2
  | .edge => sphereRotationAxis (x d) (v d) 0
  | .torus => sphereRotationAxis (x d) (v d) 0

omit [Fintype V] in
theorem contDiff_graphBraneRotationAxis (X : V2.Label) {n : ℕ∞ω} :
    ContDiff ℝ n (fun z : Raw × Raw ↦ graphBraneRotationAxis G φ X z.1 z.2) := by
  apply contDiff_pi.2
  intro d
  cases X
  · let q := (vertexDartEquiv G φ).symm d
    exact (contDiff_trineRotationAxis q.2).comp
      ((show ContDiff ℝ n (fun z : Raw × Raw ↦ fun j ↦ z.1 (φ q.1 j).val) by fun_prop).prodMk
        (show ContDiff ℝ n (fun z : Raw × Raw ↦ fun j ↦ z.2 (φ q.1 j).val) by fun_prop))
  · simpa only [graphBraneRotationAxis, sphereRotationAxis, zero_smul, add_zero] using
      (contDiff_crossProduct (n := n)).fun_comp
        ((show ContDiff ℝ n (fun z : Raw × Raw ↦ z.1 d) by fun_prop).prodMk
          (show ContDiff ℝ n (fun z : Raw × Raw ↦ z.2 d) by fun_prop))
  · simpa only [graphBraneRotationAxis, sphereRotationAxis, zero_smul, add_zero] using
      (contDiff_crossProduct (n := n)).fun_comp
        ((show ContDiff ℝ n (fun z : Raw × Raw ↦ z.1 d) by fun_prop).prodMk
          (show ContDiff ℝ n (fun z : Raw × Raw ↦ z.2 d) by fun_prop))

private theorem trineRotationAxis_smul (x v : Fin 3 → R³) (r : ℝ) (i : Fin 3) :
    trineRotationAxis x (r • v) i = r • trineRotationAxis x v i := by
  have hc (j : Fin 3) : x j ⨯₃ (r • v j) = r • (x j ⨯₃ v j) :=
    (crossProduct (x j)).map_smul r (v j)
  have hs : (∑ j, x j ⨯₃ (r • v) j) = r • ∑ j, x j ⨯₃ v j := by
    simp only [Pi.smul_apply, hc, Finset.smul_sum]
  have hr : trineAxisRadial x (r • v) i = r * trineAxisRadial x v i := by
    rw [trineAxisRadial, hs, dotProduct_smul, trineAxisRadial]
    ring
  rw [trineRotationAxis, sphereRotationAxis, Pi.smul_apply, hc, hr,
    trineRotationAxis, sphereRotationAxis, smul_add, smul_smul]

omit [Fintype V] [Fintype E] in
theorem graphBraneRotationAxis_smul (X : V2.Label) (x v : Raw) (r : ℝ) :
    graphBraneRotationAxis G φ X x (r • v) = r • graphBraneRotationAxis G φ X x v := by
  funext d
  cases X
  · simp only [graphBraneRotationAxis, Pi.smul_apply]
    exact trineRotationAxis_smul _ _ r _
  · simp only [graphBraneRotationAxis, sphereRotationAxis, Pi.smul_apply,
      zero_smul, add_zero, map_smul]
  · simp only [graphBraneRotationAxis, sphereRotationAxis, Pi.smul_apply,
      zero_smul, add_zero, map_smul]

omit [Fintype V] in
/-- The lift of any actual sphere-product tangent induces that same raw
velocity at its actual position, for each of the three correction rules. -/
theorem graphBraneRotationAxis_cross (X : V2.Label) (x : P) (v : TangentSpace Iₛ x) (d : D) :
    graphBraneRotationAxis G φ X (fun i ↦ ofLp (x i : Vec3)) (dartRawTangent x v) d
        ⨯₃ ofLp (x d : Vec3) = dartRawTangent x v d := by
  have hn (d : D) : ofLp (x d : Vec3) ⬝ᵥ ofLp (x d : Vec3) = 1 := unitSphere_dotProduct_self (x d)
  have ht (d : D) : dartRawTangent x v d ⬝ᵥ ofLp (x d : Vec3) = 0 :=
    sphereRawTangent_dotProduct (x d) (v d)
  cases X
  · obtain ⟨⟨j, i⟩, rfl⟩ := (vertexDartEquiv G φ).surjective d
    rw [graphBraneRotationAxis, Equiv.symm_apply_apply]
    apply sphereRotationAxis_cross _ _ _ (hn _) (ht _)
  · exact sphereRotationAxis_cross _ _ _ (hn _) (ht _)
  · exact sphereRotationAxis_cross _ _ _ (hn _) (ht _)

section Composition

variable {A B N : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace B]
  [TopologicalSpace N] [ChartedSpace B N] {I : ModelWithCorners ℝ A B}

/-- The physical tangent of the product derivative is the derivative of
the corresponding actual raw coordinate map. -/
theorem dartRawTangent_mfderiv (f : N → P) (p : N) (hf : MDifferentiableAt I Iₛ f p)
    (v : TangentSpace I p) (d : D) :
    dartRawTangent (f p) (mfderiv I Iₛ f p v) d =
      mvfderiv I (fun q ↦ ofLp (f q d : Vec3)) p v := by
  let π : P → UnitSphere := fun q ↦ q d
  have hπ : ContMDiff Iₛ (𝓡 2) ∞ π := contMDiff_apply
  have h := mfderiv_comp p (hπ.mdifferentiableAt (by simp)) hf
  change mfderiv I (𝓡 2) (π ∘ f) p =
    (mfderiv Iₛ (𝓡 2) (fun q : P ↦ q d) (f p)).comp (mfderiv I Iₛ f p) at h
  rw [TauCeti.mfderiv_apply] at h
  have he : mfderiv I (𝓡 2) (π ∘ f) p v = mfderiv I Iₛ f p v d :=
    DFunLike.congr_fun h v
  change sphereRawTangent (f p d) (mfderiv I Iₛ f p v d) = _
  rw [← he]
  exact sphereRawTangent_mfderiv _ p ((hπ.mdifferentiableAt (by simp)).comp p hf) v

end Composition

private theorem edgeBraneParam_velocity_neg (p : E → UnitSphere)
    (v : TangentSpace (sphereProductModel E) p) (e : E) :
    dartRawTangent (edgeBraneParam p)
      (mfderiv (sphereProductModel E) Iₛ edgeBraneParam p v) (e, true) =
    -dartRawTangent (edgeBraneParam p)
      (mfderiv (sphereProductModel E) Iₛ edgeBraneParam p v) (e, false) := by
  let I' := sphereProductModel E
  let f (d : D) (q : E → UnitSphere) := ofLp (edgeBraneParam q d : Vec3)
  let N : R³ →L[ℝ] R³ := -(ContinuousLinearMap.id ℝ R³)
  have hmono : ContMDiff I' Iₛ ∞ edgeBraneParam := contMDiff_edgeBraneParam
  have hfalse : ContMDiff I' 𝓘(ℝ, R³) ∞ (f (e, false)) :=
    contMDiff_unitSphere_raw.comp ((contMDiff_apply (i := (e, false))).comp hmono)
  have he : f (e, true) = N ∘ f (e, false) := by
    funext q
    change ofLp (-(q e : Vec3)) = -ofLp (q e : Vec3)
    rw [ofLp_neg]
  rw [dartRawTangent_mfderiv _ _ (hmono.mdifferentiableAt (by simp)),
    dartRawTangent_mfderiv _ _ (hmono.mdifferentiableAt (by simp))]
  change mvfderiv I' (f (e, true)) p v = -mvfderiv I' (f (e, false)) p v
  rw [he, mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
    mfderiv_comp p N.differentiableAt.mdifferentiableAt (hfalse.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

omit [Fintype E] in
private theorem torusBraneParam_coordinate_two (p : D → Circle) (d : D) :
    (torusBraneParam p d : Vec3) 2 = 0 :=
  (Set.ext_iff.mp range_equatorBraneParam _).mp ⟨p d, rfl⟩

private theorem torusBraneParam_velocity_coordinate_two (p : D → Circle)
    (v : TangentSpace (ModelWithCorners.pi (fun _ : D ↦ 𝓡 1)) p) (d : D) :
    dartRawTangent (torusBraneParam p)
      (mfderiv (ModelWithCorners.pi (fun _ : D ↦ 𝓡 1)) Iₛ torusBraneParam p v) d 2 = 0 := by
  let I' := ModelWithCorners.pi (fun _ : D ↦ 𝓡 1)
  let f (q : D → Circle) := ofLp (torusBraneParam q d : Vec3)
  let L : R³ →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have hmono : ContMDiff I' Iₛ ∞ torusBraneParam := contMDiff_torusBraneParam
  have hf : ContMDiff I' 𝓘(ℝ, R³) ∞ f :=
    contMDiff_unitSphere_raw.comp ((contMDiff_apply (i := d)).comp hmono)
  have he : L ∘ f = fun _ ↦ (0 : ℝ) := funext fun q ↦ torusBraneParam_coordinate_two q d
  have hd := mfderiv_comp p L.differentiableAt.mdifferentiableAt (hf.mdifferentiableAt (by simp))
  rw [he, mfderiv_const, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hd
  rw [dartRawTangent_mfderiv _ _ (hmono.mdifferentiableAt (by simp)), mvfderiv_apply_eq_mfderiv_apply]
  exact (DFunLike.congr_fun hd v).symm

/-- For a tangent of one of the original decorated brane parametrizations,
the lifted axes lie in its exact support-preserving subgroups. -/
theorem graphBraneRotationAxis_compatible (X : V2.Label) (p : V5.braneSpace V E X)
    (v : TangentSpace (V5.braneModel V E X) p) :
    let x := decoratedBraneParam G φ X p
    let w := mfderiv (V5.braneModel V E X) Iₛ (decoratedBraneParam G φ X) p v
    GraphAxisCompatible G φ X
      (graphBraneRotationAxis G φ X (fun d ↦ ofLp (x d : Vec3)) (dartRawTangent x w)) := by
  cases X <;> dsimp only [decoratedBraneParam, GraphAxisCompatible]
  · obtain ⟨a, h⟩ := trineRotationAxis_on_vertexBraneParam G φ p v
    intro j i
    have hgroup (i : Fin 3) : (vertexDartEquiv G φ).symm (φ j i).val = (j, i) := by
      rw [← vertexDartEquiv_apply, Equiv.symm_apply_apply]
    let x := vertexBraneParam G φ p
    let w := mfderiv (ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))) Iₛ
      (vertexBraneParam G φ) p v
    have hconst (k : Fin 3) :
        graphBraneRotationAxis G φ .vertex (fun d ↦ ofLp (x d : Vec3))
          (dartRawTangent x w) (φ j k).val = a j := by
      unfold graphBraneRotationAxis
      rw [hgroup k]
      exact h j k
    exact (hconst i).trans (hconst 0).symm
  · intro e
    have hx : ofLp (edgeBraneParam p (e, true) : Vec3) =
        -ofLp (edgeBraneParam p (e, false) : Vec3) := by
      change ofLp (-(p e : Vec3)) = -ofLp (p e : Vec3)
      rw [ofLp_neg]
    simp only [graphBraneRotationAxis, sphereRotationAxis,
      zero_smul, add_zero, hx, edgeBraneParam_velocity_neg]
    simp
  · intro d
    have hx := torusBraneParam_coordinate_two p d
    have hv := torusBraneParam_velocity_coordinate_two p v d
    simp only [graphBraneRotationAxis, sphereRotationAxis, zero_smul, add_zero]
    constructor
    · change _ * (dartRawTangent _ _ d) 2 - ofLp (torusBraneParam p d : Vec3) 2 * _ = 0
      rw [hv, hx, mul_zero, zero_mul, sub_zero]
    · change ofLp (torusBraneParam p d : Vec3) 2 * _ - _ * (dartRawTangent _ _ d) 2 = 0
      rw [hv, hx, mul_zero, zero_mul, sub_zero]

end JainFirst.Floer.V4
