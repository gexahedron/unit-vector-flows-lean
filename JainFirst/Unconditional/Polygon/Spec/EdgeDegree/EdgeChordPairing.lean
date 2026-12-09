module

public import JainFirst.Unconditional.Polygon.Spec.EdgeDegree.ProductOrientation
public import JainFirst.Unconditional.Polygon.Spec.EdgeDegree.RotationGram
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialHeightField
public import JainFirst.Floer.V4.Cards.Generators2Branes
public import JainFirst.TiltedTorusRotations
public import JainFirst.Native.StripAnalysis.StripSymplecticBoundaryDeterminant
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-!
# The ordered pairing of an antidiagonal chord of a product of rotations

Node `antidiagonal-morse` (manuscript `paper/v2_simplified_main/torus_generation_route.tex`,
revision 6, §4.3, Lemma `lem:edge`: *the local graph-of-a-Hessian index computation gives their
Morse parities, both even*), on the selected height model.

The time-one map of the selected height Hamiltonian is a product of rotations `R_d`, its inverse
the product of the rotations `S_d = R_d⁻¹`. For a chord of the antidiagonal brane
`ι = edgeBraneParam` from the lower parameter `a` to the upper parameter `b`, the geometric degree
pairs `dι_a` (in a positive basis at `a`) with `d(Φ₁₀ ∘ ι)_b` (in a positive basis at `b`).

* `b = Ψ a`, where `Ψ` rotates the sphere of each edge `e` by `R_{(e,0)}`; `Ψ` preserves the
  product orientation (`ProductOrientation.lean`), so the change of positive bases has positive
  determinant;
* `Φ₁₀ ∘ ι ∘ Ψ` reads in ambient coordinates as `y ↦ (y, -Q_e y)` on the edge `e`, with
  `Q_e = R_{(e,1)}⁻¹ R_{(e,0)}` fixing `a_e` (the chord condition), so the pairing in the basis at
  `a` is the Gram matrix of `Σ_e β_e`, `β_e(x, y) = a_e ⬝ (x × (y - Q_e y))`, the linearized return
  map paired with the brane (`RotationGram.lean`): its determinant is `≥ 0`.

Main result: `edgeChordPairing_det_nonneg`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Module Set Matrix WithLp
open scoped ContDiff Manifold Topology InnerProductSpace

namespace JainFirst.Unconditional.Polygon.EdgeDegree

open TauCeti JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "rot" => TorusLune.rotationLinear

local instance : Fact (finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩

/-! ### Rotations as linear isometries -/

theorem ofLp_rotationLinear (g : SO₃) (v : Vec3) :
    ofLp (rot g v) = (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ofLp v := by
  simp only [TorusLune.rotationLinear]
  simp

theorem rotationLinear_mul (g h : SO₃) (v : Vec3) : rot (g * h) v = rot g (rot h v) := by
  apply ofLp_injective (p := 2)
  rw [ofLp_rotationLinear, ofLp_rotationLinear, ofLp_rotationLinear, Matrix.mulVec_mulVec]
  rfl

theorem rotationLinear_one (v : Vec3) : rot 1 v = v := by
  apply ofLp_injective (p := 2)
  rw [ofLp_rotationLinear]
  simp

/-! ### Ambient readings -/

variable {E : Type} [Fintype E]

local notation "D" => Dart E
local notation "Iₑ" => sphereProductModel E
local notation "Iₛ" => sphereProductModel (Dart E)

omit [Fintype E] in
theorem coe_edgeBraneParam (z : E → UnitSphere) (d : D) :
    ((edgeBraneParam z d : UnitSphere) : Vec3) = if d.2 then -(z d.1 : Vec3) else (z d.1 : Vec3) := by
  unfold edgeBraneParam
  split_ifs <;> simp

/-- The product area form in ambient coordinates. -/
theorem sphereProductForm_eval₂_ambient (p : D → UnitSphere) (v w : TangentSpace Iₛ p) :
    (sphereProductForm D).eval₂ p v w =
      ∑ d, ofLp (p d : Vec3) ⬝ᵥ
        ofLp (mfderiv Iₛ 𝓘(ℝ, D → Vec3) (sphereProductInclusion D) p v d) ⨯₃
        ofLp (mfderiv Iₛ 𝓘(ℝ, D → Vec3) (sphereProductInclusion D) p w d) := by
  rw [sphereProductForm_eval]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [eval₂_sphereAreaForm, sphereProductInclusion_mfderiv_apply,
    sphereProductInclusion_mfderiv_apply]

/-- **Chain rule through a linear ambient model.** If a smooth map between sphere products reads,
after the inclusions, as a continuous linear map `L` of the ambient spaces, its differential reads
as `L` on ambient tangent vectors. -/
theorem mfderiv_inclusion_comp_of_linear {F : (E → UnitSphere) → D → UnitSphere}
    (hF : ContMDiff Iₑ Iₛ ∞ F) (L : (E → Vec3) →L[ℝ] (D → Vec3))
    (hL : sphereProductInclusion D ∘ F = L ∘ sphereProductInclusion E) (z : E → UnitSphere)
    (v : TangentSpace Iₑ z) :
    mfderiv Iₛ 𝓘(ℝ, D → Vec3) (sphereProductInclusion D) (F z) (mfderiv Iₑ Iₛ F z v) =
      L (mfderiv Iₑ 𝓘(ℝ, E → Vec3) (sphereProductInclusion E) z v) := by
  have h₁ := mfderiv_comp z ((sphereProductInclusion_contMDiff D).mdifferentiableAt (by simp))
    (hF.mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp z L.differentiableAt.mdifferentiableAt
    ((sphereProductInclusion_contMDiff E).mdifferentiableAt (by simp))
  rw [hL, h₂, mfderiv_eq_fderiv, L.fderiv] at h₁
  exact (congrArg (fun T ↦ T v) h₁).symm

/-! ### The rotations and their ambient models -/

/-- Independent rotations of the ambient factors. -/
def rotAmbient {ι : Type} [Fintype ι] (g : ι → SO₃) : (ι → Vec3) →L[ℝ] (ι → Vec3) :=
  ContinuousLinearMap.pi fun i ↦
    (rot (g i)).toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.proj i)

omit [Fintype E] in
theorem rotAmbient_apply {ι : Type} [Fintype ι] (g : ι → SO₃) (y : ι → Vec3) (i : ι) :
    rotAmbient g y i = rot (g i) (y i) := rfl

/-- The antidiagonal parametrization in ambient coordinates. -/
def lowerAmbient : (E → Vec3) →L[ℝ] (D → Vec3) :=
  ContinuousLinearMap.pi fun d ↦
    if d.2 then -ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ Vec3) d.1
    else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ Vec3) d.1

omit [Fintype E] in
theorem lowerAmbient_apply (y : E → Vec3) (d : D) :
    lowerAmbient y d = if d.2 then -y d.1 else y d.1 := by
  unfold lowerAmbient
  split_ifs <;> simp_all

theorem inclusion_comp_productRotation {ι : Type} [Fintype ι] (g : ι → SO₃) :
    sphereProductInclusion ι ∘ (TiltedTorus.productRotation g : (ι → UnitSphere) → ι → UnitSphere) =
      rotAmbient g ∘ sphereProductInclusion ι := by
  funext z i
  exact TorusLune.sphereRotation_val (g i) (z i)

omit [Fintype E] in
theorem inclusion_comp_edgeBraneParam :
    sphereProductInclusion D ∘ edgeBraneParam (E := E) = lowerAmbient ∘ sphereProductInclusion E := by
  funext z d
  change ((edgeBraneParam z d : UnitSphere) : Vec3) = lowerAmbient (sphereProductInclusion E z) d
  rw [coe_edgeBraneParam, lowerAmbient_apply]
  rfl

/-- The rotation of the sphere of each edge by the rotation of its tail dart. -/
def tailRotation (R : D → SO₃) : (E → UnitSphere) → E → UnitSphere :=
  fun z e ↦ TiltedTorus.sphereRotation (R (e, false)) (z e)

theorem contMDiff_tailRotation (R : D → SO₃) : ContMDiff Iₑ Iₑ ∞ (tailRotation R) :=
  contMDiff_pi_iff.2 fun e ↦ (TiltedTorus.sphereRotation (R (e, false))).contMDiff.comp
    contMDiff_apply

theorem inclusion_comp_tailRotation (R : D → SO₃) :
    sphereProductInclusion E ∘ tailRotation R =
      rotAmbient (fun e ↦ R (e, false)) ∘ sphereProductInclusion E := by
  funext z e
  exact TorusLune.sphereRotation_val (R (e, false)) (z e)

/-- The ambient model of `Φ₁₀ ∘ ι ∘ Ψ`. -/
def upperAmbient (R S : D → SO₃) : (E → Vec3) →L[ℝ] (D → Vec3) :=
  (rotAmbient S).comp (lowerAmbient.comp (rotAmbient fun e ↦ R (e, false)))

theorem inclusion_comp_upper (R S : D → SO₃) :
    sphereProductInclusion D ∘
        ((TiltedTorus.productRotation S : (D → UnitSphere) → D → UnitSphere) ∘
          edgeBraneParam (E := E) ∘ tailRotation R) =
      upperAmbient R S ∘ sphereProductInclusion E := by
  rw [← Function.comp_assoc, inclusion_comp_productRotation, Function.comp_assoc,
    ← Function.comp_assoc (sphereProductInclusion D), inclusion_comp_edgeBraneParam,
    Function.comp_assoc, inclusion_comp_tailRotation]
  rfl

/-! ### The edge blocks -/

/-- The relative rotation `Q_e = S_{(e,1)} R_{(e,0)}` of an edge. -/
def relativeRotation (R S : D → SO₃) (e : E) : Vec3 →ₗᵢ[ℝ] Vec3 :=
  (rot (S (e, true) * R (e, false))).toLinearIsometry

/-- The ambient tangent reading of the sphere at `p`. -/
abbrev sphereReading (p : UnitSphere) : EuclideanSpace ℝ (Fin 2) →L[ℝ] Vec3 :=
  mvfderiv (𝓡 2) ((↑) : UnitSphere → Vec3) p

theorem inner_sphereReading (p : UnitSphere) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪(p : Vec3), sphereReading p v⟫_ℝ = 0 := by
  have h : sphereReading p v ∈ (ℝ ∙ (p : Vec3))ᗮ := by
    rw [← range_mvfderiv_subtypeVal (n := 2) p]
    exact LinearMap.mem_range_self _ _
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h

/-- The bilinear block of the edge `e`: the rotation form read through the tangent plane. -/
def edgeBlock (R S : D → SO₃) (a : E → UnitSphere) (e : E) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w ↦ edgeRotationForm (a e : Vec3) (relativeRotation R S e)
      (sphereReading (a e) v) (sphereReading (a e) w))
    (fun v v' w ↦ by rw [map_add, edgeRotationForm_add_left])
    (fun c v w ↦ by rw [map_smul, edgeRotationForm_smul_left, smul_eq_mul])
    (fun v w w' ↦ by rw [map_add, edgeRotationForm_add_right])
    (fun c v w ↦ by rw [map_smul, edgeRotationForm_smul_right, smul_eq_mul])

omit [Fintype E] in
theorem edgeBlock_apply (R S : D → SO₃) (a : E → UnitSphere) (e : E)
    (v w : EuclideanSpace ℝ (Fin 2)) :
    edgeBlock R S a e v w = edgeRotationForm (a e : Vec3) (relativeRotation R S e)
      (sphereReading (a e) v) (sphereReading (a e) w) := rfl

omit [Fintype E] in
/-- Each edge block has nonnegative Gram determinant, once `Q_e` fixes `a_e`. -/
theorem edgeBlock_det_nonneg (R S : D → SO₃) (a : E → UnitSphere) (e : E)
    (hfix : relativeRotation R S e (a e : Vec3) = (a e : Vec3)) :
    0 ≤ (LinearMap.toMatrix₂ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (edgeBlock R S a e)).det := by
  rw [Matrix.det_fin_two]
  simp only [LinearMap.toMatrix₂_apply, edgeBlock_apply]
  exact edgeRotationForm_det_nonneg _ _ hfix _ _ (inner_sphereReading _ _)
    (inner_sphereReading _ _)

/-! ### The pairing of the brane with its transported copy -/

private theorem edge_sum_eq (a x y : Vec3) (Q : Vec3 →ₗᵢ[ℝ] Vec3) :
    ofLp (-a) ⬝ᵥ ofLp (-x) ⨯₃ ofLp (-(Q y)) + ofLp a ⬝ᵥ ofLp x ⨯₃ ofLp y =
      edgeRotationForm a Q x y := by
  rw [edgeRotationForm_eq]
  simp only [ofLp_neg, map_neg, LinearMap.neg_apply, neg_neg, neg_dotProduct]
  ring

/-- **The pairing in ambient coordinates.** If `Φ₁₀ = ∏ S_d` sends `ι(Ψ a)` back to `ι a` and
`S_d R_d = 1`, the ordered pairing of `dι_a v` with `d(Φ₁₀ ∘ ι)_{Ψ a} (dΨ_a w)` is the sum over the
edges of the rotation blocks. -/
theorem edgeChord_pairing_eq (R S : D → SO₃) (hSR : ∀ d, S d * R d = 1) (a : E → UnitSphere)
    (hpt : (TiltedTorus.productRotation S : (D → UnitSphere) → D → UnitSphere)
      (edgeBraneParam (tailRotation R a)) = edgeBraneParam a)
    (v w : TangentSpace Iₑ a) :
    (sphereProductForm D).eval₂ (edgeBraneParam a) (mfderiv Iₑ Iₛ edgeBraneParam a v)
      (mfderiv Iₑ Iₛ ((TiltedTorus.productRotation S : (D → UnitSphere) → D → UnitSphere) ∘
        edgeBraneParam) (tailRotation R a) (mfderiv Iₑ Iₑ (tailRotation R) a w)) =
      ∑ e, edgeBlock R S a e (v e) (w e) := by
  set Φ : (D → UnitSphere) → D → UnitSphere := ⇑(TiltedTorus.productRotation S) with hΦdef
  have hΦι : ContMDiff Iₑ Iₛ ∞ (Φ ∘ edgeBraneParam) :=
    (TiltedTorus.productRotation S).contMDiff.comp contMDiff_edgeBraneParam
  have hchain : mfderiv Iₑ Iₛ ((Φ ∘ edgeBraneParam) ∘ tailRotation R) a w =
      mfderiv Iₑ Iₛ (Φ ∘ edgeBraneParam) (tailRotation R a)
        (mfderiv Iₑ Iₑ (tailRotation R) a w) := by
    rw [mfderiv_comp a (hΦι.mdifferentiableAt (by simp))
      ((contMDiff_tailRotation R).mdifferentiableAt (by simp))]
    rfl
  have hU := mfderiv_inclusion_comp_of_linear (hΦι.comp (contMDiff_tailRotation R))
    (upperAmbient R S) (inclusion_comp_upper R S) a w
  have hL := mfderiv_inclusion_comp_of_linear contMDiff_edgeBraneParam lowerAmbient
    inclusion_comp_edgeBraneParam a v
  have hU' : mfderiv Iₛ 𝓘(ℝ, D → Vec3) (sphereProductInclusion D) (edgeBraneParam a)
      (mfderiv Iₑ Iₛ (Φ ∘ edgeBraneParam) (tailRotation R a)
        (mfderiv Iₑ Iₑ (tailRotation R) a w)) =
      upperAmbient R S (mfderiv Iₑ 𝓘(ℝ, E → Vec3) (sphereProductInclusion E) a w) := by
    rw [← hchain]
    have hp : ((Φ ∘ edgeBraneParam) ∘ tailRotation R) a = edgeBraneParam a := hpt
    rw [← hp]
    exact hU
  rw [sphereProductForm_eval₂_ambient, hL, hU', Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Fintype.sum_bool, edgeBlock_apply, ← edge_sum_eq]
  have hS0 : ∀ y : Vec3, rot (S (e, false)) (rot (R (e, false)) y) = y := fun y ↦ by
    rw [← rotationLinear_mul, hSR, rotationLinear_one]
  have hS1 : ∀ y : Vec3, rot (S (e, true)) (-rot (R (e, false)) y) =
      -relativeRotation R S e y := fun y ↦ by
    rw [map_neg, ← rotationLinear_mul]
    rfl
  simp only [upperAmbient, ContinuousLinearMap.comp_apply, rotAmbient_apply, lowerAmbient_apply,
    coe_edgeBraneParam, ↓reduceIte, Bool.false_eq_true, hS0, hS1,
    sphereProductInclusion_mfderiv_apply]
  rfl

theorem sphereRotation_one (p : UnitSphere) : TiltedTorus.sphereRotation 1 p = p := by
  apply Subtype.ext
  rw [TorusLune.sphereRotation_val, rotationLinear_one]

/-- **The chord condition on an edge.** If `∏ R_d` carries `ι a` to `ι b` and `S_d R_d = 1`, the
lower parameter `a_e` of every edge is a fixed point of the relative rotation
`Q_e = S_{(e,1)} R_{(e,0)}`: the chord start `(a_e, -a_e)` sits at one of the two fixed points of
`Q_e`, the critical points of the height function along its axis. -/
theorem relativeRotation_apply_lowerParam (R S : D → SO₃) (hSR : ∀ d, S d * R d = 1)
    (a b : E → UnitSphere)
    (hflow : (TiltedTorus.productRotation R : (D → UnitSphere) → D → UnitSphere)
      (edgeBraneParam a) = edgeBraneParam b) (e : E) :
    relativeRotation R S e (a e : Vec3) = (a e : Vec3) := by
  have hcoe : ∀ b' : Bool, ((TiltedTorus.productRotation R (edgeBraneParam a) (e, b') :
      UnitSphere) : Vec3) = ((edgeBraneParam b (e, b') : UnitSphere) : Vec3) := fun b' ↦ by
    rw [hflow]
  have h0 := hcoe false
  have h1 := hcoe true
  change ((TiltedTorus.sphereRotation (R (e, false)) (edgeBraneParam a (e, false)) :
    UnitSphere) : Vec3) = _ at h0
  change ((TiltedTorus.sphereRotation (R (e, true)) (edgeBraneParam a (e, true)) :
    UnitSphere) : Vec3) = _ at h1
  rw [TorusLune.sphereRotation_val, coe_edgeBraneParam, coe_edgeBraneParam] at h0 h1
  simp only [↓reduceIte, Bool.false_eq_true, map_neg, neg_inj] at h0 h1
  change rot (S (e, true) * R (e, false)) (a e : Vec3) = _
  rw [rotationLinear_mul, h0, ← h1, ← rotationLinear_mul, hSR, rotationLinear_one]

/-! ### The determinant -/

open JainFirst.Native.StripAnalysis in
/-- **The ordered pairing determinant of an antidiagonal chord of a product of rotations is
nonnegative.** Here `Φ₀₁ = ∏ R_d` carries `ι a` to `ι b`, `Φ₁₀ = ∏ S_d` with `S_d R_d = 1`,
`o` is an orientation of `E → S²` preserved by the tail rotation `Ψ`, and `β_a`, `β_b` are
positive bases at `a` and `b`. The matrix is the one of the geometric chord degree: the lower frame
`dι_a β_a`, the upper frame `d(Φ₁₀ ∘ ι)_b β_b`, both read at the chord start `x = ι a`. -/
theorem edgeChordPairing_det_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    (o : TauCeti.Manifold.Orientation Iₑ (E → UnitSphere) ι)
    (R S : D → SO₃) (hSR : ∀ d, S d * R d = 1)
    (ho : ∀ z, TauCeti.Manifold.Orientation.IsOrientationPreservingAt o o (tailRotation R) z)
    (a b : E → UnitSphere)
    (hflow : (TiltedTorus.productRotation R : (D → UnitSphere) → D → UnitSphere)
      (edgeBraneParam a) = edgeBraneParam b)
    (βa : Basis ι ℝ (TangentSpace Iₑ a)) (hβa : βa.orientation = o.orientationAt a)
    (βb : Basis ι ℝ (TangentSpace Iₑ b)) (hβb : βb.orientation = o.orientationAt b)
    (x : D → UnitSphere) (hx : edgeBraneParam a = x) :
    0 ≤ (symplecticBoundaryPairingMatrix
      ((sphereProductForm_isSymplectic D).isNondegenerate.symplecticFormAt x)
      ((tangentSpaceCast Iₛ (edgeBraneParam a) x).toLinearMap ∘ₗ
        (mfderiv Iₑ Iₛ edgeBraneParam a).toLinearMap ∘ₗ βa.equivFun.symm.toLinearMap)
      ((tangentSpaceCast Iₛ ((⇑(TiltedTorus.productRotation S) ∘ edgeBraneParam) b) x).toLinearMap ∘ₗ
        (mfderiv Iₑ Iₛ (⇑(TiltedTorus.productRotation S) ∘ edgeBraneParam) b).toLinearMap ∘ₗ
          βb.equivFun.symm.toLinearMap)).det := by
  classical
  subst hx
  have hcoe : ∀ e (b' : Bool), ((TiltedTorus.productRotation R (edgeBraneParam a) (e, b') :
      UnitSphere) : Vec3) = ((edgeBraneParam b (e, b') : UnitSphere) : Vec3) := fun e b' ↦ by
    rw [hflow]
  have hRa : ∀ e, TiltedTorus.sphereRotation (R (e, false)) (a e) = b e := fun e ↦ by
    apply Subtype.ext
    have h := hcoe e false
    change ((TiltedTorus.sphereRotation (R (e, false)) (edgeBraneParam a (e, false)) : UnitSphere) :
      Vec3) = _ at h
    simpa [edgeBraneParam] using h
  have hR1 : ∀ e, rot (R (e, true)) (a e : Vec3) = rot (R (e, false)) (a e : Vec3) := fun e ↦ by
    have h := hcoe e true
    change ((TiltedTorus.sphereRotation (R (e, true)) (edgeBraneParam a (e, true)) : UnitSphere) :
      Vec3) = _ at h
    rw [TorusLune.sphereRotation_val, coe_edgeBraneParam, coe_edgeBraneParam] at h
    simp only [↓reduceIte, map_neg, neg_inj] at h
    rw [h, ← hRa e, TorusLune.sphereRotation_val]
  have hb : tailRotation R a = b := funext hRa
  subst hb
  set Φ : (D → UnitSphere) → D → UnitSphere := ⇑(TiltedTorus.productRotation S) with hΦdef
  have hpt : Φ (edgeBraneParam (tailRotation R a)) = edgeBraneParam a := by
    rw [← hflow]
    funext d
    change TiltedTorus.sphereRotation (S d) (TiltedTorus.sphereRotation (R d) _) = _
    rw [← TorusLune.sphereRotation_mul, hSR, sphereRotation_one]
  have hfix : ∀ e, relativeRotation R S e (a e : Vec3) = (a e : Vec3) := fun e ↦ by
    change rot (S (e, true) * R (e, false)) (a e : Vec3) = _
    rw [rotationLinear_mul, ← hR1, ← rotationLinear_mul, hSR, rotationLinear_one]
  -- The change of positive bases.
  obtain ⟨e', he', hmap⟩ :=
    (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).mp (ho a)
  set γ : Basis ι ℝ (TangentSpace Iₑ (tailRotation R a)) := βa.map e'.toLinearEquiv with hγdef
  have hγ : γ.orientation = βb.orientation := by
    rw [hγdef, Basis.orientation_map, hβa, hmap, hβb]
  have hP : 0 < γ.det βb := (γ.orientation_eq_iff_det_pos βb).1 hγ
  -- The matrix identity.
  set Bs : (E → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (E → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ :=
    ∑ e, (edgeBlock R S a e).compl₁₂
      (LinearMap.proj (R := ℝ) (φ := fun _ : E ↦ EuclideanSpace ℝ (Fin 2)) e)
      (LinearMap.proj (R := ℝ) (φ := fun _ : E ↦ EuclideanSpace ℝ (Fin 2)) e) with hBsdef
  have hBs : ∀ v w, Bs v w = ∑ e, edgeBlock R S a e (v e) (w e) := by
    intro v w
    simp [Bs, LinearMap.sum_apply]
  set Ω := (sphereProductForm_isSymplectic D).isNondegenerate.symplecticFormAt (edgeBraneParam a)
  set Lo : TangentSpace Iₑ a →ₗ[ℝ] TangentSpace Iₛ (edgeBraneParam a) :=
    (tangentSpaceCast Iₛ (edgeBraneParam a) (edgeBraneParam a)).toLinearMap ∘ₗ
      (mfderiv Iₑ Iₛ edgeBraneParam a).toLinearMap
  set Up : TangentSpace Iₑ (tailRotation R a) →ₗ[ℝ] TangentSpace Iₛ (edgeBraneParam a) :=
    (tangentSpaceCast Iₛ ((Φ ∘ edgeBraneParam) (tailRotation R a))
        (edgeBraneParam a)).toLinearMap ∘ₗ
      (mfderiv Iₑ Iₛ (Φ ∘ edgeBraneParam) (tailRotation R a)).toLinearMap
  have hentry : ∀ i k, Ω (Lo (βa i)) (Up (γ k)) = LinearMap.toMatrix₂ βa βa Bs i k := by
    intro i k
    rw [LinearMap.toMatrix₂_apply]
    refine Eq.trans ?_ (hBs (βa i) (βa k)).symm
    rw [← edgeChord_pairing_eq R S hSR a hpt]
    show Ω (Lo (βa i)) (Up (γ k)) = _
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
    congr 1
    change (mfderiv Iₑ Iₛ (Φ ∘ edgeBraneParam) (tailRotation R a)) (e' (βa k)) = _
    rw [← ContinuousLinearEquiv.coe_coe e', he']
  have hM : symplecticBoundaryPairingMatrix Ω (Lo ∘ₗ βa.equivFun.symm.toLinearMap)
      (Up ∘ₗ βb.equivFun.symm.toLinearMap) = LinearMap.toMatrix₂ βa βa Bs * γ.toMatrix βb := by
    ext i j
    rw [Matrix.mul_apply]
    have hU : Up (βb j) = ∑ k, γ.toMatrix βb k j • Up (γ k) := by
      rw [← γ.sum_toMatrix_smul_self βb j, map_sum]
      simp only [map_smul]
    change Ω.toBilinForm (Lo (βa.equivFun.symm (Pi.single i 1)))
      (Up (βb.equivFun.symm (Pi.single j 1))) = _
    rw [Basis.equivFun_symm_single, Basis.equivFun_symm_single, hU, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.map_smul, smul_eq_mul, mul_comm]
    exact congrArg (· * _) (hentry i k)
  change 0 ≤ (symplecticBoundaryPairingMatrix Ω (Lo ∘ₗ βa.equivFun.symm.toLinearMap)
      (Up ∘ₗ βb.equivFun.symm.toLinearMap)).det
  rw [hM, Matrix.det_mul, ← Basis.det_apply]
  exact mul_nonneg (det_toMatrix₂_piSum_nonneg (edgeBlock R S a)
    (fun _ ↦ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
    (fun e ↦ edgeBlock_det_nonneg R S a e (hfix e)) βa) hP.le

end JainFirst.Unconditional.Polygon.EdgeDegree
