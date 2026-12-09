module

public import JainFirst.Unconditional.Polygon.Torus.ConstantDartFrames
public import JainFirst.Unconditional.Polygon.Spec.SelectedPair
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import all JainFirst.TiltedTorusRotations
import all JainFirst.Floer.V4.PairExistence.GraphAxisRotation
import all JainFirst.Floer.V4.PairExistence.GraphCompatibleAxisSpan

/-!
# The angle and the modal gap of a constant dart (gate2-torus3, package G8)

* `exists_angle_of_pair`: in the plane `pᗮ ⊂ ℝ³`, if `e ≠ 0` and `f` satisfy `K e = f`, `K f = −e`
  for some linear `K`, every vector `g` of the plane is a multiple of `cos θ e − sin θ f` for some
  angle `θ` (`e, f` span the plane).
* `gap_le_of_test`: a coercive gap `gap² ∫‖v‖² ≤ ∫‖A v‖²` of the flat asymptotic operator
  `A v = J_t v'` with `J_t y = y'`, `J_t y' = −y` on `[0,1]` gives `gap ≤ |λ|` whenever the test loop
  `v(t) = cos(λt) y + sin(λt) y'` satisfies the boundary conditions (`A v = −λ v`).
* `exists_angle_constantDart`: for a constant dart, an angle `θ` with
  `cos θ (R₁ê₀)_d − sin θ (R₁f̂₀)_d ∥ e₃ × (R₁x₀)_d` (`R₁` the height rotation at time `1`), i.e. the
  literal upper tangent line in the frame `(ê₀, f̂₀ = Jᵃ ê₀)`.
* `gap_le_constantDart`: the coercive gap of the `EndSpectralRealization` of the input chord (clause
  (d) of `HeightWeightFacts` at `δ⋆`) is `≤ |πk + θ|` for every `k`: the test loop with
  `y = frame₀(ê₀)`, `y' = frame₀(J₀ ê₀)`, `λ = −(πk + θ)` satisfies the lower condition (`ê₀` is the
  `e₃`-axis velocity, tangent to the torus at `x₀`) and the upper one (`dφ₁` of the end value is a
  multiple of `e₃ × φ₁(x₀)_d`); `J_t` acts on it as `J₀(x₀)` since `dφ_t` is `J₀`-linear.
* `torusConstantDartFrames hX hY : TorusConstantDartFrames G φ X Y` (packages G5c + G8): assembled
  from `exists_constantAngledFrame` with `δ⋆ < gap ≤ |πk + θ|`.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff Manifold Topology Matrix.Norms.Operator Classical Matrix

namespace JainFirst.Unconditional.Polygon.Torus

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Point" => (ℝ × ℝ)
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩

/-! ### Plane geometry -/

/-- **The angle of a line in a plane with a complex pair.** -/
theorem exists_angle_of_pair {p e f g : Vec3} (hp : p ≠ 0) (he : e ∈ (ℝ ∙ p)ᗮ)
    (hf : f ∈ (ℝ ∙ p)ᗮ) (hg : g ∈ (ℝ ∙ p)ᗮ) (hg0 : g ≠ 0) (he0 : e ≠ 0)
    (K : Vec3 →ₗ[ℝ] Vec3) (hKe : K e = f) (hKf : K f = -e) :
    ∃ θ κ : ℝ, Real.cos θ • e - Real.sin θ • f = κ • g := by
  have hli : LinearIndependent ℝ ![e, f] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hK : s • f - t • e = 0 := by
      have h := congrArg K hst
      rw [map_add, map_smul, map_smul, hKe, hKf, map_zero, smul_neg] at h
      rw [sub_eq_add_neg]
      exact h
    have hsq : (s ^ 2 + t ^ 2) • e = 0 := by
      have e1 : s • (s • e + t • f) - t • (s • f - t • e) = (s ^ 2 + t ^ 2) • e := by
        simp only [smul_add, smul_sub, smul_smul]
        module
      rw [← e1, hst, hK, smul_zero, smul_zero, sub_zero]
    have hs2 : s ^ 2 + t ^ 2 = 0 := (smul_eq_zero.mp hsq).resolve_right he0
    constructor <;> nlinarith [sq_nonneg s, sq_nonneg t]
  have hle : Submodule.span ℝ (range ![e, f]) ≤ (ℝ ∙ p)ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact he
    · exact hf
  have hrank : Module.finrank ℝ (Submodule.span ℝ (range ![e, f])) =
      Module.finrank ℝ (ℝ ∙ p)ᗮ := by
    rw [finrank_span_eq_card hli, Submodule.finrank_orthogonal_span_singleton (n := 2) hp]
    simp
  have heq := Submodule.eq_of_le_of_finrank_eq hle hrank
  have hgs : g ∈ Submodule.span ℝ {e, f} := by
    have h : g ∈ Submodule.span ℝ (range ![e, f]) := heq ▸ hg
    rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union] at h
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hgs
  let z : ℂ := ⟨a, -b⟩
  have hz : z ≠ 0 := by
    intro h0
    have ha : a = 0 := congrArg Complex.re h0
    have hb : b = 0 := by
      have := congrArg Complex.im h0
      simp only [z, Complex.zero_im] at this
      linarith
    apply hg0
    rw [← hab, ha, hb, zero_smul, zero_smul, add_zero]
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  refine ⟨Complex.arg z, ‖z‖⁻¹, ?_⟩
  rw [Complex.cos_arg hz, Complex.sin_arg, ← hab]
  simp only [z]
  rw [smul_add, smul_smul, smul_smul, div_eq_mul_inv, div_eq_mul_inv]
  module

/-! ### The modal test -/

/-- **Coercive gap tested on a rotating loop.** -/
theorem gap_le_of_test {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Jt : ℝ → AlmostComplexStructure W} {F₀ F₁ : Submodule ℝ W} {gap : ℝ}
    (hgap : SpectralGapRealization (TauCeti.Floer.asymptoticOperator Jt (fun _ ↦ 0)) F₀ F₁ gap)
    (y y' : W) (hy : y ≠ 0) (hJy : ∀ t ∈ Icc (0 : ℝ) 1, Jt t y = y') (lam : ℝ) (h0 : y ∈ F₀)
    (h1 : Real.cos lam • y + Real.sin lam • y' ∈ F₁) : gap ≤ |lam| := by
  obtain ⟨hpos, hineq⟩ := hgap
  have hJy' : ∀ t ∈ Icc (0 : ℝ) 1, Jt t y' = -y := by
    intro t ht
    rw [← hJy t ht]
    exact (Jt t).apply_apply y
  let v : ℝ → W := fun t ↦ Real.cos (lam * t) • y + Real.sin (lam * t) • y'
  have hvd : ∀ t, HasDerivAt v (lam • (-(Real.sin (lam * t)) • y + Real.cos (lam * t) • y')) t := by
    intro t
    have hl : HasDerivAt (fun x : ℝ ↦ lam * x) lam t := by
      simpa using (hasDerivAt_id t).const_mul lam
    have hc := (Real.hasDerivAt_cos (lam * t)).comp t hl
    have hs := (Real.hasDerivAt_sin (lam * t)).comp t hl
    have h := (hc.smul_const y).add (hs.smul_const y')
    exact h.congr_deriv (by module)
  have hvc : Continuous v := by fun_prop
  have hvC : ContDiffOn ℝ 1 v (Icc 0 1) := by
    have : ContDiff ℝ 1 v := by fun_prop
    exact this.contDiffOn
  have hv0 : v 0 ∈ F₀ := by simpa [v] using h0
  have hv1 : v 1 ∈ F₁ := by simpa [v] using h1
  have hA : ∀ t ∈ Icc (0 : ℝ) 1,
      TauCeti.Floer.asymptoticOperator Jt (fun _ ↦ 0) v t = (-lam) • v t := by
    intro t ht
    rw [TauCeti.Floer.asymptoticOperator_def, (hvd t).deriv]
    have hz : ((fun _ : ℝ ↦ (0 : W →L[ℝ] W)) t) (v t) = 0 := rfl
    rw [hz, sub_zero]
    change (Jt t).toLinearMap (lam • (-(Real.sin (lam * t)) • y + Real.cos (lam * t) • y')) =
      (-lam) • (Real.cos (lam * t) • y + Real.sin (lam * t) • y')
    rw [map_smul, map_add, map_smul, map_smul, hJy t ht, hJy' t ht]
    module
  have hnz : ∀ t, v t ≠ 0 := by
    intro t h
    change Real.cos (lam * t) • y + Real.sin (lam * t) • y' = 0 at h
    have hK := congrArg (Jt 0).toLinearMap h
    rw [map_zero, map_add, map_smul, map_smul, hJy 0 ⟨le_rfl, zero_le_one⟩,
      hJy' 0 ⟨le_rfl, zero_le_one⟩] at hK
    have h1 := Real.cos_sq_add_sin_sq (lam * t)
    have hc : y = Real.cos (lam * t) • (Real.cos (lam * t) • y + Real.sin (lam * t) • y') -
        Real.sin (lam * t) • (Real.cos (lam * t) • y' + Real.sin (lam * t) • -y) := by
      calc y = (Real.cos (lam * t) ^ 2 + Real.sin (lam * t) ^ 2) • y := by rw [h1, one_smul]
        _ = _ := by module
    rw [h, hK, smul_zero, smul_zero, sub_zero] at hc
    exact hy hc
  have hint : ∫ t in Icc (0 : ℝ) 1, ‖TauCeti.Floer.asymptoticOperator Jt (fun _ ↦ 0) v t‖ ^ 2 =
      lam ^ 2 * ∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    rw [hA t ht, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]
  have hI : 0 < ∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact ((hvc.norm).pow 2).intervalIntegrable 0 1
    · intro t _
      exact pow_pos (norm_pos_iff.2 (hnz t)) 2
    · exact zero_lt_one
  have h := hineq v hvC hv0 hv1
  rw [hint] at h
  have hsq : gap ^ 2 ≤ lam ^ 2 := le_of_mul_le_mul_right h hI
  have := sq_le_sq.1 hsq
  rwa [abs_of_pos hpos] at this

/-! ### The constant dart at a chord of a height pair -/

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Ambient" => (D → Vec3)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "P" => (D → UnitSphere)
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The ambient derivative of a product rotation is the ambient rotation. -/
theorem inclusion_mfderiv_productRotation (g : D → SO₃) (x : P) (W : Fibre) :
    mfderiv Iₛ Iₐ (sphereProductInclusion D) (TiltedTorus.productRotation g x)
        (mfderiv Iₛ Iₛ (TiltedTorus.productRotation g) x W) =
      ambientRotation g (mfderiv Iₛ Iₐ (sphereProductInclusion D) x W) := by
  have hr := (TiltedTorus.productRotation g).mdifferentiable (by simp) x
  have hi : MDifferentiableAt Iₛ Iₐ (sphereProductInclusion D) (TiltedTorus.productRotation g x) :=
    (sphereProductInclusion_contMDiff D).mdifferentiableAt (by simp)
  have hi0 : MDifferentiableAt Iₛ Iₐ (sphereProductInclusion D) x :=
    (sphereProductInclusion_contMDiff D).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp x hi hr
  have h2 := mfderiv_comp x (ambientRotation g).mdifferentiableAt hi0
  have hfun : sphereProductInclusion D ∘ TiltedTorus.productRotation g =
      ambientRotation g ∘ sphereProductInclusion D :=
    funext (sphereProductInclusion_productRotation g)
  rw [hfun, h2, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h1
  exact (DFunLike.congr_fun h1 W).symm

theorem chordFlow_height_eq (X Y : Option V2.Label) (t : ℝ) :
    chordFlow (roundGraphHeightPairData G φ X Y) 0 t = TiltedTorus.productRotation
      (fun e ↦ sphereHeightRotation (roundGraphHeightAxes G φ X Y e) t) := by
  have h := chordFlow_eq_productRotation_of_height (roundGraphHeightPairData G φ X Y)
    (roundGraphHeightAxes G φ X Y) (roundGraphHeightPairData_vectorField G φ X Y) 0 t
  simpa only [sub_zero] using h

/-- The height flow is complex linear for `J₀`. -/
theorem heightFlow_J (X Y : Option V2.Label) (t : ℝ) (x : P) (w : Fibre) :
    (roundGraphHeightPairData G φ X Y).complexStructure.tangentEndomorphism
        (t, chordFlow (roundGraphHeightPairData G φ X Y) 0 t x)
        (mfderiv Iₛ Iₛ (chordFlow (roundGraphHeightPairData G φ X Y) 0 t) x w) =
      mfderiv Iₛ Iₛ (chordFlow (roundGraphHeightPairData G φ X Y) 0 t) x
        ((potentialProductStructure D).toEndomorphism x w) := by
  have h := roundGraphHeightPairData_pulledStructure G φ X Y t x w
  have h2 := congrArg (chordFlowTangentTransport (roundGraphHeightPairData G φ X Y)
    (sphereNondeg E) x t) h
  change chordFlowTangentTransport _ _ x t ((chordFlowTangentTransport _ _ x t).symm
    ((roundGraphHeightPairData G φ X Y).complexStructure.tangentEndomorphism
      (t, chordFlow (roundGraphHeightPairData G φ X Y) 0 t x)
      (chordFlowTangentTransport _ _ x t w))) = _ at h2
  rw [ContinuousLinearEquiv.apply_symm_apply, chordFlowTangentTransport_apply,
    chordFlowTangentTransport_apply] at h2
  exact h2

theorem axis_cross_ne_zero {q : UnitSphere} (hq : (q : Vec3) 2 = 0) :
    toLp 2 (axisE3 ⨯₃ ofLp (q : Vec3)) ≠ 0 := by
  intro h
  have h' := congrArg ofLp h
  rw [ofLp_toLp, WithLp.ofLp_zero] at h'
  have h0 := congrFun h' 0
  have h1 := congrFun h' 1
  simp [axisE3, cross_apply] at h0 h1
  have hv : (q : Vec3) = 0 := by
    apply WithLp.ofLp_injective (p := 2)
    funext i
    fin_cases i
    · simpa using h1
    · simpa using h0
    · simpa using hq
  exact ne_zero_of_mem_unit_sphere q hv

theorem cE_apply_ne (x₀ : P) {d e : D} (he : e ≠ d) : cE x₀ d e = 0 := by
  rw [cE, graphAxisAmbientVelocity_apply', Pi.single_eq_of_ne he, LinearMap.map_zero₂,
    WithLp.toLp_zero]

theorem cE_eq_single (x₀ : P) (d : D) : cE x₀ d = Pi.single d (cE x₀ d d) := by
  funext e
  by_cases he : e = d
  · subst he
    rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne he, cE_apply_ne x₀ he]

theorem cF_apply_ne (X Y : Option V2.Label) (x₀ : P) {d e : D} (he : e ≠ d) :
    cF G φ X Y x₀ d e = 0 := by
  rw [cF, cE_eq_single, heightJ_single G φ X Y (sphereProductInclusion_mem_ambientOpen D _),
    Pi.single_eq_of_ne he]

theorem heightJ_dartRot' (X Y : Option V2.Label) (θ : D → ℝ) {y : Ambient}
    (hy : y ∈ sphereProductAmbientOpen D) (w : Ambient) :
    heightJ G φ X Y (dartRot G φ X Y θ y) (dartRot G φ X Y θ w) =
      dartRot G φ X Y θ (heightJ G φ X Y y w) := by
  unfold heightJ dartRot
  exact roundSpatialAmbientStructure_height_rotation G φ X Y 0 _ hy w

/-- **Existence of the angle** of a constant dart: the rotated pair `(R₁ê₀, R₁f̂₀)` spans the tangent
plane at `R₁x₀_d`, which contains `e₃ × R₁x₀_d ≠ 0`. -/
theorem exists_angle_constantDart (X Y : Option V2.Label) (x₀ : P) (hx₀ : x₀ ∈ cliffordTorus D)
    (d : D)
    (hq : (dartRot G φ X Y ((1 : ℝ) • Pi.single d 1) (sphereProductInclusion D x₀) d) 2 = 0) :
    ∃ θ κ : ℝ, Real.cos θ • dartRot G φ X Y ((1 : ℝ) • Pi.single d 1) (cE x₀ d) d -
        Real.sin θ • dartRot G φ X Y ((1 : ℝ) • Pi.single d 1) (cF G φ X Y x₀ d) d =
      κ • toLp 2 (axisE3 ⨯₃ ofLp (dartRot G φ X Y ((1 : ℝ) • Pi.single d 1)
        (sphereProductInclusion D x₀) d)) := by
  set ρ := dartRot G φ X Y ((1 : ℝ) • Pi.single d 1) with hρ
  set y₀ := sphereProductInclusion D x₀
  have hy₀ : y₀ ∈ sphereProductAmbientOpen D := sphereProductInclusion_mem_ambientOpen D _
  have hy₁ : ρ y₀ ∈ sphereProductAmbientOpen D := dartRot_mem_ambientOpen G φ X Y _ hy₀
  set p : Vec3 := ρ y₀ d
  have hp : p ≠ 0 := (mem_sphereProductAmbientOpen.1 hy₁) d
  have hrot : ∀ A : Ambient, ρ A d =
      rotationIsometry (sphereHeightRotation (roundGraphHeightAxes G φ X Y d)
        (((1 : ℝ) • (Pi.single d 1 : D → ℝ)) d)) (A d) := fun A ↦ dartRot_apply_rotation G φ X Y _ A d
  have horth : ∀ A : Ambient, inner ℝ (y₀ d) (A d) = 0 → ρ A d ∈ (ℝ ∙ p)ᗮ := by
    intro A hA
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    change inner ℝ (ρ y₀ d) (ρ A d) = 0
    rw [hrot, hrot, LinearIsometryEquiv.inner_map_map]
    exact hA
  have hy₀d : y₀ d = ((x₀ d : UnitSphere) : Vec3) := sphereProductInclusion_apply' x₀ d
  have he := horth _ (by rw [hy₀d]; exact inner_cE x₀ d)
  have hf := horth _ (by rw [hy₀d]; exact inner_cF G φ X Y x₀ d)
  let q : UnitSphere := ⟨p, by
    rw [mem_sphere_zero_iff_norm]
    change ‖ρ y₀ d‖ = 1
    rw [hrot, LinearIsometryEquiv.norm_map, hy₀d]
    exact norm_eq_of_mem_sphere (x₀ d)⟩
  have hg : toLp 2 (axisE3 ⨯₃ ofLp p) ∈ (ℝ ∙ p)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_eq_star_dotProduct,
      ofLp_toLp, star_trivial, dotProduct_comm]
    exact dot_cross_self _ _
  have hg0 : toLp 2 (axisE3 ⨯₃ ofLp p) ≠ 0 := axis_cross_ne_zero (q := q) hq
  have he0 : ρ (cE x₀ d) d ≠ 0 := by
    rw [hrot]
    exact (map_ne_zero_iff _ (rotationIsometry _).injective).2 (cE_ne_zero hx₀ d)
  let K : Vec3 →ₗ[ℝ] Vec3 := (LinearMap.proj (R := ℝ) (φ := fun _ : D ↦ Vec3) d).comp
    ((heightJ G φ X Y (ρ y₀)).toLinearMap.comp (LinearMap.single ℝ (fun _ : D ↦ Vec3) d))
  have hK : ∀ A : Ambient, K (ρ A d) = ρ (heightJ G φ X Y y₀ A) d := by
    intro A
    change heightJ G φ X Y (ρ y₀) (Pi.single d (ρ A d)) d = _
    unfold heightJ
    rw [← roundSpatialAmbientStructure_height_component G φ X Y 0 hy₁ hy₁ d rfl (ρ A)]
    change heightJ G φ X Y (ρ y₀) (ρ A) d = _
    rw [hρ, heightJ_dartRot' G φ X Y _ hy₀]
    rfl
  have hKe : K (ρ (cE x₀ d) d) = ρ (cF G φ X Y x₀ d) d := hK _
  have hKf : K (ρ (cF G φ X Y x₀ d) d) = -ρ (cE x₀ d) d := by
    rw [hK, heightJ_cF, map_neg, Pi.neg_apply]
  exact exists_angle_of_pair hp he hf hg hg0 he0 K hKe hKf

theorem chordFlow_one_coe (X Y : Option V2.Label) (x : P) (d : D) :
    ((chordFlow (roundGraphHeightPairData G φ X Y) 0 1 x d : UnitSphere) : Vec3) =
      dartRot G φ X Y ((1 : ℝ) • Pi.single d 1) (sphereProductInclusion D x) d := by
  rw [← sphereProductInclusion_apply', chordFlow_height_eq, sphereProductInclusion_productRotation,
    ambientRotation_apply, dartRot_apply_rotation]
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]

omit [Fintype V] [Fintype E] in
theorem compatible_single_axis (d : D) (c : ℝ) :
    GraphAxisCompatible G φ .torus (Pi.single d (c • axisE3)) := by
  change ∀ e, _
  intro e
  by_cases he : e = d
  · subst he
    simp [axisE3]
  · simp [Pi.single_eq_of_ne he]

/-- **The modal gap at a constant dart.** The coercive end gap of the input chord, tested on the
dart-supported rotating loops `cos(λt) y + sin(λt) J y` (`y` the read of `ê₀`, `λ = −(πk + θ)`),
is at most `|πk + θ|`. -/
theorem gap_le_constantDart (X Y : Option V2.Label) (hX : V2.decoration X = .torus)
    (hY : V2.decoration Y = .torus)
    (g : HamiltonianChord (roundGraphHeightPairData G φ X Y) (V2.decoratedLabels G X)
      (V2.decoratedLabels G Y)) {gap : ℝ}
    (hE : EndSpectralRealization (roundGraphHeightPairData G φ X Y)
      (NativeInterface.V2.graphBranes G φ (V2.decoration X))
      (NativeInterface.V2.graphBranes G φ (V2.decoration Y))
      (chordFlow (roundGraphHeightPairData G φ X Y) 0) g gap)
    (d : D) {θ κ : ℝ}
    (hθ : Real.cos θ • dartRot G φ X Y ((1 : ℝ) • Pi.single d 1) (cE (g.val chordStart) d) d -
        Real.sin θ • dartRot G φ X Y ((1 : ℝ) • Pi.single d 1)
          (cF G φ X Y (g.val chordStart) d) d =
      κ • toLp 2 (axisE3 ⨯₃ ofLp (dartRot G φ X Y ((1 : ℝ) • Pi.single d 1)
        (sphereProductInclusion D (g.val chordStart)) d)))
    (k : ℤ) : gap ≤ |scalarStripModeRate k + θ| := by
  set x₀ := g.val chordStart with hx₀def
  obtain ⟨hflow, frame, Jt, F₀, F₁, hfr, hJ, hF₀, hF₁, hgapR⟩ := hE
  have hc0 : chordParameter 0 = chordStart := projIcc_of_mem zero_le_one chordStart.property
  have hc1 : chordParameter 1 = chordFinish := projIcc_of_mem zero_le_one chordFinish.property
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hx₀T : x₀ ∈ cliffordTorus D := by
    have h := g.property.1
    change x₀ ∈ V2.graphLabels G (V2.decoration X) at h
    rw [hX] at h
    exact h
  have hfl1 : g.val (chordParameter 1) = chordFlow (roundGraphHeightPairData G φ X Y) 0 1 x₀ :=
    hflow 1 h01
  have hx₁ : chordFlow (roundGraphHeightPairData G φ X Y) 0 1 x₀ ∈ cliffordTorus D := by
    have h := g.property.2.1
    change g.val chordFinish ∈ V2.graphLabels G (V2.decoration Y) at h
    rw [hY] at h
    have h' : g.val (chordParameter 1) ∈ V2.graphLabels G .torus := by
      rw [hc1]
      exact h
    rw [hfl1] at h'
    exact h'
  have keyJ : ∀ (t : ℝ) (p p' : P) (_ : p = p') (v : Fibre),
      (roundGraphHeightPairData G φ X Y).complexStructure.tangentEndomorphism (t, p) v =
        (roundGraphHeightPairData G φ X Y).complexStructure.tangentEndomorphism (t, p') v := by
    intro t p p' h v
    subst h
    rfl
  have keyT : ∀ (B : BraneData Iₛ P) (p p' : P) (_ : p = p') (v : Fibre),
      B.TangentAt p v ↔ B.TangentAt p' v := by
    intro B p p' h v
    subst h
    rfl
  have hJrel : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : Fibre,
      Jt t (frame 0 w) = frame 0 ((potentialProductStructure D).toEndomorphism x₀ w) := by
    intro t ht w
    have h1 := hfr t ht w
    have h2 := hfr t ht ((potentialProductStructure D).toEndomorphism x₀ w)
    change frame t (mfderiv Iₛ Iₛ (chordFlow (roundGraphHeightPairData G φ X Y) 0 t) x₀ w) =
      frame 0 w at h1
    change frame t (mfderiv Iₛ Iₛ (chordFlow (roundGraphHeightPairData G φ X Y) 0 t) x₀
      ((potentialProductStructure D).toEndomorphism x₀ w)) =
      frame 0 ((potentialProductStructure D).toEndomorphism x₀ w) at h2
    rw [← h1, hJ t ht, ← h2, keyJ t _ _ (hflow t ht), heightFlow_J]
  have hsupp0 : x₀ ∈ (NativeInterface.V2.graphBranes G φ .torus).support := by
    rw [NativeInterface.V2.graphBranes_support]
    exact hx₀T
  have hsupp1 : chordFlow (roundGraphHeightPairData G φ X Y) 0 1 x₀ ∈
      (NativeInterface.V2.graphBranes G φ .torus).support := by
    rw [NativeInterface.V2.graphBranes_support]
    exact hx₁
  have hy0 : frame 0 (cW x₀ d) ∈ F₀ := by
    rw [hF₀ (cW x₀ d), hX, keyT _ _ _ (by rw [hc0])]
    have h := hamiltonianVectorField_mem_graphTangentAt_of_axis G φ .torus x₀ hsupp0
      (Pi.single d axisE3) (by simpa using compatible_single_axis G φ d 1)
    exact h
  have hW0 : cW x₀ d ≠ 0 := by
    intro h
    apply cE_ne_zero hx₀T d
    rw [cE_eq_inclusion, h, map_zero, Pi.zero_apply]
  have hy : frame 0 (cW x₀ d) ≠ 0 := (map_ne_zero_iff _ (frame 0).injective).2 hW0
  set lam : ℝ := -(scalarStripModeRate k + θ) with hlam
  have hsk : Real.sin (scalarStripModeRate k) = 0 := by
    unfold scalarStripModeRate
    rw [mul_comm]
    exact Real.sin_int_mul_pi k
  have hcl : Real.cos lam = Real.cos (scalarStripModeRate k) * Real.cos θ := by
    rw [hlam, Real.cos_neg, Real.cos_add, hsk, zero_mul, sub_zero]
  have hsl : Real.sin lam = -(Real.cos (scalarStripModeRate k) * Real.sin θ) := by
    rw [hlam, Real.sin_neg, Real.sin_add, hsk, zero_mul, zero_add]
  set W' : Fibre := Real.cos lam • cW x₀ d +
    Real.sin lam • (show Fibre from (potentialProductStructure D).toEndomorphism x₀ (cW x₀ d))
    with hW'
  have hincl : mfderiv Iₛ Iₐ (sphereProductInclusion D) x₀ W' =
      Real.cos lam • cE x₀ d + Real.sin lam • cF G φ X Y x₀ d := by
    rw [hW', map_add, map_smul, map_smul, ← cE_eq_inclusion, cF_eq_inclusion,
      roundGraphHeightPairData_complexStructure]
  have h1 : Real.cos lam • frame 0 (cW x₀ d) +
      Real.sin lam • frame 0 ((potentialProductStructure D).toEndomorphism x₀ (cW x₀ d)) ∈ F₁ := by
    rw [← map_smul, ← map_smul, ← map_add]
    change frame 0 W' ∈ F₁
    have hf1 := hfr 1 h01 W'
    change frame 1 (mfderiv Iₛ Iₛ (chordFlow (roundGraphHeightPairData G φ X Y) 0 1) x₀ W') =
      frame 0 W' at hf1
    rw [← hf1, hF₁, hY, keyT _ _ _ hfl1]
    refine (graphTangentAt_iff_exists_compatible_axis G φ .torus _ hsupp1 _).2
      ⟨⟨Pi.single d ((Real.cos (scalarStripModeRate k) * κ) • axisE3), by
        change GraphAxisCompatible G φ .torus _
        exact compatible_single_axis G φ d _⟩, ?_⟩
    rw [chordFlow_height_eq G φ X Y 1, inclusion_mfderiv_productRotation, hincl]
    funext e
    change graphAxisAmbientVelocity _ (Pi.single d ((Real.cos (scalarStripModeRate k) * κ) • axisE3))
      e = _
    rw [graphAxisAmbientVelocity_apply', ambientRotation_apply]
    by_cases he : e = d
    · subst he
      rw [Pi.single_eq_same, LinearMap.map_smul₂, WithLp.toLp_smul,
        sphereProductInclusion_productRotation, ambientRotation_apply, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, map_add, map_smul, map_smul, hcl, hsl]
      simp only [dartRot_apply_rotation, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one] at hθ
      linear_combination (norm := module) (-Real.cos (scalarStripModeRate k)) • hθ
    · rw [Pi.single_eq_of_ne he, LinearMap.map_zero₂, WithLp.toLp_zero, Pi.add_apply,
        Pi.smul_apply, Pi.smul_apply, cE_apply_ne x₀ he, cF_apply_ne G φ X Y x₀ he, smul_zero,
        smul_zero, add_zero, map_zero]
  have h := gap_le_of_test hgapR (frame 0 (cW x₀ d))
    (frame 0 ((potentialProductStructure D).toEndomorphism x₀ (cW x₀ d))) hy
    (fun t ht ↦ hJrel t ht _) lam hy0 h1
  rwa [hlam, abs_neg] at h

/-- **Package G5c + G8: the angled frames of the constant darts** of every strip of a torus pair. -/
theorem torusConstantDartFrames {X Y : Option V2.Label} (hX : V2.decoration X = .torus)
    (hY : V2.decoration Y = .torus) : TorusConstantDartFrames G φ X Y := by
  intro input output u hu T hCert b hJet S U hU hG hF hBg hTube hMap hReal d hconst
  have hTrace : ∀ (side : Bool) (s : ℝ)
      (x : TangentSpace Iₛ (stripMap (S.map 0) (s, if side then 1 else 0))),
      S.frame 0 (s, if side then 1 else 0) x ∈
          roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T side s ↔
        (NativeInterface.V2.graphBranes G φ (V2.decoration (if side then Y else X))).TangentAt
          (stripMap (S.map 0) (s, if side then 1 else 0)) x := by
    rcases hReal with ⟨_, _, _, _, _, _, _, _, _, _, hLower, hUpper, _, _, _⟩
    intro side s x
    cases side
    · exact hLower 0 S.zero_mem_core s x
    · exact hUpper 0 S.zero_mem_core s x
  obtain ⟨gap, hgap, -⟩ := (selectedWeight_heightWeightFacts G φ).2.2.2.2.2.2.2.1
  obtain ⟨⟨-, hδgap⟩, hE⟩ := hgap X Y input
  have hx₀T : input.val chordStart ∈ cliffordTorus D := by
    have h := input.property.1
    change input.val chordStart ∈ V2.graphLabels G (V2.decoration X) at h
    rw [hX] at h
    exact h
  have hq : (dartRot G φ X Y ((1 : ℝ) • Pi.single d 1)
      (sphereProductInclusion D (input.val chordStart)) d) 2 = 0 := by
    have hc1 : chordParameter 1 = chordFinish := projIcc_of_mem zero_le_one chordFinish.property
    have h := input.property.2.1
    change input.val chordFinish ∈ V2.graphLabels G (V2.decoration Y) at h
    rw [hY] at h
    have h₁ : input.val (chordParameter 1) ∈ V2.graphLabels G .torus := by
      rw [hc1]
      exact h
    rw [hE.1 1 ⟨zero_le_one, le_rfl⟩] at h₁
    have h' : ((chordFlow (roundGraphHeightPairData G φ X Y) 0 1 (input.val chordStart) d :
        UnitSphere) : Vec3) 2 = 0 := h₁ d
    rwa [chordFlow_one_coe] at h'
  obtain ⟨θ, κ, hθ⟩ := exists_angle_constantDart G φ X Y _ hx₀T d hq
  exact exists_constantAngledFrame G φ u T hconst hX hY b hJet S U hU hG hF hBg hTube hMap hTrace
    θ κ hθ (fun k ↦ hδgap.trans_le (gap_le_constantDart G φ X Y hX hY input hE d hθ k))

end JainFirst.Unconditional.Polygon.Torus
