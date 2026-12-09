module

public import JainFirst.Unconditional.Polygon.Torus.DartZeroSets
public import JainFirst.StripCompactnessHamiltonianEnds
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.V4.PairExistence.GraphCompatibleAxisSpan

/-!
# The angled frames of a constant dart (gate2-torus3, package G5c)

Let `u` be a strip of a height pair and `d` a *constant* dart: `∂ₛu_d ≡ 0` on the open strip.

* `constantDart_eq`: then `u_d(s,t) = R_t(x₀_d)` on the closed strip, where `x₀` is the start of the
  input chord and `R_t` the height rotation of dart `d` (the `d`-th factor of the straightened map
  has zero derivative, hence is constant on the connected strip, and its limit at `+∞` is the input
  chord start, `chordFlowStraightenedMap_atInput`).
* `cFrame A z = R(z)(ι_d R_t A)` (the literal Gram read of the dart part of the rotated vector `A`).
  For `A` tangent to the sphere factor at `x₀_d`, the literal symbol annihilates its jet
  (`tubeSymbol_cFrame`, from `dartCField_linearization`), and the literal principal coefficient maps
  `cFrame A ↦ cFrame (Jᵃ(x₀) A)` (`principal_cFrame`, from the block form and rotation equivariance of
  the ambient structure).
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
local notation "μStrip" => (volume.restrict openStrip : Measure Point)
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Ambient" => (D → Vec3)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "P" => (D → UnitSphere)
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "Jets" => RoundGraphSpatialJetFeatures E

/-! ### Generic facts -/

omit [Fintype E] in
theorem sphereProductInclusion_apply' (x : P) (d : D) :
    sphereProductInclusion D x d = ((x d : UnitSphere) : Vec3) := by
  unfold sphereProductInclusion
  rfl

omit [Fintype E] in
theorem stripAmbient_apply' (map : C(ChordInterval × ChordInterval, P)) (z : Point) (d : D) :
    stripAmbient map z d = ((stripMap map z d : UnitSphere) : Vec3) := by
  unfold stripAmbient
  exact sphereProductInclusion_apply' _ d

theorem continuous_stripParameter' : Continuous stripParameter := by
  apply Continuous.subtype_mk
  change Continuous (fun s : ℝ ↦ (1 + s / Real.sqrt (1 + s ^ 2)) / 2)
  exact (continuous_const.add (continuous_id.div
    (continuous_const.add (continuous_id.pow 2)).sqrt
    (fun s ↦ ne_of_gt (Real.sqrt_pos.2
      (show 0 < 1 + s ^ 2 by linarith [sq_nonneg s]))))).div_const 2

omit [Fintype E] in
theorem continuous_stripAmbient [Fintype D] (map : C(ChordInterval × ChordInterval, P)) :
    Continuous (stripAmbient map) := by
  have hc : Continuous fun z : Point ↦ map (stripParameter z.1, chordParameter z.2) :=
    map.continuous.comp ((continuous_stripParameter'.comp continuous_fst).prodMk
      (continuous_projIcc.comp continuous_snd))
  exact continuous_pi fun d ↦ continuous_subtype_val.comp ((continuous_apply d).comp hc)

theorem closedStrip_subset_closure_openStrip :
    (closedStrip : Set Point) ⊆ closure (openStrip : Set Point) := by
  intro z hz
  have h := (isOpenMap_snd (X := ℝ) (Y := ℝ)).preimage_closure_eq_closure_preimage continuous_snd
    (Ioo (0 : ℝ) 1)
  change z ∈ closure (Prod.snd ⁻¹' Ioo (0 : ℝ) 1)
  rw [← h, closure_Ioo zero_ne_one]
  exact hz

/-- The vertical axis `e₃`, a compatible axis of each torus factor. -/
@[expose] def axisE3 : Fin 3 → ℝ := ![0, 0, 1]

omit [Fintype E] in
theorem graphAxisAmbientVelocity_apply' [Fintype D] (y : Ambient) (a : D → Fin 3 → ℝ) (e : D) :
    graphAxisAmbientVelocity y a e = toLp 2 (a e ⨯₃ ofLp (y e)) := by
  unfold graphAxisAmbientVelocity
  rfl

/-- `ê₀ = e₃ × x₀` on dart `d` (zero elsewhere): the tangent of the torus factor at `x₀`. -/
@[expose] def cE (x₀ : P) (d : D) : Ambient :=
  graphAxisAmbientVelocity (sphereProductInclusion D x₀) (Pi.single d axisE3)

/-- The tangent vector at `x₀` read by `cE`. -/
@[expose] def cW (x₀ : P) (d : D) : Fibre :=
  (sphereProductForm D).hamiltonianVectorField
    (sphereProductHeight (fun e ↦ toLp 2 ((Pi.single d axisE3 : D → Fin 3 → ℝ) e))) x₀

theorem cE_eq_inclusion (x₀ : P) (d : D) :
    cE x₀ d = mfderiv Iₛ Iₐ (sphereProductInclusion D) x₀ (cW x₀ d) := by
  unfold cE cW
  rw [graphAxisAmbientVelocity_eq_heightField, spatialAmbientHeightField_eq]

theorem cE_apply_self (x₀ : P) (d : D) :
    cE x₀ d d = toLp 2 (axisE3 ⨯₃ ofLp ((x₀ d : UnitSphere) : Vec3)) := by
  rw [cE, graphAxisAmbientVelocity_apply', Pi.single_eq_same, sphereProductInclusion_apply']

theorem cE_ne_zero {x₀ : P} (hx : x₀ ∈ cliffordTorus D) (d : D) : cE x₀ d d ≠ 0 := by
  rw [cE_apply_self]
  intro h
  have h' := congrArg ofLp h
  rw [ofLp_toLp, WithLp.ofLp_zero] at h'
  have h0 := congrFun h' 0
  have h1 := congrFun h' 1
  have h2 : ((x₀ d : UnitSphere) : Vec3) 2 = 0 := hx d
  simp [axisE3, cross_apply] at h0 h1
  have hv : ((x₀ d : UnitSphere) : Vec3) = 0 := by
    apply WithLp.ofLp_injective (p := 2)
    funext i
    fin_cases i
    · simpa using h1
    · simpa using h0
    · simpa using h2
  exact ne_zero_of_mem_unit_sphere (x₀ d) hv

theorem isOpen_openStrip' : IsOpen (openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd

private theorem openStrip_measurable₁₀ : MeasurableSet (openStrip : Set Point) :=
  isOpen_openStrip'.measurableSet

theorem convex_openStrip : Convex ℝ (openStrip : Set Point) :=
  (convex_Ioo (0 : ℝ) 1).linear_preimage (LinearMap.snd ℝ ℝ ℝ)

private theorem closedStrip_mem_nhds₁₀ {z : Point} (hz : z ∈ openStrip) : closedStrip ∈ 𝓝 z :=
  mem_of_superset (isOpen_openStrip'.mem_nhds hz) (fun _ h ↦ Ioo_subset_Icc_self h)

theorem dartRot_apply_rotation (X Y : Option V2.Label) (θ : D → ℝ) (y : Ambient) (e : D) :
    dartRot G φ X Y θ y e =
      rotationIsometry (sphereHeightRotation (roundGraphHeightAxes G φ X Y e) (θ e)) (y e) := by
  rw [dartRot, ambientRotation_apply]

theorem dartRot_mem_ambientOpen (X Y : Option V2.Label) (θ : D → ℝ) {y : Ambient}
    (hy : y ∈ sphereProductAmbientOpen D) : dartRot G φ X Y θ y ∈ sphereProductAmbientOpen D := by
  rw [mem_sphereProductAmbientOpen] at hy ⊢
  intro e
  rw [dartRot_apply_rotation]
  exact (map_ne_zero_iff _ (rotationIsometry _).injective).mpr (hy e)

theorem norm_dartRot_le (X Y : Option V2.Label) (θ : D → ℝ) (y : Ambient) :
    ‖dartRot G φ X Y θ y‖ ≤ ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun e ↦ ?_
  rw [dartRot_apply_rotation, LinearIsometryEquiv.norm_map]
  exact norm_le_pi_norm y e

theorem dartProj_dartRot (X Y : Option V2.Label) (θ : D → ℝ) (d : D) (A : Ambient) :
    dartProj d (dartRot G φ X Y θ A) = dartRot G φ X Y θ (dartProj d A) := by
  funext e
  by_cases he : e = d
  · subst he
    rw [dartProj_self, dartRot_apply_rotation, dartRot_apply_rotation, dartProj_self]
  · rw [dartProj_ne he, dartRot_apply_rotation, dartProj_ne he, map_zero]

/-- A vector of the ambient factor `d` orthogonal to `p d` is an inclusion tangent supported
on `d`. -/
theorem exists_inclusion_single (p : P) (d : D) (y : Vec3) (hy : inner ℝ (p d : Vec3) y = 0) :
    ∃ ξ : EuclideanSpace ℝ (Fin 2),
      mfderiv Iₛ Iₐ (sphereProductInclusion D) p (Pi.single d ξ : Fibre) = Pi.single d y := by
  have hmem : y ∈ (ℝ ∙ (p d : Vec3))ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 hy
  rw [← range_mvfderiv_subtypeVal (n := 2) (p d)] at hmem
  obtain ⟨ξ, hξ⟩ := hmem
  refine ⟨ξ, funext fun e ↦ ?_⟩
  rw [sphereProductInclusion_mfderiv_apply]
  by_cases he : e = d
  · subst he
    rw [Pi.single_eq_same, Pi.single_eq_same]
    exact hξ
  · rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne he, map_zero]

theorem inner_inclusion_tangent (x : P) (w : TangentSpace Iₛ x) (d : D) :
    inner ℝ (x d : Vec3) (mfderiv Iₛ Iₐ (sphereProductInclusion D) x w d) = 0 := by
  rw [sphereProductInclusion_mfderiv_apply]
  have hmem : mvfderiv (𝓡 2) ((↑) : UnitSphere → Vec3) (x d) (w d) ∈ (ℝ ∙ (x d : Vec3))ᗮ := by
    rw [← range_mvfderiv_subtypeVal (n := 2) (x d)]
    exact LinearMap.mem_range_self _ _
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hmem

/-- `f̂₀ = Jᵃ(x₀) ê₀`. -/
@[expose] def cF (X Y : Option V2.Label) (x₀ : P) (d : D) : Ambient :=
  heightJ G φ X Y (sphereProductInclusion D x₀) (cE x₀ d)

theorem cF_eq_inclusion (X Y : Option V2.Label) (x₀ : P) (d : D) :
    cF G φ X Y x₀ d = mfderiv Iₛ Iₐ (sphereProductInclusion D) x₀
      ((roundGraphHeightPairData G φ X Y).complexStructure.tangentEndomorphism (0, x₀)
        (cW x₀ d)) := by
  rw [cF, cE_eq_inclusion, ← heightJ_eq G φ X Y 0, roundSpatialAmbientStructure_apply_inclusion]

theorem inner_cE (x₀ : P) (d : D) : inner ℝ ((x₀ d : UnitSphere) : Vec3) (cE x₀ d d) = 0 := by
  rw [cE_eq_inclusion]
  exact inner_inclusion_tangent _ _ d

theorem inner_cF (X Y : Option V2.Label) (x₀ : P) (d : D) :
    inner ℝ ((x₀ d : UnitSphere) : Vec3) (cF G φ X Y x₀ d d) = 0 := by
  rw [cF_eq_inclusion]
  exact inner_inclusion_tangent _ _ d

theorem heightJ_cF (X Y : Option V2.Label) (x₀ : P) (d : D) :
    heightJ G φ X Y (sphereProductInclusion D x₀) (cF G φ X Y x₀ d) = -cE x₀ d := by
  rw [cF, cE_eq_inclusion]
  exact heightJ_inclusion_sq G φ X Y x₀ _

/-! ### A constant dart is a height flow line -/

variable {X Y : Option V2.Label}
  {input output : HamiltonianChord (roundGraphHeightPairData G φ X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
  (u : Strip (roundGraphHeightPairData G φ X Y) input output)

/-- **A constant dart factor is the height rotation of the input chord start.** -/
theorem constantDart_eq (d : D)
    (hconst : ∀ z ∈ openStrip, fderiv ℝ (stripAmbient u.map) z (1, 0) d = 0)
    {q : Point} (hq : q ∈ closedStrip) :
    stripAmbient u.map q d = dartRot G φ X Y (q.2 • Pi.single d 1)
      (sphereProductInclusion D (input.val chordStart)) d := by
  set v' := chordFlowStraightenedMap (sphereNondeg E) u with hv'
  have hsm := chordFlowStraightenedMap_smooth (sphereNondeg E) u
  have hz0 : ∀ z ∈ openStrip, ∀ a : Point, fderiv ℝ (stripAmbient v') z a d = 0 := by
    intro z hz a
    have hs := (fderiv_stripAmbient_s_component_eq_zero_iff G φ u hz d).1 (hconst z hz)
    have ht : (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap v') z (0, 1)) d = 0 := by
      rw [straightened_equation G φ u hz]
      refine (JainFirst.Native.Slice.Block.productStructure_apply _ _ d).trans ?_
      rw [hs]
      exact map_zero (TiltedTorus.sphereStructure.toEndomorphism (stripMap v' z d))
    have ha : a = a.1 • ((1 : ℝ), (0 : ℝ)) + a.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [fderiv_stripAmbient hsm hz, sphereProductInclusion_mfderiv_apply, ha, map_add, map_smul,
      map_smul]
    change mvfderiv (𝓡 2) ((↑) : UnitSphere → Vec3) _
      (a.1 • (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap v') z (1, 0)) d +
        a.2 • (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap v') z (0, 1)) d) = 0
    rw [hs, ht, smul_zero, smul_zero, add_zero, map_zero]
  let Vd : Point → Vec3 := fun q ↦ stripAmbient v' q d
  have hVdiff : DifferentiableOn ℝ Vd openStrip := fun z hz ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ Vec3) d).differentiableAt.comp z
      (differentiableAt_stripAmbient_of_smooth hsm hz)).differentiableWithinAt
  have hVd0 : ∀ z ∈ openStrip, fderivWithin ℝ Vd openStrip z = 0 := by
    intro z hz
    rw [fderivWithin_of_isOpen isOpen_openStrip' hz]
    have hfd : fderiv ℝ Vd z = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ Vec3) d).comp
        (fderiv ℝ (stripAmbient v') z) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ Vec3) d).hasFDerivAt.comp z
        (differentiableAt_stripAmbient_of_smooth hsm hz).hasFDerivAt).fderiv
    rw [hfd]
    exact ContinuousLinearMap.ext fun a ↦ hz0 z hz a
  have hq₁ : ((0 : ℝ), (1 / 2 : ℝ)) ∈ (openStrip : Set Point) := ⟨by norm_num, by norm_num⟩
  have hc : ∀ q ∈ openStrip, Vd q = Vd (0, 1 / 2) := fun q hq ↦
    convex_openStrip.is_const_of_fderivWithin_eq_zero hVdiff hVd0 hq hq₁
  have hlim : Tendsto (fun s : ℝ ↦ Vd (s, 1 / 2)) atTop
      (𝓝 ((input.val chordStart d : UnitSphere) : Vec3)) := by
    let F : ChordInterval × ChordInterval → Vec3 := fun q ↦ ((v' q d : UnitSphere) : Vec3)
    have hF : Continuous F :=
      continuous_subtype_val.comp ((continuous_apply d).comp v'.continuous)
    have ht : Tendsto (fun s : ℝ ↦ (stripParameter s, chordParameter (1 / 2))) atTop
        (𝓝 (chordFinish, chordParameter (1 / 2))) :=
      stripParameter_tendsto_atTop.prodMk_nhds tendsto_const_nhds
    have h := (hF.tendsto _).comp ht
    have hend : F (chordFinish, chordParameter (1 / 2)) =
        ((input.val chordStart d : UnitSphere) : Vec3) := by
      change ((v' (chordFinish, chordParameter (1 / 2)) d : UnitSphere) : Vec3) = _
      rw [hv', chordFlowStraightenedMap_atInput]
    rw [hend] at h
    refine h.congr fun s ↦ ?_
    change F (stripParameter s, chordParameter (1 / 2)) = stripAmbient v' (s, 1 / 2) d
    rw [stripAmbient_apply']
    rfl
  have heq : Vd (0, 1 / 2) = ((input.val chordStart d : UnitSphere) : Vec3) :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (Eventually.of_forall fun s ↦
      (hc (s, 1 / 2) ⟨by norm_num, by norm_num⟩).symm)) hlim
  have hcont : Continuous Vd := (continuous_apply d).comp (continuous_stripAmbient v')
  have hsub : closure (openStrip : Set Point) ⊆
      {q | Vd q = ((input.val chordStart d : UnitSphere) : Vec3)} :=
    (isClosed_eq hcont continuous_const).closure_subset_iff.2 fun q hq ↦ (hc q hq).trans heq
  have hcl := hsub (closedStrip_subset_closure_openStrip hq)
  rw [stripAmbient_eq_ambientRotation G φ u hq, ambientRotation_apply, dartRot_apply_rotation]
  change rotationIsometry _ (Vd q) = _
  rw [hcl]
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, sphereProductInclusion_apply']

/-! ### The rotated dart fields of a constant dart -/

variable (T : StripProductTransport
    (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)))

/-- The constant-dart frame field generated by an ambient vector `A`:
`R(z)(ι_d R_t A)` (dart `d` rotated by its height rotation for the strip time). -/
@[expose] def cFrame (d : D) (A : Ambient) (z : Point) : Fibre :=
  tubeRead G φ u T z (dartProj d (dartRot G φ X Y (z.2 • Pi.single d 1) A))

theorem contDiff_cField (d : D) (A : Ambient) :
    ContDiff ℝ ∞ (fun z : Point ↦ dartProj d (dartRot G φ X Y (z.2 • Pi.single d 1) A)) := by
  have hin : ContDiff ℝ ∞ (fun z : Point ↦ (z.2 • (Pi.single d 1 : D → ℝ), A)) := by fun_prop
  exact (dartProj d).contDiff.comp ((contDiff_dartRot G φ X Y).comp hin)

theorem contDiffOn_cFrame (d : D) (A : Ambient) :
    ContDiffOn ℝ ∞ (cFrame G φ u T d A) closedStrip :=
  contDiffOn_tubeRead_apply G φ u T (contDiff_cField G φ d A).contDiffOn

theorem cFrame_linear (d : D) (a b : ℝ) (A B : Ambient) (z : Point) :
    cFrame G φ u T d (a • A + b • B) z = a • cFrame G φ u T d A z + b • cFrame G φ u T d B z := by
  unfold cFrame
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, map_add, map_smul, map_smul]

variable {d : Dart E} (hconst : ∀ z ∈ openStrip, fderiv ℝ (stripAmbient u.map) z (1, 0) d = 0)
include hconst

/-- The rotated dart part of a tangent vector at the chord start is an inclusion tangent at the
strip point. -/
theorem exists_inclusion_cField {z : Point} (hz : z ∈ closedStrip) (A : Ambient)
    (hA : inner ℝ ((input.val chordStart d : UnitSphere) : Vec3) (A d) = 0) :
    ∃ ξ : EuclideanSpace ℝ (Fin 2),
      mfderiv Iₛ Iₐ (sphereProductInclusion D) (stripMap u.map z) (Pi.single d ξ : Fibre) =
        dartProj d (dartRot G φ X Y (z.2 • Pi.single d 1) A) := by
  rw [dartProj_eq_single]
  apply exists_inclusion_single
  have h := constantDart_eq G φ u d hconst hz
  rw [stripAmbient_apply'] at h
  rw [h, dartRot_apply_rotation, dartRot_apply_rotation, LinearIsometryEquiv.inner_map_map,
    sphereProductInclusion_apply']
  exact hA

variable {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}

theorem tubeVertical_cFrame (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube =
      roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T)
    (hMap : S.map 0 = u.map) {z : Point} (hz : z ∈ closedStrip) (A : Ambient)
    (hA : inner ℝ ((input.val chordStart d : UnitSphere) : Vec3) (A d) = 0) :
    tubeVertical G φ u T z (cFrame G φ u T d A z) =
      dartProj d (dartRot G φ X Y (z.2 • Pi.single d 1) A) := by
  obtain ⟨ξ, hξ⟩ := exists_inclusion_cField G φ u hconst hz A hA
  unfold cFrame
  rw [← hξ, tubeVertical_tubeRead_strip G φ u T S hTube hMap hz]

/-- **Kernel identity of a constant-dart field.** -/
theorem tubeSymbol_cFrame (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube =
      roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T)
    (hMap : S.map 0 = u.map) {z : Point} (hz : z ∈ openStrip) (A : Ambient)
    (hA : inner ℝ ((input.val chordStart d : UnitSphere) : Vec3) (A d) = 0) :
    tubeSymbol G φ u T z (cFrame G φ u T d A z, fderiv ℝ (cFrame G φ u T d A) z (1, 0),
      fderiv ℝ (cFrame G φ u T d A) z (0, 1)) = 0 := by
  have hσ : DifferentiableAt ℝ (cFrame G φ u T d A) z :=
    (((contDiffOn_cFrame G φ u T d A) z (Ioo_subset_Icc_self hz)).contDiffAt
      (closedStrip_mem_nhds₁₀ hz)).differentiableAt (by simp)
  have hW : (fun q ↦ dartProj d (dartRot G φ X Y (q.2 • Pi.single d 1) A)) =ᶠ[𝓝 z]
      fun w ↦ tubeVertical G φ u T w (cFrame G φ u T d A w) := by
    filter_upwards [isOpen_openStrip'.mem_nhds hz] with w hw
    rw [tubeVertical_cFrame G φ u T hconst S hTube hMap (Ioo_subset_Icc_self hw) A hA]
  have hc : ∀ᶠ q in 𝓝 z, stripAmbient u.map q d =
      dartRot G φ X Y (q.2 • Pi.single d 1) (sphereProductInclusion D (input.val chordStart)) d := by
    filter_upwards [isOpen_openStrip'.mem_nhds hz] with q hq
    exact constantDart_eq G φ u d hconst (Ioo_subset_Icc_self hq)
  have hx₀ : sphereProductInclusion D (input.val chordStart) d ≠ 0 := by
    rw [sphereProductInclusion_apply']
    exact ne_zero_of_mem_unit_sphere _
  rw [tubeSymbol_frame G φ u T hz hσ hW, dartCField_linearization G φ u d hz _ A hx₀ hc, map_zero]

omit hconst in
theorem heightJ_cField {z : Point} (hz : z ∈ closedStrip) (A : Ambient)
    (hconst : ∀ z ∈ openStrip, fderiv ℝ (stripAmbient u.map) z (1, 0) d = 0) :
    heightJ G φ X Y (stripAmbient u.map z) (dartProj d (dartRot G φ X Y (z.2 • Pi.single d 1) A)) =
      dartProj d (dartRot G φ X Y (z.2 • Pi.single d 1)
        (heightJ G φ X Y (sphereProductInclusion D (input.val chordStart)) A)) := by
  set y₀ := sphereProductInclusion D (input.val chordStart) with hy₀def
  have hy₀ : y₀ ∈ sphereProductAmbientOpen D := sphereProductInclusion_mem_ambientOpen D _
  have hρy : dartRot G φ X Y (z.2 • Pi.single d 1) y₀ ∈ sphereProductAmbientOpen D :=
    dartRot_mem_ambientOpen G φ X Y _ hy₀
  have hua := stripAmbient_mem u.map z
  have hyd := constantDart_eq G φ u d hconst hz
  rw [heightJ_dartProj G φ X Y hua]
  funext e
  by_cases he : e = d
  · subst he
    rw [dartProj_self, dartProj_self]
    unfold heightJ
    rw [roundSpatialAmbientStructure_height_component G φ X Y 0 hua hρy e hyd,
      ← roundSpatialAmbientStructure_height_component G φ X Y 0 hρy hρy e rfl
        (dartRot G φ X Y (z.2 • Pi.single e 1) A)]
    unfold dartRot
    rw [roundSpatialAmbientStructure_height_rotation G φ X Y 0 _ hy₀ A]
  · rw [dartProj_ne he, dartProj_ne he]

/-- **Principal coefficient on a constant-dart field.** -/
theorem principal_cFrame (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube =
      roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T)
    (hMap : S.map 0 = u.map) {z : Point} (hz : z ∈ closedStrip) (A : Ambient)
    (hA : inner ℝ ((input.val chordStart d : UnitSphere) : Vec3) (A d) = 0) :
    roundGraphSpatialPrincipal G φ (HeightGraphStripMap.ofStrip G X Y u)
        (roundGraphHeightPairData G φ X Y).complexStructure (roundGraphSpatialJetAt G φ
          (HeightGraphStripMap.ofStrip G X Y u) T z, 0) (cFrame G φ u T d A z) =
      cFrame G φ u T d (heightJ G φ X Y (sphereProductInclusion D (input.val chordStart)) A) z := by
  rw [principal_apply, tubeVertical_cFrame G φ u T hconst S hTube hMap hz A hA,
    heightJ_cField G φ u hz A hconst]
  rfl

omit hconst in
theorem cFrame_neg (A : Ambient) (z : Point) :
    cFrame G φ u T d (-A) z = -cFrame G φ u T d A z := by
  unfold cFrame
  rw [map_neg, map_neg, map_neg]

omit hconst in
/-- The ambient structure on a single-dart inclusion tangent. -/
theorem heightJ_inclusion_single (x : P) (ξ : EuclideanSpace ℝ (Fin 2)) :
    heightJ G φ X Y (sphereProductInclusion D x)
        (mfderiv Iₛ Iₐ (sphereProductInclusion D) x (Pi.single d ξ : Fibre)) =
      mfderiv Iₛ Iₐ (sphereProductInclusion D) x
        (Pi.single d (TiltedTorus.sphereStructure (x d) ξ) : Fibre) := by
  rw [← heightJ_eq G φ X Y 0, roundSpatialAmbientStructure_apply_inclusion]
  congr 1
  rw [roundGraphHeightPairData_complexStructure]
  funext e
  refine (JainFirst.Native.Slice.Block.productStructure_apply _ _ e).trans ?_
  by_cases he : e = d
  · subst he
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne he]
    exact map_zero (TiltedTorus.sphereStructure.toEndomorphism (x e))

/-- **Dartwise spanning of a constant-dart frame** at every point of the open strip. -/
theorem dartSpans_cFrame (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube =
      roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T)
    (hMap : S.map 0 = u.map) {z : Point} (hz : z ∈ openStrip) (A : Ambient)
    (hA : inner ℝ ((input.val chordStart d : UnitSphere) : Vec3) (A d) = 0) (hA0 : A d ≠ 0) :
    DartSpans S z d (cFrame G φ u T d A z)
      (cFrame G φ u T d (heightJ G φ X Y (sphereProductInclusion D (input.val chordStart)) A) z) := by
  have hzC : z ∈ closedStrip := Ioo_subset_Icc_self hz
  obtain ⟨ξ, hξ⟩ := exists_inclusion_cField G φ u hconst hzC A hA
  have hs : cFrame G φ u T d A z = S.frame 0 z (Pi.single d ξ : Fibre) := by
    unfold cFrame
    rw [← hξ]
    exact tubeRead_inclusion_strip G φ u T S hTube hMap hzC _
  have ht : cFrame G φ u T d (heightJ G φ X Y (sphereProductInclusion D (input.val chordStart)) A) z =
      S.frame 0 z (Pi.single d (TiltedTorus.sphereStructure (stripMap u.map z d) ξ) : Fibre) := by
    unfold cFrame
    rw [← heightJ_cField G φ u hzC A hconst, ← hξ]
    change tubeRead G φ u T z (heightJ G φ X Y (sphereProductInclusion D (stripMap u.map z)) _) = _
    rw [heightJ_inclusion_single G φ]
    exact tubeRead_inclusion_strip G φ u T S hTube hMap hzC _
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    apply hA0
    have h := congrFun hξ d
    rw [Pi.single_zero, map_zero, Pi.zero_apply, dartProj_self, dartRot_apply_rotation] at h
    exact (map_eq_zero_iff _ (rotationIsometry _).injective).1 h.symm
  intro ℓ hℓ1 hℓ2 a
  rw [hs] at hℓ1
  rw [ht] at hℓ2
  let ℓ' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun a ↦ ℓ (S.frame 0 z (Pi.single d a : Fibre))
      map_add' := fun a a' ↦ by
        rw [Pi.single_add, map_add, map_add]
      map_smul' := fun c a ↦ by
        rw [Pi.single_smul, map_smul, map_smul]
        rfl }
  let j : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ TiltedTorus.sphereStructure (stripMap u.map z d) x
      map_add' := fun x y ↦ map_add _ x y
      map_smul' := fun c x ↦ map_smul _ c x }
  have hj : ∀ x, j (j x) = -x := fun x ↦ TiltedTorus.sphereStructure.apply_apply _ x
  exact eq_zero_of_complexPair j hj hξ0 ℓ' hℓ1 hℓ2 a


/-- **Boundary values of a constant-dart field on a torus edge.** If the rotated dart part of `A`
is a multiple of `e₃ × u_d` on the edge, the field lies in the curved plane of the edge. -/
theorem cFrame_mem_planes (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube =
      roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T)
    (hMap : S.map 0 = u.map)
    (hTrace : ∀ (side : Bool) (s : ℝ)
      (x : TangentSpace Iₛ (stripMap (S.map 0) (s, if side then 1 else 0))),
      S.frame 0 (s, if side then 1 else 0) x ∈ planes side s ↔
        (NativeInterface.V2.graphBranes G φ (V2.decoration (if side then Y else X))).TangentAt
          (stripMap (S.map 0) (s, if side then 1 else 0)) x)
    (side : Bool) (hZ : V2.decoration (if side then Y else X) = .torus) (s : ℝ) (A : Ambient)
    (hA : inner ℝ ((input.val chordStart d : UnitSphere) : Vec3) (A d) = 0) (κ : ℝ)
    (hpar : dartRot G φ X Y ((if side then (1 : ℝ) else 0) • Pi.single d 1) A d =
      κ • toLp 2 (axisE3 ⨯₃ ofLp (stripAmbient u.map (s, if side then 1 else 0) d))) :
    cFrame G φ u T d A (s, if side then 1 else 0) ∈ planes side s := by
  have hw : ((s, if side then 1 else 0) : Point) ∈ closedStrip := by
    cases side <;> simp [closedStrip]
  obtain ⟨ξ, hξ⟩ := exists_inclusion_cField G φ u hconst hw A hA
  have h1 : cFrame G φ u T d A (s, if side then 1 else 0) =
      S.frame 0 (s, if side then 1 else 0) (Pi.single d ξ : Fibre) := by
    unfold cFrame
    rw [← hξ]
    exact tubeRead_inclusion_strip G φ u T S hTube hMap hw _
  rw [h1, hTrace side s, hZ]
  have hpt : stripMap (S.map 0) (s, if side then 1 else 0) =
      stripMap u.map (s, if side then 1 else 0) := by rw [hMap]
  have keyT : ∀ (p p' : P) (_ : p = p') (y : Fibre),
      (NativeInterface.V2.graphBranes G φ .torus).TangentAt p y ↔
        (NativeInterface.V2.graphBranes G φ .torus).TangentAt p' y := by
    intro p p' h y
    subst h
    rfl
  rw [keyT _ _ hpt]
  have hsupp := stripEdge_mem_torus G φ u hZ side rfl s
  refine (graphTangentAt_iff_exists_compatible_axis G φ .torus _ hsupp _).2
    ⟨⟨Pi.single d (κ • axisE3), ?_⟩, ?_⟩
  · change GraphAxisCompatible G φ .torus _
    intro e
    by_cases he : e = d
    · subst he
      simp [axisE3]
    · simp [Pi.single_eq_of_ne he]
  · rw [hξ, dartProj_eq_single]
    funext e
    change graphAxisAmbientVelocity (sphereProductInclusion D (stripMap u.map _))
      (Pi.single d (κ • axisE3)) e = _
    rw [graphAxisAmbientVelocity_apply']
    by_cases he : e = d
    · subst he
      rw [Pi.single_eq_same, Pi.single_eq_same, hpar, LinearMap.map_smul₂, WithLp.toLp_smul]
      rfl
    · rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne he, LinearMap.map_zero₂, WithLp.toLp_zero]

omit hconst in
theorem scalarStripAngleVector_re (θ : ℝ) : (scalarStripAngleVector θ).re = Real.cos θ := by
  rw [scalarStripAngleVector, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

omit hconst in
theorem scalarStripAngleVector_im (θ : ℝ) : (scalarStripAngleVector θ).im = -Real.sin θ := by
  rw [scalarStripAngleVector, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

/-- **The angled frame of a constant dart** of a torus pair, for an angle `θ` whose upper line is the
literal upper tangent line, and with the weight in the modal gap of `θ`. -/
theorem exists_constantAngledFrame (hX : V2.decoration X = .torus) (hY : V2.decoration Y = .torus)
    (b : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip,
      b z = roundGraphSpatialJetAt G φ (HeightGraphStripMap.ofStrip G X Y u) T z)
    (S : SpatialStripTube Iₛ (M := P) δ planes) (U : Set Jets) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (roundGraphSpatialPrincipal G φ (HeightGraphStripMap.ofStrip G X Y u)
      (roundGraphHeightPairData G φ X Y).complexStructure) (U ×ˢ Metric.ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ (roundGraphSpatialZerothResidual G φ (HeightGraphStripMap.ofStrip G X Y u)
      (roundGraphHeightPairData G φ X Y).complexStructure) (U ×ˢ Metric.ball (0 : Fibre) S.radius))
    (hBg : b ∈ boundedCompositionDomain U)
    (hTube : S.compactTube =
      roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T)
    (hMap : S.map 0 = u.map)
    (hTrace : ∀ (side : Bool) (s : ℝ)
      (x : TangentSpace Iₛ (stripMap (S.map 0) (s, if side then 1 else 0))),
      S.frame 0 (s, if side then 1 else 0) x ∈ planes side s ↔
        (NativeInterface.V2.graphBranes G φ (V2.decoration (if side then Y else X))).TangentAt
          (stripMap (S.map 0) (s, if side then 1 else 0)) x)
    (θ κ : ℝ)
    (hθ : Real.cos θ • dartRot G φ X Y ((1 : ℝ) • Pi.single d 1) (cE (input.val chordStart) d) d -
        Real.sin θ • dartRot G φ X Y ((1 : ℝ) • Pi.single d 1)
          (cF G φ X Y (input.val chordStart) d) d =
      κ • toLp 2 (axisE3 ⨯₃ ofLp (dartRot G φ X Y ((1 : ℝ) • Pi.single d 1)
        (sphereProductInclusion D (input.val chordStart)) d)))
    (hgap : ∀ k : ℤ, δ < |scalarStripModeRate k + θ|) :
    ∃ A : AngledFrame (S.spatialLinearization b U hU _ _ hG hF),
      ∀ᵐ z ∂μStrip, DartSpans S z d (A.σ z) (A.τ z) := by
  set x₀ := input.val chordStart with hx₀def
  have hx₀T : x₀ ∈ cliffordTorus D := by
    have h := input.property.1
    change x₀ ∈ V2.graphLabels G (V2.decoration X) at h
    rw [hX] at h
    exact h
  have hEin := inner_cE x₀ d
  have hFin := inner_cF G φ X Y x₀ d
  have hE0 := cE_ne_zero hx₀T d
  have hFE := heightJ_cF G φ X Y x₀ d
  obtain ⟨KR, hKR⟩ := exists_bound_tubeRead G φ u T
  have hKR0 : 0 ≤ KR := (norm_nonneg _).trans (hKR 0)
  have hmeas (f : Point → Fibre) (hf : ContDiffOn ℝ ∞ f closedStrip) :
      AEStronglyMeasurable f μStrip :=
    (hf.continuousOn.mono (fun _ h ↦ Ioo_subset_Icc_self h)).aestronglyMeasurable
      openStrip_measurable₁₀
  have hbound (A : Ambient) (z : Point) : ‖cFrame G φ u T d A z‖ ≤ KR * ‖A‖ := by
    unfold cFrame
    calc _ ≤ ‖tubeRead G φ u T z‖ * ‖dartProj d (dartRot G φ X Y (z.2 • Pi.single d 1) A)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ KR * ‖A‖ := mul_le_mul (hKR z)
          ((norm_dartProj_le d _).trans (norm_dartRot_le G φ X Y _ A)) (norm_nonneg _) hKR0
  have hsym (z : Point) (hz : z ∈ openStrip) (j : Fibre × Fibre × Fibre) :
      linearizationSymbol b (roundGraphSpatialPrincipal G φ (HeightGraphStripMap.ofStrip G X Y u)
        (roundGraphHeightPairData G φ X Y).complexStructure)
        (roundGraphSpatialZerothResidual G φ (HeightGraphStripMap.ofStrip G X Y u)
          (roundGraphHeightPairData G φ X Y).complexStructure) z j = tubeSymbol G φ u T z j := by
    unfold linearizationSymbol tubeSymbol
    rw [hJet z (Ioo_subset_Icc_self hz)]
  refine ⟨{
    σ := cFrame G φ u T d (cE x₀ d)
    τ := cFrame G φ u T d (cF G φ X Y x₀ d)
    measurable_σ := hmeas _ (contDiffOn_cFrame G φ u T d _)
    measurable_τ := hmeas _ (contDiffOn_cFrame G φ u T d _)
    angle := θ
    gap := hgap
    const := KR * ‖cE x₀ d‖ + KR * ‖cF G φ X Y x₀ d‖
    bound := Eventually.of_forall fun z ↦ add_le_add (hbound _ z) (hbound _ z)
    realized := ?_ }, ?_⟩
  · refine frameRealized_of_symbol S b U hU _ _ hG hF hBg _ _ (contDiffOn_cFrame G φ u T d _)
      (contDiffOn_cFrame G φ u T d _) (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
      (fun z hz ↦ ?_) (fun c hc s ↦ ?_)
    · rw [hsym z hz]
      exact tubeSymbol_cFrame G φ u T hconst S hTube hMap hz _ hEin
    · rw [hsym z hz]
      exact tubeSymbol_cFrame G φ u T hconst S hTube hMap hz _ hFin
    · rw [hJet z (Ioo_subset_Icc_self hz)]
      exact principal_cFrame G φ u T hconst S hTube hMap (Ioo_subset_Icc_self hz) _ hEin
    · rw [hJet z (Ioo_subset_Icc_self hz),
        principal_cFrame G φ u T hconst S hTube hMap (Ioo_subset_Icc_self hz) _ hFin, hFE,
        cFrame_neg]
    · obtain ⟨-, -, hcb⟩ := hc
      have h0 := mem_scalarStripRealLine.mp (hcb s).1
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hcb s).2
      refine ⟨?_, ?_⟩
      · have hpar : dartRot G φ X Y ((if false then (1 : ℝ) else 0) • Pi.single d 1) (cE x₀ d) d =
            (1 : ℝ) • toLp 2 (axisE3 ⨯₃ ofLp (stripAmbient u.map (s, if false then 1 else 0) d)) := by
          rw [constantDart_eq G φ u d hconst (q := (s, if false then 1 else 0)) (by simp [closedStrip])]
          simp only [Bool.false_eq_true, ↓reduceIte, zero_smul, one_smul, dartRot_zero]
          rw [cE_apply_self, sphereProductInclusion_apply']
        have hp := cFrame_mem_planes G φ u T hconst S hTube hMap hTrace false (by simpa using hX) s
          (cE x₀ d) hEin 1 hpar
        simp only [Bool.false_eq_true, ↓reduceIte] at hp
        simp only [frameField, h0, zero_smul, add_zero]
        exact Submodule.smul_mem _ _ hp
      · have hgin : inner ℝ ((x₀ d : UnitSphere) : Vec3)
            ((Real.cos θ • cE x₀ d - Real.sin θ • cF G φ X Y x₀ d) d) = 0 := by
          rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, inner_sub_right, inner_smul_right,
            inner_smul_right, hEin, hFin, mul_zero, mul_zero, sub_zero]
        have hpar : dartRot G φ X Y ((if true then (1 : ℝ) else 0) • Pi.single d 1)
            (Real.cos θ • cE x₀ d - Real.sin θ • cF G φ X Y x₀ d) d =
            κ • toLp 2 (axisE3 ⨯₃ ofLp (stripAmbient u.map (s, if true then 1 else 0) d)) := by
          rw [constantDart_eq G φ u d hconst (q := (s, if true then 1 else 0)) (by simp [closedStrip])]
          simp only [↓reduceIte, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply]
          exact hθ
        have hp := cFrame_mem_planes G φ u T hconst S hTube hMap hTrace true (by simpa using hY) s
          _ hgin κ hpar
        simp only [↓reduceIte] at hp
        have hre : (c (s, 1)).re = r * Real.cos θ := by
          rw [← hr, Complex.smul_re, scalarStripAngleVector_re, smul_eq_mul]
        have him : (c (s, 1)).im = -(r * Real.sin θ) := by
          rw [← hr, Complex.smul_im, scalarStripAngleVector_im, smul_eq_mul, mul_neg]
        have hff : frameField (cFrame G φ u T d (cE x₀ d)) (cFrame G φ u T d (cF G φ X Y x₀ d)) c
            (s, 1) = r • cFrame G φ u T d (Real.cos θ • cE x₀ d - Real.sin θ • cF G φ X Y x₀ d)
              (s, 1) := by
          rw [sub_eq_add_neg, ← neg_smul, cFrame_linear, frameField, hre, him]
          module
        rw [hff]
        exact Submodule.smul_mem _ _ hp
  · filter_upwards [ae_restrict_mem openStrip_measurable₁₀] with z hz
    exact dartSpans_cFrame G φ u T hconst S hTube hMap hz _ hEin hE0

end JainFirst.Unconditional.Polygon.Torus
