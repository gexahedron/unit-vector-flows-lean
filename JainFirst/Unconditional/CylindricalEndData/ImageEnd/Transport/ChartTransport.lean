module

public import JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity

/-!
# Transport of realized strip charts along a pointwise family of maps (agent `ift`, package FT, generic core)

Plan: `research/agents/cyl_end_data/image_end/survey/PLAN.md` (§4, row FT). Nothing here mentions the image ends: for
two strip data `A`, `A'` on an arbitrary manifold, a jointly smooth family `ψ : ℝ → M → M` of injective maps with
derivative equivalences `e t z : T_z M ≃ T_{ψ t z} M`, and a map transform `Φ` acting on compactified strips by
`stripMap (Φ m) w = ψ w.2 (stripMap m w)` on the closed strip, a realized chart `c` of a strip of `A'` is carried to a
realized chart of `A`:

* the same planes, region, dense core and **literally the same section map**;
* the maps `Φ ∘ c.map` and the frames `c.frame b w ∘ (e w.2 _)⁻¹`.

The clauses of `StripSectionChart.SectionRealized` are checked from: the residual identity
`stripResidual A (Φ m) w = e w.2 _ (stripResidual A' m w)` (smooth `m`, open strip), the boundary tangent
correspondences at the times `0` and `1`, and a two-sided bound `K` on `e t` for `t ∈ [0, 1]` (the comparison constant
of the frames becomes `C * K`). Regularity (`ActualStripStateRegular`) follows at the same core point.

The final-frame instances in both directions are in `Generic.lean`.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

local notation "Square" => ChordInterval × ChordInterval
local notation "S" => 𝓘(ℝ, ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- Brane tangency depends only on the point and on the vector read in the model space. -/
theorem braneData_tangentAt_congr (b : BraneData I M) {z z' : M} (hz : z = z') {v v' : E}
    (hv : v = v') : b.TangentAt z v ↔ b.TangentAt z' v' := by
  subst hz
  subst hv
  rfl

/-- The value of a differential, read in the model space, depends only on the point. -/
theorem mfderiv_apply_congr_point (f : M → M) {z z' : M} (hz : z = z') (a : E) :
    (mfderiv I I f z a : E) = mfderiv I I f z' a := by
  subst hz
  rfl

section Transport

variable {A A' : StripData form} {L₀ L₁ L₀' L₁' : Set M}
  {x y : HamiltonianChord A L₀ L₁} {x' y' : HamiltonianChord A' L₀' L₁'}
  (ψ : ℝ → M → M) (e : ∀ (t : ℝ) (z : M), TangentSpace I z ≃L[ℝ] TangentSpace I (ψ t z))
  (Φ : C(Square, M) → C(Square, M))
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ}

/-- **The transported chart.** Same planes, region, core and section map; maps `Φ ∘ c.map`; frames
`c.frame b w ∘ (e w.2 _)⁻¹` (read at the physical point `ψ w.2 (stripMap (c.map b) w)`). -/
def transportChart (c : StripSectionChart A' x' y' p δ) : StripSectionChart A x y p δ where
  planes := c.planes
  region := c.region
  core := c.core
  map b := Φ (c.map b)
  frame b w := (tangentSpaceCast I (stripMap (Φ (c.map b)) w) (ψ w.2 (stripMap (c.map b) w))).trans
    ((e w.2 (stripMap (c.map b) w)).symm.trans (c.frame b w))
  sectionMap := c.sectionMap

theorem transportChart_frame_apply (c : StripSectionChart A' x' y' p δ) (b) (w : ℝ × ℝ)
    (v : TangentSpace I (stripMap (Φ (c.map b)) w)) :
    (transportChart (x := x) (y := y) ψ e Φ c).frame b w v =
      c.frame b w ((e w.2 (stripMap (c.map b) w)).symm v) := rfl

theorem transportChart_frame_symm_apply (c : StripSectionChart A' x' y' p δ) (b) (w : ℝ × ℝ) (a : E) :
    ((transportChart (x := x) (y := y) ψ e Φ c).frame b w).symm a =
      (show E from e w.2 (stripMap (c.map b) w) ((c.frame b w).symm a)) := rfl

/-- **The transported chart is realized.** -/
theorem transportChart_sectionRealized (lower upper lower' upper' : BraneData I M)
    (hψ : ContMDiff (𝓘(ℝ).prod I) I ∞ (uncurry ψ))
    (hinj : ∀ t, Injective (ψ t))
    (he : ∀ t z (v : TangentSpace I z), e t z v = mfderiv I I (ψ t) z v)
    (hΦ : ∀ m : C(Square, M), ∀ w ∈ closedStrip, stripMap (Φ m) w = ψ w.2 (stripMap m w))
    (hres : ∀ m : C(Square, M), ContMDiffOn S I ∞ (stripMap m) closedStrip → ∀ w ∈ openStrip,
      (stripResidual A (Φ m) w : E) = e w.2 (stripMap m w) (stripResidual A' m w))
    (hlow : ∀ z (v : TangentSpace I z), lower'.TangentAt z v ↔ lower.TangentAt (ψ 0 z) (e 0 z v))
    (hup : ∀ z (v : TangentSpace I z), upper'.TangentAt z v ↔ upper.TangentAt (ψ 1 z) (e 1 z v))
    {K : ℝ} (hK : 0 < K)
    (hnorm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z (v : TangentSpace I z),
      ‖tangentSpaceCastModel I (ψ t z) (e t z v)‖ ≤ K * ‖tangentSpaceCastModel I z v‖ ∧
        ‖tangentSpaceCastModel I z v‖ ≤ K * ‖tangentSpaceCastModel I (ψ t z) (e t z v)‖)
    (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁)
    (c : StripSectionChart A' x' y' p δ) (hc : c.SectionRealized A' x' y' lower' upper') :
    (transportChart (x := x) (y := y) ψ e Φ c).SectionRealized A x y lower upper := by
  obtain ⟨-, -, hp, hδ, hopen, hcore, hdense, hsmooth, ⟨jets, hjets, value, tube, r, hr, hval, hcoreJet,
    htube, hmap, hinjT⟩, hresC, hlowC, hupC, htrace, hder, C, hC, hCb⟩ := hc
  have hψt (t : ℝ) : ContMDiff I I ∞ (ψ t) :=
    hψ.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
  have hsnd : ContMDiff S 𝓘(ℝ) ∞ (fun w : ℝ × ℝ ↦ w.2) := contDiff_snd.contMDiff
  have hsmoothΦ (m : C(Square, M)) (hm : ContMDiffOn S I ∞ (stripMap m) closedStrip) :
      ContMDiffOn S I ∞ (stripMap (Φ m)) closedStrip :=
    (hψ.comp_contMDiffOn (hsnd.contMDiffOn.prodMk hm)).congr fun w hw ↦ hΦ m w hw
  refine ⟨hL₀, hL₁, hp, hδ, hopen, hcore, hdense, hsmooth,
    ⟨jets, hjets, value, fun q ↦ ψ q.2.1.im (tube q), r, hr, hval, hcoreJet, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, htrace, ?_, C * K, mul_pos hC hK, ?_⟩
  · -- the transported tube is smooth
    have him : ContMDiff 𝓘(ℝ, (Fin 0 → ℝ) × ℂ × E) 𝓘(ℝ) ∞
        (fun q : (Fin 0 → ℝ) × ℂ × E ↦ q.2.1.im) :=
      (Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).contMDiff
    exact hψ.comp_contMDiffOn (him.contMDiffOn.prodMk htube)
  · -- the transported maps are read by the transported tube
    intro b hb w
    obtain ⟨h₁, h₂⟩ := hmap b hb w
    refine ⟨h₁, ?_⟩
    change stripMap (Φ (c.map b)) ((w : ℂ).re, (w : ℂ).im) = ψ (w : ℂ).im (tube _)
    rw [hΦ _ _ w.2]
    exact congrArg (ψ (w : ℂ).im) h₂
  · -- fibrewise injectivity
    intro b hb w hw
    exact (hinj w.im).comp_injOn (hinjT b hb w hw)
  · -- smoothness of core maps and the residual identity
    intro b hb
    obtain ⟨hsm, hae⟩ := hresC b hb
    refine ⟨hsmoothΦ _ hsm, ?_⟩
    filter_upwards [hae, ae_restrict_mem ((isOpen_Ioo.preimage continuous_snd).measurableSet)]
      with w hw hwS
    refine hw.trans ?_
    congr 1
    change c.frame b w (stripResidual A' (c.map b) w) =
      c.frame b w ((e w.2 (stripMap (c.map b) w)).symm (stripResidual A (Φ (c.map b)) w))
    refine congrArg (c.frame b w) ?_
    rw [show (stripResidual A (Φ (c.map b)) w : E) =
        e w.2 (stripMap (c.map b) w) (stripResidual A' (c.map b) w) from hres _ hsm w hwS]
    exact ((e w.2 (stripMap (c.map b) w)).symm_apply_apply _).symm
  · -- the lower boundary tangents
    intro b hb s v
    have hw : ((s, 0) : ℝ × ℝ) ∈ closedStrip := by simp
    refine (hlowC b hb s _).trans ((hlow _ _).trans (braneData_tangentAt_congr lower
      (hΦ (c.map b) (s, 0) hw).symm ?_))
    exact (e 0 (stripMap (c.map b) (s, 0))).apply_symm_apply v
  · -- the upper boundary tangents
    intro b hb s v
    have hw : ((s, 1) : ℝ × ℝ) ∈ closedStrip := by simp
    refine (hupC b hb s _).trans ((hup _ _).trans (braneData_tangentAt_congr upper
      (hΦ (c.map b) (s, 1) hw).symm ?_))
    exact (e 1 (stripMap (c.map b) (s, 1))).apply_symm_apply v
  · -- the derivative clause, by the chain rule through `ψ w.2`
    intro b hb ξ v hξ hv w hw
    have h := hder b hb ξ v hξ hv w hw
    have hfeq : (fun t : ℝ ↦ stripMap (Φ (c.map (b + t • v))) w) =ᶠ[𝓝 (0 : ℝ)]
        (ψ w.2 ∘ fun t : ℝ ↦ stripMap (c.map (b + t • v)) w) :=
      Filter.Eventually.of_forall fun t ↦ hΦ _ w hw
    refine HasMFDerivAt.congr_of_eventuallyEq_abuse ?_ hfeq
    have hcomp := HasMFDerivAt.comp (0 : ℝ)
      (((hψt w.2) (stripMap (c.map (b + (0 : ℝ) • v)) w)).mdifferentiableAt (by simp)).hasMFDerivAt h
    refine hcomp.congr_mfderiv ?_
    have h0 : b + (0 : ℝ) • v = b := by rw [zero_smul, add_zero]
    apply ContinuousLinearMap.ext
    intro τ
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      map_smul]
    congr 1
    rw [transportChart_frame_symm_apply]
    refine (mfderiv_apply_congr_point (ψ w.2) (congrArg (fun b' ↦ stripMap (c.map b') w) h0) _).trans ?_
    exact (he _ _ _).symm
  · -- the comparison constant `C * K`
    intro b hb w hw v
    let z := stripMap (c.map b) w
    let a : TangentSpace I z := (e w.2 z).symm v
    have hz : tangentSpaceCastModel I (stripMap (Φ (c.map b)) w) v =
        tangentSpaceCastModel I (ψ w.2 z) (e w.2 z a) := by
      rw [show e w.2 z a = v from (e w.2 z).apply_symm_apply v]
      rfl
    obtain ⟨h₁, h₂⟩ := hCb b hb w hw a
    obtain ⟨k₁, k₂⟩ := hnorm w.2 hw z a
    change ‖c.frame b w a‖ ≤ C * K * ‖tangentSpaceCastModel I (stripMap (Φ (c.map b)) w) v‖ ∧
      ‖tangentSpaceCastModel I (stripMap (Φ (c.map b)) w) v‖ ≤ C * K * ‖c.frame b w a‖
    rw [hz]
    constructor
    · calc ‖c.frame b w a‖ ≤ C * ‖tangentSpaceCastModel I z a‖ := h₁
        _ ≤ C * (K * ‖tangentSpaceCastModel I (ψ w.2 z) (e w.2 z a)‖) :=
          mul_le_mul_of_nonneg_left k₂ hC.le
        _ = C * K * ‖tangentSpaceCastModel I (ψ w.2 z) (e w.2 z a)‖ := by ring
    · calc ‖tangentSpaceCastModel I (ψ w.2 z) (e w.2 z a)‖ ≤ K * ‖tangentSpaceCastModel I z a‖ := k₁
        _ ≤ K * (C * ‖c.frame b w a‖) := mul_le_mul_of_nonneg_left h₂ hK.le
        _ = C * K * ‖c.frame b w a‖ := by ring

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Regularity is transported with the chart.** If a strip `v` of `A'` is regular in a realized chart and
`Φ v.map = u.map`, then `u` is regular in the transported chart, at the same core point. -/
theorem actualStripStateRegular_of_transport (lower upper lower' upper' : BraneData I M)
    (hψ : ContMDiff (𝓘(ℝ).prod I) I ∞ (uncurry ψ))
    (hinj : ∀ t, Injective (ψ t))
    (he : ∀ t z (v : TangentSpace I z), e t z v = mfderiv I I (ψ t) z v)
    (hΦ : ∀ m : C(Square, M), ∀ w ∈ closedStrip, stripMap (Φ m) w = ψ w.2 (stripMap m w))
    (hres : ∀ m : C(Square, M), ContMDiffOn S I ∞ (stripMap m) closedStrip → ∀ w ∈ openStrip,
      (stripResidual A (Φ m) w : E) = e w.2 (stripMap m w) (stripResidual A' m w))
    (hlow : ∀ z (v : TangentSpace I z), lower'.TangentAt z v ↔ lower.TangentAt (ψ 0 z) (e 0 z v))
    (hup : ∀ z (v : TangentSpace I z), upper'.TangentAt z v ↔ upper.TangentAt (ψ 1 z) (e 1 z v))
    {K : ℝ} (hK : 0 < K)
    (hnorm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z (v : TangentSpace I z),
      ‖tangentSpaceCastModel I (ψ t z) (e t z v)‖ ≤ K * ‖tangentSpaceCastModel I z v‖ ∧
        ‖tangentSpaceCastModel I z v‖ ≤ K * ‖tangentSpaceCastModel I (ψ t z) (e t z v)‖)
    (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁)
    (u : Strip A x y) (v : Strip A' x' y') (huv : Φ v.map = u.map)
    (hreg : ActualStripStateRegular lower' upper' δ v) :
    ActualStripStateRegular lower upper δ u := by
  obtain ⟨c, hc, b, hb, hmap, hzero, hsurj⟩ := hreg
  exact ⟨transportChart ψ e Φ c,
    transportChart_sectionRealized ψ e Φ lower upper lower' upper' hψ hinj he hΦ hres hlow hup hK hnorm
      hL₀ hL₁ c hc,
    b, hb, (congrArg Φ hmap).trans huv, hzero, hsurj⟩

end Transport

end JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport
