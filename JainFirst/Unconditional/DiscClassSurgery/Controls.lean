module

public import JainFirst.Native.NativeDiscFacePreglueConvergence
public import JainFirst.Floer.NativeStripUpperDiscMainComponent
public import JainFirst.Floer.HamiltonianStationaryStripCore
public import JainFirst.Floer.MinimalDiscSourceAction
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import Mathlib.Tactic

/-!
# The four geometric controls of maps uniformly close to a disc-face preglue

Let `d` be an attached disc of a chord `x` on the side `upper`, `node` a real number and
`ε n > 0` scales tending to zero. For continuous maps `g n` of the compact square whose
sup-distance to the published compactified preglue `compactifiedMap hω d node (hε n)`
tends to zero, we prove, with centres `node` and scales `ε n`:

* `hConv`: the rescaled maps converge locally uniformly on the closed half-plane to the disc
  `w ↦ d.disc (mark * w)` composed with the Cayley map (`tendstoLocallyUniformlyOn_rescaled`);
* `hAway`: uniform convergence to the stationary chord strip away from the node, in the
  distance of the compact square (`eventually_dist_chord_lt_of_away`);
* `hNeck`: small image on every scale-`ε n R₀` exterior near the node
  (`exists_neck_control`, stated for an exterior that contains both published exteriors).

The disc of the published excision theorems is marked at `1`; `rotatedDisc d` is the
reparametrization of `d.disc` by the rotation `w ↦ mark * w`. It has the same boundary label,
the same relative class (`Disc.relClass_reparametrize`) and is holomorphic for the same
structure (`Disc.IsHolomorphic.reparametrize`); its value at `1` is the chord endpoint.

Nothing here assumes a class identity, a Floer equation or a convergence of strips: the
inputs are the explicit preglue formulas and the uniform closeness of the maps.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscClassSurgery

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeDiscFacePreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

/-! ## The compactified length coordinate -/

/-- The compactifying length parameter is strictly increasing. -/
theorem stripParameter_strictMono_surgery : StrictMono stripParameter := by
  have h : StrictMono NativeInterface.V2.stripEndHomeomorph := by
    refine NativeInterface.V2.stripEndHomeomorph.continuous.strictMono_of_inj_boundedOrder ?_
      NativeInterface.V2.stripEndHomeomorph.injective
    rw [NativeInterface.V2.stripEndHomeomorph_bot, NativeInterface.V2.stripEndHomeomorph_top]
    exact Subtype.mk_le_mk.2 zero_le_one
  intro a b hab
  simpa only [NativeInterface.V2.stripEndHomeomorph_coe] using h (EReal.coe_lt_coe_iff.mpr hab)

/-- Every point of the compact length interval is an end or a finite strip parameter. -/
theorem chordInterval_trichotomy (σ : CI) :
    σ = chordStart ∨ σ = chordFinish ∨ ∃ s : ℝ, σ = stripParameter s := by
  rw [← NativeInterface.V2.stripEndHomeomorph.apply_symm_apply σ]
  generalize NativeInterface.V2.stripEndHomeomorph.symm σ = a
  induction a using EReal.rec with
  | bot => exact Or.inl NativeInterface.V2.stripEndHomeomorph_bot
  | top => exact Or.inr (Or.inl NativeInterface.V2.stripEndHomeomorph_top)
  | coe s => exact Or.inr (Or.inr ⟨s, NativeInterface.V2.stripEndHomeomorph_coe s⟩)

/-! ## Elementary coordinate facts -/

theorem sideTime_mem_Icc (upper : Bool) : sideTime upper ∈ Icc (0 : ℝ) 1 := by
  cases upper <;> simp [sideTime]

theorem sideEndpoint_val (upper : Bool) : ((sideEndpoint upper : CI) : ℝ) = sideTime upper := by
  cases upper <;> rfl

/-- The distance of a transverse parameter to the attached edge. -/
theorem dist_sideEndpoint (upper : Bool) (τ : CI) :
    dist τ (sideEndpoint upper) = |(τ : ℝ) - sideTime upper| := by
  rw [Subtype.dist_eq, Real.dist_eq, sideEndpoint_val]

/-- The imaginary part of the oriented side coordinate is the distance to the attached edge. -/
theorem abs_sideCoordinate_im (upper : Bool) (node : ℝ) (p : ℝ × ℝ) :
    |(sideCoordinate upper node p).im| = |p.2 - sideTime upper| := by
  rw [sideCoordinate_im]
  cases upper
  · simp [sideTime]
  · simp only [↓reduceIte, sideTime]
    exact abs_sub_comm _ _

/-- The rescaled point lies within `ε ‖z‖` of the attached edge in the transverse direction. -/
theorem abs_rescaledPoint_snd_sub_sideTime (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (z : ℂ) : |(rescaledPoint upper node ε z).2 - sideTime upper| ≤ ε * ‖z‖ := by
  have h : |ε * z.im| ≤ ε * ‖z‖ := by
    rw [abs_mul, abs_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left (abs_im_le_norm z) hε
  cases upper
  · simpa [rescaledPoint, sideTime] using h
  · have he : (rescaledPoint true node ε z).2 - sideTime true = -(ε * z.im) := by
      simp only [rescaledPoint, sideTime, ↓reduceIte]
      ring
    rw [he, abs_neg]
    exact h

/-- The holomorphic boundary coordinate of the published excision theorems is the rescaled
point of the preglue. -/
theorem equivRealProd_boundaryAffine (upper : Bool) (s ε : ℝ) (z : ℂ) :
    Complex.equivRealProdCLM (StripCompactness.boundaryAffine upper s ε z) =
      rescaledPoint upper s ε z := by
  cases upper
  · apply Prod.ext
    · simp [StripCompactness.boundaryAffine, rescaledPoint]
    · simp [StripCompactness.boundaryAffine, rescaledPoint]
  · apply Prod.ext
    · simp [StripCompactness.boundaryAffine, rescaledPoint]
    · simp [StripCompactness.boundaryAffine, rescaledPoint]

/-- The rescaled source maps of the excision theorems, read through the compact square. -/
theorem complexMap_comp_boundaryAffine {E H M : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M} {A : StripData form}
    {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    (upper : Bool) (s ε : ℝ) :
    u.complexMap ∘ StripCompactness.boundaryAffine upper s ε =
      fun z ↦ stripMap u.map (rescaledPoint upper s ε z) := by
  funext z
  simp only [Function.comp_apply, Strip.complexMap, equivRealProd_boundaryAffine]

/-- Scales tending to zero eventually make `ε n * R` smaller than any positive bound. -/
theorem eventually_mul_lt {ε : ℕ → ℝ} (hε₀ : Tendsto ε atTop (𝓝 0)) (R : ℝ) {c : ℝ}
    (hc : 0 < c) : ∀ᶠ n in atTop, ε n * R < c := by
  have h := hε₀.mul_const R
  rw [zero_mul] at h
  exact h.eventually_lt_const hc

/-! ## Rotation of the attached disc to the mark `1` -/

/-- Multiplication by a unit complex number, as an automorphism of the closed disc. -/
def unitRotation (m : discBoundary) : DiscAutomorphism where
  toFun z := (m : ℂ) * z
  invFun z := (m : ℂ)⁻¹ * z
  inverse := by
    have hm : ‖(m : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 m.property
    have hne : (m : ℂ) ≠ 0 := norm_pos_iff.1 (hm ▸ one_pos)
    constructor <;> intro z _ <;> simp [hne]
  interior := fun z hz ↦ mem_ball_zero_iff.2 (by
    have hm : ‖(m : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 m.property
    simpa only [norm_mul, hm, one_mul] using mem_ball_zero_iff.1 hz)
  interior_inv := fun z hz ↦ mem_ball_zero_iff.2 (by
    have hm : ‖(m : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 m.property
    simpa only [norm_mul, norm_inv, hm, inv_one, one_mul] using mem_ball_zero_iff.1 hz)
  boundary := fun z hz ↦ mem_sphere_zero_iff_norm.2 (by
    have hm : ‖(m : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 m.property
    simp only [norm_mul, hm, mem_sphere_zero_iff_norm.1 hz, mul_one])
  boundary_inv := fun z hz ↦ mem_sphere_zero_iff_norm.2 (by
    have hm : ‖(m : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 m.property
    simp only [norm_mul, norm_inv, hm, inv_one, mem_sphere_zero_iff_norm.1 hz, mul_one])
  continuous := (continuous_const.mul continuous_id).continuousOn
  continuous_inv := (continuous_const.mul continuous_id).continuousOn
  holomorphic := differentiableOn_id.const_mul _
  holomorphic_inv := differentiableOn_id.const_mul _

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {x : HamiltonianChord A L₀ L₁} {upper : Bool}

/-- The attached disc rotated so that its original mark becomes `1`: `w ↦ d.disc (mark * w)`. -/
def rotatedDisc (d : AttachedDisc x upper) : Disc I (sideBrane L₀ L₁ upper) where
  toFun w := d.disc ((d.mark : ℂ) * w)
  smooth := d.disc.smooth.comp (unitRotation d.mark).contDiffOn_closedDisc.contMDiffOn
    (unitRotation d.mark).mapsTo_closed
  boundary := d.disc.boundary.comp (unitRotation d.mark).boundary

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
theorem rotatedDisc_apply (d : AttachedDisc x upper) (w : ℂ) :
    rotatedDisc d w = d.disc ((d.mark : ℂ) * w) := rfl

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- It is the published reparametrization of the disc by the rotation. -/
theorem rotatedDisc_eq_reparametrize (d : AttachedDisc x upper) :
    rotatedDisc d = d.disc.reparametrize (unitRotation d.mark) := by
  have h : rotatedDisc d = d.disc.reparametrize (unitRotation d.mark) := rfl
  exact h

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- The rotated disc has the same relative class. -/
theorem rotatedDisc_relClass (d : AttachedDisc x upper) :
    (rotatedDisc d).relClass = d.disc.relClass := by
  rw [rotatedDisc_eq_reparametrize]
  exact Disc.relClass_reparametrize d.disc (unitRotation d.mark)

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- The rotated disc is holomorphic for every structure for which the disc is. -/
theorem rotatedDisc_isHolomorphic (d : AttachedDisc x upper)
    {J : SmoothAlmostComplexStructure I M} (hd : d.disc.IsHolomorphic J) :
    (rotatedDisc d).IsHolomorphic J := by
  rw [rotatedDisc_eq_reparametrize]
  exact hd.reparametrize (unitRotation d.mark)

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- Its value at `1` is the endpoint of the original chord on the attached side. -/
theorem rotatedDisc_one (d : AttachedDisc x upper) :
    rotatedDisc d 1 = x.val (sideEndpoint upper) := by
  rw [rotatedDisc_apply, mul_one]
  exact d.at_node

/-! ## The original Hamiltonian flow near the attached edge -/

/-- On the compact target, the flow from the side time over a short time moves every point
uniformly little. -/
theorem exists_chordFlow_side_close (hω : form.IsNondegenerate)
    (upper : Bool) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q : M, |τ - sideTime upper| < δ →
      dist (chordFlow A (sideTime upper) τ q) q < η := by
  let Φ : ℝ × M → M := fun p ↦ chordFlow A (sideTime upper) p.1 p.2
  have hΦ : Continuous Φ :=
    (chordFlow_contMDiff A hω).continuous.comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have huc : UniformContinuousOn Φ (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) :=
    (isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous hΦ.continuousOn
  obtain ⟨δ, hδ, hcontrol⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  refine ⟨δ, hδ, fun τ hτ q hq ↦ ?_⟩
  have hd : dist (τ, q) (sideTime upper, q) < δ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
    exact hq
  have h := hcontrol (τ, q) ⟨hτ, mem_univ _⟩ (sideTime upper, q)
    ⟨sideTime_mem_Icc upper, mem_univ _⟩ hd
  simpa only [Φ, chordFlow_self] using h

/-! ## The four controls -/

/-- **`hConv`.** Maps uniformly close to the preglues at scales tending to zero converge after
rescaling, locally uniformly on the closed half-plane, to the rotated disc composed with the
Cayley map. -/
theorem tendstoLocallyUniformlyOn_rescaled (hω : form.IsNondegenerate)
    (d : AttachedDisc x upper) (node : ℝ) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (g : ℕ → C(Square, M))
    (hclose : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ p : Square,
      dist (g n p) (compactifiedMap hω d node (hε n) p) < η) :
    TendstoLocallyUniformlyOn (fun n z ↦ stripMap (g n) (rescaledPoint upper node (ε n) z))
      (fun z ↦ rotatedDisc d (standardCayley z)) atTop upperHalfPlane := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro η hη z₀ _
  obtain ⟨δ, hδ, hflow⟩ := exists_chordFlow_side_close (A := A) hω upper (half_pos hη)
  refine ⟨upperHalfPlane ∩ ball z₀ 1, inter_mem_nhdsWithin _ (ball_mem_nhds z₀ one_pos), ?_⟩
  filter_upwards [hclose (η / 2) (half_pos hη),
    eventually_mul_lt hε₀ (‖z₀‖ + 1) (lt_min (by norm_num : (0 : ℝ) < 1 / 8) hδ)]
    with n hn hsmall z hz
  have hzR : ‖z‖ ≤ ‖z₀‖ + 1 := by
    have h₁ := norm_le_insert' z z₀
    have h₂ : ‖z - z₀‖ < 1 := by
      rw [← dist_eq_norm]
      exact mem_ball.1 hz.2
    linarith
  have hεz : ε n * ‖z‖ < min (1 / 8) δ :=
    (mul_le_mul_of_nonneg_left hzR (hε n).le).trans_lt hsmall
  have hcore : ‖(ε n : ℂ) * z‖ ≤ 1 / 8 := by
    rw [norm_mul, Complex.norm_of_nonneg (hε n).le]
    exact (hεz.trans_le (min_le_left _ _)).le
  have hmem := rescaledPoint_mem_closedStrip upper node (hε n) hz.1 hcore
  have hpre : stripMap (compactifiedMap hω d node (hε n)) (rescaledPoint upper node (ε n) z) =
      chordFlow A (sideTime upper) (rescaledPoint upper node (ε n) z).2
        (d.disc ((d.mark : ℂ) * standardCayley z)) := by
    rw [compactifiedMap_stripMap hω d node (hε n) hmem]
    unfold physicalMap markedDiscMap
    rw [discCoordinate_rescaled_core upper node (hε n) z hcore]
  have h₁ : dist (chordFlow A (sideTime upper) (rescaledPoint upper node (ε n) z).2
      (d.disc ((d.mark : ℂ) * standardCayley z))) (d.disc ((d.mark : ℂ) * standardCayley z)) <
      η / 2 :=
    hflow _ hmem _ ((abs_rescaledPoint_snd_sub_sideTime upper node (hε n).le z).trans_lt
      (hεz.trans_le (min_le_right _ _)))
  have h₂ : dist (stripMap (g n) (rescaledPoint upper node (ε n) z))
      (stripMap (compactifiedMap hω d node (hε n)) (rescaledPoint upper node (ε n) z)) < η / 2 :=
    hn (stripParameter (rescaledPoint upper node (ε n) z).1,
      chordParameter (rescaledPoint upper node (ε n) z).2)
  show dist (rotatedDisc d (standardCayley z))
    (stripMap (g n) (rescaledPoint upper node (ε n) z)) < η
  rw [rotatedDisc_apply]
  calc
    dist (d.disc ((d.mark : ℂ) * standardCayley z))
        (stripMap (g n) (rescaledPoint upper node (ε n) z))
        ≤ dist (d.disc ((d.mark : ℂ) * standardCayley z))
            (stripMap (compactifiedMap hω d node (hε n)) (rescaledPoint upper node (ε n) z)) +
          dist (stripMap (compactifiedMap hω d node (hε n)) (rescaledPoint upper node (ε n) z))
            (stripMap (g n) (rescaledPoint upper node (ε n) z)) := dist_triangle _ _ _
    _ < η / 2 + η / 2 := by
        rw [hpre]
        refine add_lt_add ?_ ?_
        · rw [dist_comm]
          exact h₁
        · rw [dist_comm, ← hpre]
          exact h₂
    _ = η := add_halves η

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- **`hNode`.** The stationary chord strip at the node on the attached edge is the value of the
rotated disc at `1`. -/
theorem chordStationaryStrip_node (d : AttachedDisc x upper) (node : ℝ) :
    (chordStationaryStrip A x).map (stripParameter node, sideEndpoint upper) =
      rotatedDisc d 1 := by
  rw [rotatedDisc_one]
  rfl

/-- **`hAway`.** Away from the node, in the distance of the compact square, maps uniformly close
to the preglues converge uniformly to the stationary chord strip. -/
theorem eventually_dist_chord_lt_of_away (hω : form.IsNondegenerate)
    (d : AttachedDisc x upper) (node : ℝ) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (g : ℕ → C(Square, M))
    (hclose : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ p : Square,
      dist (g n p) (compactifiedMap hω d node (hε n) p) < η) :
    ∀ ρ > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ z : Square,
      ρ ≤ dist z (stripParameter node, sideEndpoint upper) → dist (g n z) (x.val z.2) < η := by
  intro ρ hρ η hη
  obtain ⟨δ₀, hδ₀, hcont⟩ :=
    Metric.continuousAt_iff.1 continuous_stripParameter.continuousAt ρ hρ
  have hr : 0 < min ρ δ₀ := lt_min hρ hδ₀
  let region : Set (ℝ × ℝ) :=
    {p | p ∈ closedStrip ∧ min ρ δ₀ ≤ ‖sideCoordinate upper node p‖}
  have hU := physicalMap_tendstoUniformlyOn hω d node hr (region := region)
    (fun p hp ↦ hp.1) (fun p hp ↦ hp.2)
  have hεw : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε₀, Eventually.of_forall hε⟩
  filter_upwards [hεw.eventually (Metric.tendstoUniformlyOn_iff.mp hU (η / 2) (half_pos hη)),
    hclose (η / 2) (half_pos hη)] with n hUn hcn z hz
  obtain ⟨σ, τ⟩ := z
  have hgpre := hcn (σ, τ)
  rcases chordInterval_trichotomy σ with hσ | hσ | ⟨s, hσ⟩
  · subst hσ
    rw [compactifiedMap_atOutput hω d node (hε n) τ] at hgpre
    exact hgpre.trans (half_lt_self hη)
  · subst hσ
    rw [compactifiedMap_atInput hω d node (hε n) τ] at hgpre
    exact hgpre.trans (half_lt_self hη)
  · subst hσ
    have hp : ((s, (τ : ℝ)) : ℝ × ℝ) ∈ closedStrip := τ.property
    have hτ : chordParameter (τ : ℝ) = τ := Set.projIcc_val zero_le_one τ
    have hreg : ((s, (τ : ℝ)) : ℝ × ℝ) ∈ region := by
      refine ⟨hp, ?_⟩
      rw [Prod.dist_eq, le_max_iff] at hz
      rcases hz with hz | hz
      · have hfar : δ₀ ≤ |s - node| := by
          by_contra hlt
          have h := hcont (x := s) (by rw [Real.dist_eq]; exact not_le.1 hlt)
          have hz' : ρ ≤ dist (stripParameter s) (stripParameter node) := hz
          exact (not_le.2 h) hz'
        exact (min_le_right _ _).trans (hfar.trans
          (abs_longitudinal_le_norm_sideCoordinate upper node (s, (τ : ℝ))))
      · have hz' : ρ ≤ dist τ (sideEndpoint upper) := hz
        rw [dist_sideEndpoint] at hz'
        have hi := abs_im_le_norm (sideCoordinate upper node (s, (τ : ℝ)))
        rw [abs_sideCoordinate_im] at hi
        exact (min_le_left _ _).trans (hz'.trans hi)
    have hpre : compactifiedMap hω d node (hε n) (stripParameter s, τ) =
        physicalMap d node (ε n) (s, (τ : ℝ)) := by
      have h := compactifiedMap_stripMap hω d node (hε n) hp
      simpa only [stripMap, hτ] using h
    have hU' : dist (x.val τ) (physicalMap d node (ε n) (s, (τ : ℝ))) < η / 2 := by
      have h := hUn _ hreg
      simpa only [hτ] using h
    rw [hpre] at hgpre
    calc
      dist (g n (stripParameter s, τ)) (x.val (stripParameter s, τ).2)
          ≤ dist (g n (stripParameter s, τ)) (physicalMap d node (ε n) (s, (τ : ℝ))) +
            dist (physicalMap d node (ε n) (s, (τ : ℝ))) (x.val τ) := dist_triangle _ _ _
      _ < η / 2 + η / 2 := by
          rw [dist_comm (physicalMap d node (ε n) (s, (τ : ℝ)))]
          exact add_lt_add hgpre hU'
      _ = η := add_halves η

/-- An exterior of the node at scale `a` and radius `R`: points left or right of the scaled
window, or transversally at least `a * R` from the attached edge. Both published exteriors
`nativeLowerDiscExterior` and `nativeUpperDiscExterior` lie in it (for `a * R ≤ 1`). -/
def sideExterior (upper : Bool) (node a R : ℝ) : Set Square :=
  {z | z.1 ≤ stripParameter (node - a * R) ∨ stripParameter (node + a * R) ≤ z.1 ∨
    a * R ≤ |(z.2 : ℝ) - sideTime upper|}

theorem nativeLowerDiscExterior_subset_sideExterior {node a R : ℝ} (h₀ : 0 ≤ a * R)
    (h₁ : a * R ≤ 1) : nativeLowerDiscExterior node a R ⊆ sideExterior false node a R := by
  intro z hz
  rcases hz with (hz | hz) | hz
  · exact Or.inl hz.1
  · exact Or.inr (Or.inl hz.1)
  · refine Or.inr (Or.inr ?_)
    have hc' : chordParameter (a * R) = ⟨a * R, h₀, h₁⟩ :=
      Set.projIcc_of_mem zero_le_one ⟨h₀, h₁⟩
    have hc : ((chordParameter (a * R) : CI) : ℝ) = a * R := by
      rw [hc']
    have hle : a * R ≤ (z.2 : ℝ) := by
      have h := (Subtype.coe_le_coe.2 hz.2 : ((chordParameter (a * R) : CI) : ℝ) ≤ z.2)
      rwa [hc] at h
    simp only [sideTime, Bool.false_eq_true, ↓reduceIte, sub_zero]
    exact hle.trans (le_abs_self _)

theorem nativeUpperDiscExterior_subset_sideExterior {node a R : ℝ} (h₀ : 0 ≤ a * R)
    (h₁ : a * R ≤ 1) : nativeUpperDiscExterior node a R ⊆ sideExterior true node a R := by
  intro z hz
  rcases hz with (hz | hz) | hz
  · exact Or.inl hz.1
  · exact Or.inr (Or.inl hz.1)
  · refine Or.inr (Or.inr ?_)
    have hmem : 1 - a * R ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hc' : chordParameter (1 - a * R) = ⟨1 - a * R, hmem⟩ :=
      Set.projIcc_of_mem zero_le_one hmem
    have hc : ((chordParameter (1 - a * R) : CI) : ℝ) = 1 - a * R := by
      rw [hc']
    have hle : (z.2 : ℝ) ≤ 1 - a * R := by
      have h := (Subtype.coe_le_coe.2 hz.2 : (z.2 : ℝ) ≤ ((chordParameter (1 - a * R) : CI) : ℝ))
      rwa [hc] at h
    simp only [sideTime, ↓reduceIte]
    rw [abs_sub_comm]
    exact (by linarith : a * R ≤ 1 - (z.2 : ℝ)).trans (le_abs_self _)

/-- On the exterior, the side coordinate of every finite point is at least `a * R`. -/
theorem le_norm_sideCoordinate_of_mem_sideExterior {upper : Bool} {node a R s : ℝ} {τ : CI}
    (hz : (stripParameter s, τ) ∈ sideExterior upper node a R) :
    a * R ≤ ‖sideCoordinate upper node (s, (τ : ℝ))‖ := by
  rcases hz with hz | hz | hz
  · have hs : s ≤ node - a * R := stripParameter_strictMono_surgery.le_iff_le.1 hz
    have h : a * R ≤ |s - node| := by
      rw [abs_sub_comm]
      exact (by linarith : a * R ≤ node - s).trans (le_abs_self _)
    exact h.trans (abs_longitudinal_le_norm_sideCoordinate upper node (s, (τ : ℝ)))
  · have hs : node + a * R ≤ s := stripParameter_strictMono_surgery.le_iff_le.1 hz
    have h : a * R ≤ |s - node| := (by linarith : a * R ≤ s - node).trans (le_abs_self _)
    exact h.trans (abs_longitudinal_le_norm_sideCoordinate upper node (s, (τ : ℝ)))
  · have hi := abs_im_le_norm (sideCoordinate upper node (s, (τ : ℝ)))
    rw [abs_sideCoordinate_im] at hi
    exact hz.trans hi

/-- **`hNeck`.** For every `η > 0` there are `ρ, R₀ > 0` such that eventually every point of the
scale-`ε n` exterior of radius `R₀` within `ρ` of the node is mapped within `η` of the chord
endpoint, which is the value of the rotated disc at `1`. -/
theorem exists_neck_control (hω : form.IsNondegenerate)
    (d : AttachedDisc x upper) (node : ℝ) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (g : ℕ → C(Square, M))
    (hclose : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ p : Square,
      dist (g n p) (compactifiedMap hω d node (hε n) p) < η) :
    ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ sideExterior upper node (ε n) R₀,
        dist z (stripParameter node, sideEndpoint upper) < ρ →
          dist (g n z) (x.val (sideEndpoint upper)) < η := by
  intro η hη
  have hη3 : 0 < η / 3 := by positivity
  have hm : ‖(d.mark : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 d.mark.property
  have hmclosed : (d.mark : ℂ) ∈ closedDisc := mem_closedBall_zero_iff.mpr hm.le
  have huc : UniformContinuousOn d.disc closedDisc :=
    (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous
      d.disc.smooth.continuousOn
  obtain ⟨δ₁, hδ₁, hdisc⟩ := Metric.uniformContinuousOn_iff.mp huc (η / 3) hη3
  obtain ⟨δ₂, hδ₂, hflow⟩ := exists_chordFlow_side_close (A := A) hω upper hη3
  refine ⟨δ₂, hδ₂, 4 / δ₁, by positivity, ?_⟩
  filter_upwards [hclose (η / 3) hη3] with n hcn z hz hzρ
  obtain ⟨σ, τ⟩ := z
  have hτδ : |(τ : ℝ) - sideTime upper| < δ₂ := by
    rw [← dist_sideEndpoint]
    rw [Prod.dist_eq] at hzρ
    exact (le_max_right _ _).trans_lt hzρ
  -- the preglue near the node is close to the chord endpoint
  have hpre : dist (compactifiedMap hω d node (hε n) (σ, τ)) (x.val (sideEndpoint upper)) <
      2 * (η / 3) := by
    have hend : dist (x.val τ) (x.val (sideEndpoint upper)) < η / 3 := by
      have h := hflow τ τ.property (x.val (sideEndpoint upper)) hτδ
      rwa [chordFlow_from_side A hω x upper τ] at h
    rcases chordInterval_trichotomy σ with hσ | hσ | ⟨s, hσ⟩
    · subst hσ
      rw [compactifiedMap_atOutput hω d node (hε n) τ]
      linarith
    · subst hσ
      rw [compactifiedMap_atInput hω d node (hε n) τ]
      linarith
    · subst hσ
      have hp : ((s, (τ : ℝ)) : ℝ × ℝ) ∈ closedStrip := τ.property
      have hτ : chordParameter (τ : ℝ) = τ := Set.projIcc_val zero_le_one τ
      have hread : compactifiedMap hω d node (hε n) (stripParameter s, τ) =
          physicalMap d node (ε n) (s, (τ : ℝ)) := by
        have h := compactifiedMap_stripMap hω d node (hε n) hp
        simpa only [stripMap, hτ] using h
      rw [hread]
      have hr : 0 < ε n * (4 / δ₁) := by have := hε n; positivity
      have hcoord := discCoordinate_norm_sub_one_le upper node (hε n) hr hp
        (le_norm_sideCoordinate_of_mem_sideExterior hz)
      have hsmall : 2 * ε n / (ε n * (4 / δ₁)) < δ₁ := by
        rw [div_lt_iff₀ hr]
        have ht : δ₁ * (4 / δ₁) = 4 := mul_div_cancel₀ 4 hδ₁.ne'
        have he : δ₁ * (ε n * (4 / δ₁)) = 4 * ε n := by
          calc δ₁ * (ε n * (4 / δ₁)) = ε n * (δ₁ * (4 / δ₁)) := by ring
            _ = 4 * ε n := by rw [ht]; ring
        rw [he]
        linarith [hε n]
      obtain ⟨w, hw⟩ : ∃ w : ℂ, w = discCoordinate upper node (ε n) (s, (τ : ℝ)) := ⟨_, rfl⟩
      rw [← hw] at hcoord
      have hwmem : (d.mark : ℂ) * w ∈ closedDisc := by
        rw [closedDisc, mem_closedBall_zero_iff, norm_mul, hm, one_mul, hw]
        exact discCoordinate_norm_le_one upper node (hε n) hp
      have hdw : dist (d.mark : ℂ) ((d.mark : ℂ) * w) < δ₁ := by
        rw [dist_eq_norm, show (d.mark : ℂ) - (d.mark : ℂ) * w = (d.mark : ℂ) * (1 - w) by ring,
          norm_mul, hm, one_mul, norm_sub_rev]
        exact hcoord.trans_lt hsmall
      have hq : dist (d.disc (d.mark : ℂ)) (d.disc ((d.mark : ℂ) * w)) < η / 3 :=
        hdisc _ hmclosed _ hwmem hdw
      rw [d.at_node] at hq
      have hfl := hflow τ τ.property (d.disc ((d.mark : ℂ) * w)) hτδ
      have hphys : physicalMap d node (ε n) (s, (τ : ℝ)) =
          chordFlow A (sideTime upper) (τ : ℝ) (d.disc ((d.mark : ℂ) * w)) := by
        rw [hw]
        rfl
      rw [hphys]
      calc
        dist (chordFlow A (sideTime upper) (τ : ℝ) (d.disc ((d.mark : ℂ) * w)))
            (x.val (sideEndpoint upper))
            ≤ dist (chordFlow A (sideTime upper) (τ : ℝ) (d.disc ((d.mark : ℂ) * w)))
                (d.disc ((d.mark : ℂ) * w)) +
              dist (d.disc ((d.mark : ℂ) * w)) (x.val (sideEndpoint upper)) :=
            dist_triangle _ _ _
        _ < η / 3 + η / 3 := by
            rw [dist_comm (d.disc ((d.mark : ℂ) * w))]
            exact add_lt_add hfl hq
        _ = 2 * (η / 3) := by ring
  have hg := hcn (σ, τ)
  calc
    dist (g n (σ, τ)) (x.val (sideEndpoint upper))
        ≤ dist (g n (σ, τ)) (compactifiedMap hω d node (hε n) (σ, τ)) +
          dist (compactifiedMap hω d node (hε n) (σ, τ)) (x.val (sideEndpoint upper)) :=
        dist_triangle _ _ _
    _ < η / 3 + 2 * (η / 3) := add_lt_add hg hpre
    _ = η := by ring

end JainFirst.Unconditional.DiscClassSurgery
