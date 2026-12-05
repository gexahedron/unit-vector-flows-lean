module

public import JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.BridgeSupport
import all JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity

/-!
# Chart independence of surjectivity with a Hamiltonian term (package O4)

`spatialChartIndependenceH : SpatialChartIndependenceH` (the frozen statement of
`StageGluing/BaseCorrection/Interfaces.lean`): for a strip datum `A` with an **arbitrary** Hamiltonian, an isometric
smooth ambient map `i`, an ambient extension `Jt` of the complex structure and an ambient extension `X` of the
Hamiltonian vector field along `i` (both `C¹` at the points of `i(M)`), regularity of a strip `u` in **some** realized
chart (`ActualStripStateRegular lower upper δ u`) gives surjectivity of the derivative at `0` of **every** realized
spatial-tube section chart of `u` whose derivative there is Fredholm.

The proof is the proof of `surjective_linearization_of_actualStripStateRegular`
(`CylindricalRegularity/Conjugacy/Bridge.lean:100–392`) with three substitutions:

* the **target tube** is a `RealTube` of the target chart with the global identity of its fibre derivative at the
  centre state `0` on the closed strip (package O3, `spatialTubeRealTube`), in place of the `selectionTube` of the
  fixed-boundary selection and its frame `Fr.matrix`;
* the **Hamiltonian term** is carried by the `H`-versions of the residual calculus (packages O1/O2:
  `RealTube.ambient_stripResidualH`, `RealTube.fderiv_sectionMap_aeH`, `tubeResidualH_derivative_conjugate`), read on
  both tubes (the target at the state `0`, coordinate `0`);
* the **gauge bounds** come from `sr_norm` of both realized charts (`norm_vertical_le_of_frame_identity`), and the
  **boundary planes** from `sr_lower`/`sr_upper` of both charts.

The closure is `surjective_of_denseSpan_intertwining_of_isFredholm` (`Conjugacy/Transfer.lean:55`), as in the original.

* `surjective_of_actualStripStateRegular_of_realTube`: the generic bridge, for any realized target chart `c₂` whose
  centre `0` is a core state with `c₂.map 0 = u.map`, read through any `RealTube c₂` with the global identity;
* `spatialChartIndependenceH`: the frozen statement (target `T.spatialSectionChart …`, tube from
  `spatialTubeRealTube`).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set Topology TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.StageGluing.BaseCorrection.Onto

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Pairwise (cobordismFixedBoundary_smoothLeftInverse
  cobordismFixedBoundary_smoothLeftInverse_left contDiffOn_cobordismFixedBoundary_smoothLeftInverse)
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)

local instance bo4BridgeFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

set_option maxHeartbeats 6000000 in
/-- **Chart independence of surjectivity at a zero, with a Hamiltonian term** (generic target). The source is the
regular realized chart of `ActualStripStateRegular`, read through its own `RealTube` (`nonempty_realTube`); the target
is any realized chart `c₂` with core centre `0` and `c₂.map 0 = u.map`, read through a `RealTube R₂` whose fibre
derivative at the centre is, on the whole closed strip, the ambient differential of the inverse frame of `c₂` at `0`
(the identity of package O3). If the target derivative at `0` is Fredholm, it is onto. -/
theorem surjective_of_actualStripStateRegular_of_realTube
    {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} (A : StripData form) {L₀ L₁ : Set M}
    {input output : HamiltonianChord A L₀ L₁} (i : M → W) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i)
    (hiNorm : ∀ (x : M) (v : TangentSpace I x),
      ‖mvfderiv I i x v‖ = ‖tangentSpaceCastModel I x v‖)
    (Jt : ℝ × W → W →L[ℝ] W)
    (hJt : ∀ t x v, Jt (t, i x) (mfderiv I 𝓘(ℝ, W) i x v) =
      mfderiv I 𝓘(ℝ, W) i x (A.complexStructure.tangentEndomorphism (t, x) v))
    (hJs : ∀ t x, ContDiffAt ℝ 1 Jt (t, i x))
    (X : ℝ × W → W)
    (hX : ∀ t x, X (t, i x) = mfderiv I 𝓘(ℝ, W) i x
      (form.hamiltonianVectorField (fun y ↦ A.hamiltonian (t, y)) x))
    (hXs : ∀ t x, ContDiffAt ℝ 1 X (t, i x))
    (lower upper : BraneData I M) {δ : ℝ} (u : Strip A input output)
    (hreg : ActualStripStateRegular lower upper δ u)
    (c₂ : StripSectionChart A input output 4 δ)
    (hc₂ : c₂.SectionRealized A input output lower upper)
    (h0 : (0 : StripW1p δ c₂.planes 4) ∈ c₂.core) (hmap₂ : c₂.map 0 = u.map)
    (R₂ : RealTube c₂)
    (hid : ∀ z ∈ closedStrip, ∀ e : E, vertical (R₂.ambient i) z (R₂.val 0 z) e =
      mfderiv I 𝓘(ℝ, W) i (stripMap (c₂.map 0) z) ((c₂.frame 0 z).symm e))
    (hFred : (fderiv ℝ c₂.sectionMap 0).IsFredholm) :
    Surjective (fderiv ℝ c₂.sectionMap 0) := by
  unfold ActualStripStateRegular at hreg
  obtain ⟨c, hc, b₀, hb₀, hmap, -, hSurj⟩ := hreg
  have hb₀R : b₀ ∈ c.region := sr_core_subset hc hb₀
  obtain ⟨R⟩ := nonempty_realTube c _ _ hc ⟨b₀, hb₀R⟩
  obtain ⟨ξ₀, hξ₀, hjet₀⟩ := R.core_smooth b₀ hb₀
  have h0R : (0 : StripW1p δ c₂.planes 4) ∈ c₂.region := sr_core_subset hc₂ h0
  have hiInj : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) i x) := injective_mfderiv_of_isometric i hiNorm
  have hsub : (openStrip : Set Point) ⊆ closedStrip := fun z hz ↦ Ioo_subset_Icc_self hz
  have hval : ∀ z ∈ closedStrip, R.val b₀ z = ξ₀ z := fun z hz ↦ R.val_eq ξ₀ b₀ hξ₀ hjet₀ z hz
  have hval0 : ∀ z ∈ closedStrip, R₂.val 0 z = 0 := fun z hz ↦
    R₂.val_eq (fun _ ↦ 0) 0 contDiffOn_const (zero_jet_ae δ c₂.planes) z hz
  have hball : ∀ z ∈ closedStrip, ξ₀ z ∈ ball (0 : E) R.radius := fun z hz ↦ by
    rw [← hval z hz]; exact (R.map_eq b₀ hb₀R z hz).1
  have hpt : ∀ z, stripMap (c.map b₀) z = stripMap u.map z := fun z ↦ by rw [hmap]
  have hpt₂ : ∀ z, stripMap (c₂.map 0) z = stripMap u.map z := fun z ↦ by rw [hmap₂]
  -- the source fibre derivative (interior: every vector; closed strip: along realized jets)
  have hV₁i : ∀ z ∈ openStrip, ∀ e : E, vertical (R.ambient i) z (ξ₀ z) e =
      mfderiv I 𝓘(ℝ, W) i (stripMap (c.map b₀) z) ((c.frame b₀ z).symm e) := by
    intro z hz e
    rw [← hval z (hsub hz)]
    exact R.vertical_ambient_frame_interior i hi hc hb₀ hz e
  have hV₁ : ∀ z ∈ openStrip, ∀ e : E, vertical (R.ambient i) z (ξ₀ z) e =
      mfderiv I 𝓘(ℝ, W) i (stripMap u.map z) ((c.frame b₀ z).symm e) := by
    intro z hz e
    rw [hV₁i z hz e]
    exact RealTube.mfderiv_congr_point i (hpt z) _
  have hV₁cl : ∀ z ∈ closedStrip, ∀ (η : Point → E) (v : StripW1p δ c.planes 4),
      ContDiffOn ℝ ∞ η closedStrip → (v.val : Point → E × E × E) =ᵐ[μ] stripJet δ η →
      vertical (R.ambient i) z (ξ₀ z) (η z) =
        mfderiv I 𝓘(ℝ, W) i (stripMap u.map z) ((c.frame b₀ z).symm (η z)) := by
    intro z hz η v hη hv
    rw [← hval z hz, R.vertical_ambient_frame i hi hc hb₀ hη hv hz]
    exact RealTube.mfderiv_congr_point i (hpt z) _
  -- the target fibre derivative at the centre (closed strip, every vector: package O3)
  have hV₂f : ∀ z ∈ closedStrip, ∀ e : E, vertical (R₂.ambient i) z 0 e =
      mfderiv I 𝓘(ℝ, W) i (stripMap (c₂.map 0) z) ((c₂.frame 0 z).symm e) := by
    intro z hz e
    have h := hid z hz e
    rw [hval0 z hz] at h
    exact h
  have hV₂ : ∀ z ∈ closedStrip, ∀ e : E, vertical (R₂.ambient i) z 0 e =
      mfderiv I 𝓘(ℝ, W) i (stripMap u.map z) ((c₂.frame 0 z).symm e) := by
    intro z hz e
    rw [hV₂f z hz e]
    exact RealTube.mfderiv_congr_point i (hpt₂ z) _
  have hV₁inj : ∀ z ∈ openStrip, Injective (vertical (R.ambient i) z (ξ₀ z)) := fun z hz ↦ by
    rw [← hval z (hsub hz)]
    exact R.injective_vertical_ambient i hi hc hiInj hb₀ hz
  have hV₂inj : ∀ z ∈ closedStrip, Injective (vertical (R₂.ambient i) z 0) := by
    intro z hz a b h
    rw [hV₂ z hz, hV₂ z hz] at h
    exact (c₂.frame 0 z).symm.injective (hiInj (stripMap u.map z) h)
  have hR₁₂ : ∀ z ∈ openStrip, ∀ v : E,
      ∃ a, vertical (R.ambient i) z (ξ₀ z) a = vertical (R₂.ambient i) z 0 v := by
    intro z hz v
    refine ⟨c.frame b₀ z ((c₂.frame 0 z).symm v), ?_⟩
    rw [hV₁ z hz, ContinuousLinearEquiv.symm_apply_apply, hV₂ z (hsub hz)]
  have hR₂₁ : ∀ z ∈ openStrip, ∀ v : E,
      ∃ a, vertical (R₂.ambient i) z 0 a = vertical (R.ambient i) z (ξ₀ z) v := by
    intro z hz v
    refine ⟨c₂.frame 0 z ((c.frame b₀ z).symm v), ?_⟩
    rw [hV₂ z (hsub hz), ContinuousLinearEquiv.symm_apply_apply, hV₁ z hz]
  -- two-sided bounds from the frame bounds of both realized charts
  obtain ⟨C₁, hC₁, hN₁⟩ := sr_norm hc
  obtain ⟨C₂, hC₂, hN₂⟩ := sr_norm hc₂
  have hb₁ : ∀ z ∈ openStrip, ∀ e : E, ‖vertical (R.ambient i) z (ξ₀ z) e‖ ≤ C₁ * ‖e‖ ∧
      ‖e‖ ≤ C₁ * ‖vertical (R.ambient i) z (ξ₀ z) e‖ := fun z hz ↦
    norm_vertical_le_of_frame_identity hN₁ i hiNorm hb₀R (hsub hz) (hV₁i z hz)
  have hb₂ : ∀ z ∈ openStrip, ∀ e : E, ‖vertical (R₂.ambient i) z 0 e‖ ≤ C₂ * ‖e‖ ∧
      ‖e‖ ≤ C₂ * ‖vertical (R₂.ambient i) z 0 e‖ := fun z hz ↦
    norm_vertical_le_of_frame_identity hN₂ i hiNorm h0R (hsub hz) (hV₂f z (hsub hz))
  -- smoothness up to the boundary
  have hV₁c : ContDiffOn ℝ ∞ (fun z ↦ vertical (R.ambient i) z (ξ₀ z)) closedStrip :=
    contDiffOn_vertical_along (R.contDiffOn_ambient i hi) uniqueDiffOn_closedStrip hξ₀ hball
  have hV₂c : ContDiffOn ℝ ∞ (fun z ↦ vertical (R₂.ambient i) z 0) closedStrip :=
    contDiffOn_vertical_along (x := fun _ : Point ↦ (0 : E)) (R₂.contDiffOn_ambient i hi)
      uniqueDiffOn_closedStrip contDiffOn_const (fun _ _ ↦ mem_ball_self R₂.radius_pos)
  have hL₂c : ContDiffOn ℝ ∞ (fun z ↦ cobordismFixedBoundary_smoothLeftInverse
      (vertical (R₂.ambient i) z 0)) closedStrip :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hV₂c (fun z hz ↦ hV₂inj z hz)
  -- the gauge and its inverse
  obtain ⟨G, G', hGG', hG⟩ := exists_vertical_gauge
    (V₁ := fun z ↦ vertical (R.ambient i) z (ξ₀ z)) (V₂ := fun z ↦ vertical (R₂.ambient i) z 0)
    (hV₁c.continuousOn.mono hsub) (hV₂c.continuousOn.mono hsub) hV₁inj
    (fun z hz ↦ hV₂inj z (hsub hz)) hR₁₂ hR₂₁ hC₁.le hC₂.le hb₁ hb₂
  have hscale (z : Point) (x : E × E × E) :
      Real.exp (-(δ * |z.1|)) • (Real.exp (δ * |z.1|) • x) = x := by
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  -- the transfer
  refine surjective_of_denseSpan_intertwining_of_isFredholm (fderiv ℝ c.sectionMap b₀)
    (fderiv ℝ c₂.sectionMap 0) (Lp.operatorMultiplication 4 G') hSurj
    (surjective_operatorMultiplication_of_rightInverse G' G hGG') hFred
    {k : StripW1p δ c.planes 4 | k.val ∈ stripCore δ c.planes 4}
    (topologicalClosure_span_stripCore_preimage δ c.planes 4) ?_
  rintro k ⟨η, hη, hηc, hηb, hk⟩
  -- the target field `ζ`
  let ζ : Point → E := fun z ↦ cobordismFixedBoundary_smoothLeftInverse
    (vertical (R₂.ambient i) z 0) (vertical (R.ambient i) z (ξ₀ z) (η z))
  have hζ : ContDiffOn ℝ ∞ ζ closedStrip := hL₂c.clm_apply (hV₁c.clm_apply hη)
  have hζc : HasCompactSupport ζ := by
    refine hηc.mono fun z hz ↦ ?_
    rw [Function.mem_support] at hz ⊢
    intro h0'
    apply hz
    simp only [ζ, h0', map_zero]
  have hζmat : ∀ z ∈ closedStrip,
      vertical (R₂.ambient i) z 0 (ζ z) = vertical (R.ambient i) z (ξ₀ z) (η z) := by
    intro z hz
    refine smoothLeftInverse_apply_of_exists (hV₂inj z hz)
      ⟨c₂.frame 0 z ((c.frame b₀ z).symm (η z)), ?_⟩
    rw [hV₂ z hz, ContinuousLinearEquiv.symm_apply_apply, hV₁cl z hz η k hη hk]
  have hζframe : ∀ z ∈ closedStrip,
      ((c₂.frame 0 z).symm (ζ z) : E) = ((c.frame b₀ z).symm (η z) : E) := by
    intro z hz
    have h := hζmat z hz
    rw [hV₂ z hz, hV₁cl z hz η k hη hk] at h
    exact hiInj (stripMap u.map z) h
  have hζb : ∀ s, ζ (s, 0) ∈ c₂.planes false s ∧ ζ (s, 1) ∈ c₂.planes true s := by
    intro s
    constructor
    · have hw : ((s, 0) : Point) ∈ closedStrip := by simp [closedStrip]
      have htan : lower.TangentAt (stripMap (c.map b₀) (s, 0))
          ((c.frame b₀ (s, 0)).symm (η (s, 0))) := by
        apply (sr_lower hc b₀ hb₀ s _).1
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact (hηb s).1
      have htan₂ : lower.TangentAt (stripMap (c₂.map 0) (s, 0))
          ((c₂.frame 0 (s, 0)).symm (ζ (s, 0))) :=
        brane_tangentAt_of_eq lower ((hpt _).trans (hpt₂ _).symm) (hζframe _ hw).symm htan
      have h := (sr_lower hc₂ 0 h0 s _).2 htan₂
      rwa [ContinuousLinearEquiv.apply_symm_apply] at h
    · have hw : ((s, 1) : Point) ∈ closedStrip := by simp [closedStrip]
      have htan : upper.TangentAt (stripMap (c.map b₀) (s, 1))
          ((c.frame b₀ (s, 1)).symm (η (s, 1))) := by
        apply (sr_upper hc b₀ hb₀ s _).1
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact (hηb s).2
      have htan₂ : upper.TangentAt (stripMap (c₂.map 0) (s, 1))
          ((c₂.frame 0 (s, 1)).symm (ζ (s, 1))) :=
        brane_tangentAt_of_eq upper ((hpt _).trans (hpt₂ _).symm) (hζframe _ hw).symm htan
      have h := (sr_upper hc₂ 0 h0 s _).2 htan₂
      rwa [ContinuousLinearEquiv.apply_symm_apply] at h
  obtain ⟨ζjet, hζjet, -⟩ := mem_stripW1p_of_hasCompactSupport δ c₂.planes hζ hζc hζb
  refine ⟨ζjet, (operatorMultiplication_cancel G' G hGG' _ _ ?_).symm⟩
  -- the pointwise identity `T k = G · S ζ`
  have hTk := RealTube.fderiv_sectionMap_aeH R i hi hc hiInj Jt hJt hJs X hX hXs hb₀ hξ₀ hjet₀ k
  have hS := RealTube.fderiv_sectionMap_aeH R₂ i hi hc₂ hiInj Jt hJt hJs X hX hXs h0
    (ξ₀ := fun _ : Point ↦ (0 : E)) contDiffOn_const (zero_jet_ae δ c₂.planes) ζjet
  filter_upwards [hTk, hk, hζjet, hS, hG, openStrip_ae] with z h₁ h₂ h₃ h₄ h₅ hz
  have hzc : z ∈ closedStrip := hsub hz
  have hn : closedStrip ∈ 𝓝 z := closedStrip_mem_nhds hz
  rw [h₁, h₂, stripJet_eq_smul_pointJet δ η hz, hscale, h₄, h₃, stripJet_eq_smul_pointJet δ ζ hz,
    hscale, map_smul, h₅]
  congr 1
  have hτ1 : ContDiffAt ℝ 2 (R.ambient i) (z, ξ₀ z) :=
    ((R.contDiffOn_ambient i hi).contDiffAt
      (prod_mem_nhds hn (isOpen_ball.mem_nhds (hball z hzc)))).of_le (by simp)
  have hτ2 : ContDiffAt ℝ 2 (R₂.ambient i) (z, 0) :=
    ((R₂.contDiffOn_ambient i hi).contDiffAt
      (prod_mem_nhds hn (isOpen_ball.mem_nhds (mem_ball_self R₂.radius_pos)))).of_le (by simp)
  have hx1 : ContDiffAt ℝ 2 ξ₀ z := ((hξ₀ z hzc).contDiffAt hn).of_le (by simp)
  have hη1 : ContDiffAt ℝ 2 η z := ((hη z hzc).contDiffAt hn).of_le (by simp)
  have hζ1 : ContDiffAt ℝ 2 ζ z := ((hζ z hzc).contDiffAt hn).of_le (by simp)
  have hJ : DifferentiableAt ℝ Jt (z.2, (R.ambient i) (z, ξ₀ z)) :=
    (hJs z.2 (R.tube (z, ξ₀ z))).differentiableAt one_ne_zero
  have hXd : DifferentiableAt ℝ X (z.2, (R.ambient i) (z, ξ₀ z)) :=
    (hXs z.2 (R.tube (z, ξ₀ z))).differentiableAt one_ne_zero
  have hrange : LinearMap.range (vertical (R.ambient i) z (ξ₀ z) : E →ₗ[ℝ] W) =
      LinearMap.range (vertical (R₂.ambient i) z 0 : E →ₗ[ℝ] W) := by
    ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨a, rfl⟩
      exact hR₂₁ z hz a
    · rintro ⟨a, rfl⟩
      exact hR₁₂ z hz a
  have hmapE : (fun w' ↦ (R.ambient i) (w', ξ₀ w')) =ᶠ[𝓝 z] fun w' ↦ (R₂.ambient i) (w', 0) := by
    filter_upwards [hn] with w' hw'
    have e₁ : R.tube (w', ξ₀ w') = stripMap (c.map b₀) w' := by
      have h := (R.map_eq b₀ hb₀R w' hw').2
      rw [hval w' hw'] at h
      exact h.symm
    have e₂ : R₂.tube (w', 0) = stripMap (c₂.map 0) w' := by
      have h := (R₂.map_eq 0 h0R w' hw').2
      rw [hval0 w' hw'] at h
      exact h.symm
    change i (R.tube (w', ξ₀ w')) = i (R₂.tube (w', 0))
    rw [e₁, e₂, hpt, hpt₂]
  have hvarE : (fun w' ↦ vertical (R.ambient i) w' (ξ₀ w') (η w')) =ᶠ[𝓝 z]
      fun w' ↦ vertical (R₂.ambient i) w' 0 (ζ w') := by
    filter_upwards [hn] with w' hw'
    exact (hζmat w' hw').symm
  have hzero : tubeAmbientResidualH Jt X (R.ambient i) z (pointJet ξ₀ z) = 0 := by
    rw [← RealTube.ambient_stripResidualH R i hi hc Jt hJt X hX hb₀ hξ₀ hjet₀ hz]
    have h0' : stripResidual A (c.map b₀) z = 0 := by
      rw [hmap]
      exact u.equation z hz
    rw [h0', map_zero]
  have hD1 : HasFDerivAt (tubeResidualH Jt X (R.ambient i) z)
      (fderiv ℝ (tubeResidualH Jt X (R.ambient i) z) (pointJet ξ₀ z)) (pointJet ξ₀ z) :=
    ((contDiffAt_tubeResidualH hτ1 (hJs _ _) (hXs _ _) (hV₁inj z hz) _).differentiableAt
      one_ne_zero).hasFDerivAt
  have hD2 : HasFDerivAt (tubeResidualH Jt X (R₂.ambient i) z)
      (fderiv ℝ (tubeResidualH Jt X (R₂.ambient i) z) (pointJet (fun _ : Point ↦ (0 : E)) z))
      (pointJet (fun _ : Point ↦ (0 : E)) z) :=
    ((contDiffAt_tubeResidualH hτ2 (hJs _ _) (hXs _ _) (hV₂inj z hzc) _).differentiableAt
      one_ne_zero).hasFDerivAt
  exact tubeResidualH_derivative_conjugate (Jt := Jt) (X := X) (x₂ := fun _ : Point ↦ (0 : E))
    hτ1 hτ2 hx1 contDiffAt_const hη1 hζ1 hJ hXd (hV₁inj z hz) (hV₂inj z hzc) hrange hmapE hvarE
    hzero hD1 hD2

/-- **Package O4** (`SpatialChartIndependenceH`, `Interfaces.lean`): chart independence of surjectivity at a zero
with a Hamiltonian term, for every realized spatial-tube section chart with Fredholm derivative. The target tube is
the one of package O3 (`spatialTubeRealTube`). -/
theorem spatialChartIndependenceH : SpatialChartIndependenceH := by
  unfold SpatialChartIndependenceH
  intro E W H M _ _ _ _ _ _ _ I _ _ _ _ form A L₀ L₁ input output i hi hiNorm Jt hJt hJs X hX hXs
    lower upper δ u hreg Z _ _ _ _ planes T bg U hU g f hg hf hc₂ hT0 hFred
  have hO3 := @spatialTubeRealTube
  unfold SpatialTubeRealTube at hO3
  obtain ⟨R₂, -, -, -, hid⟩ := hO3 A input output T bg U hU g f hg hf
  exact surjective_of_actualStripStateRegular_of_realTube A i hi hiNorm Jt hJt hJs X hX hXs
    lower upper u hreg (T.spatialSectionChart bg U hU g f hg hf A input output) hc₂
    (zero_mem_core_spatialSectionChart T bg U hU g f hg hf A input output) hT0 R₂
    (fun z hz e ↦ hid i hi z hz e) hFred

end JainFirst.Unconditional.StageGluing.BaseCorrection.Onto
