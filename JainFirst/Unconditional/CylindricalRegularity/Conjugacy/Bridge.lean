module

public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.ChartTube
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.SelectionTube
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.Transfer
public import JainFirst.Pairwise.CobordismFixedBoundaryOriginalSideTangents
import all JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity

/-!
# Chart independence of surjectivity on the fixed-boundary cobordism frame (package X5)

`surjective_linearization_of_actualStripStateRegular`: on any manifold `M` with a smooth embedding
`i : M → W` whose differential is isometric for the model norms, for any strip data `A` with zero
Hamiltonian, any actual strip `u` between two embedded branes `j₀, j₁`, any ambient frame `Fr` and
compact tube `T` of `u`, and any weighted spatial section `C` on `T` with the trace planes of `Fr` and a
Fredholm linearization: regularity of `u` in **some** realized native chart
(`ActualStripStateRegular` with the two literal embedding branes) gives surjectivity of
`C.linearization`.

Proof (standard change of frame at the centre):
* the chart derivative on a compactly supported smooth jet `η` is the pointwise derivative of the
  residual readout of the chart's ambient tube (`RealTube.fderiv_sectionMap_ae`);
* the selection's linearization is the pointwise derivative of the residual readout of the selection's
  tube (`hasFDerivAt_selection_centreSymbol`, `linearization_eq_centreSymbol`);
* both are readouts of the same ambient variation (`tubeResidual_derivative_conjugate`), with
  `ζ = readout_sel (∂τ_c η)`, so `T (jet η) = g · S (jet ζ)` for the bounded gauge
  `g = readout_c ∘ Fr.matrix` with bounded inverse;
* the compactly supported core has dense span, the range of `S` is closed (`hFred`), so `S` is onto
  (`surjective_of_denseSpan_intertwining_of_isFredholm`).
Nothing about the cylindrical datum (references, families, heights) is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set Topology TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CylindricalRegularity.Conjugacy

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.Native.StripAnalysis
open JainFirst.Floer.V4 (spatialAmbientStructure spatialAmbientStructure_apply_inclusion
  contDiffOn_spatialAmbientStructure)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem apply_smoothLeftInverse_of_exists {L : E →L[ℝ] W} (hL : Injective L) {y : W}
    (hy : ∃ a, L a = y) : L (cobordismFixedBoundary_smoothLeftInverse L y) = y := by
  obtain ⟨a, rfl⟩ := hy
  rw [cobordismFixedBoundary_smoothLeftInverse_left L hL a]

section OneSide

variable {B HJ N : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace HJ] {J : ModelWithCorners ℝ B HJ} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace HJ N] [IsManifold J ∞ N]

/-- A tangent vector of the literal embedding brane at a point is in the image of the differential at
the (unique) preimage. -/
theorem exists_mfderiv_eq_of_tangentAt (j : SmoothEmbedding J I ∞ N M) {x : M} {y₀ : N}
    (hy₀ : j y₀ = x) {t : TangentSpace I x}
    (ht : (cobordismFixedBoundary_embeddingBrane j).TangentAt x t) :
    ∃ a : TangentSpace J y₀, (mfderiv J I j y₀ a : E) = t := by
  obtain ⟨y, hy, hmem⟩ := ht
  have hyy : y = y₀ := j.isSmoothEmbedding.isEmbedding.injective (hy.trans hy₀.symm)
  subst hyy
  obtain ⟨w, ⟨a, rfl⟩, rfl⟩ := Submodule.mem_map.1 hmem
  exact ⟨a, rfl⟩

end OneSide

section Bridge

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

/-- **Chart independence of surjectivity** (generic form). -/
theorem surjective_linearization_of_actualStripStateRegular
    (hiNorm : ∀ (x : M) (v : TangentSpace I x),
      ‖mvfderiv I i x v‖ = ‖tangentSpaceCastModel I x v‖)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (u : Strip A input output) {Fr : CobordismFixedBoundaryAmbientFrame i u.map}
    {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map Fr.matrix}
    (h₀ : ∀ s, u.map (s, chordStart) ∈ range j₀) (h₁ : ∀ s, u.map (s, chordFinish) ∈ range j₁)
    {δ : ℝ}
    (C : CobordismFixedBoundarySpatialSectionData A T δ
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map Fr.frame h₀ h₁))
    (hFred : C.linearization.IsFredholm)
    (hreg : ActualStripStateRegular (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) δ u) :
    Surjective C.linearization := by
  unfold ActualStripStateRegular at hreg
  obtain ⟨c, hc, b₀, hb₀, hmap, -, hT⟩ := hreg
  have hb₀R : b₀ ∈ c.region := sr_core_subset hc hb₀
  obtain ⟨R⟩ := nonempty_realTube c _ _ hc ⟨b₀, hb₀R⟩
  obtain ⟨ξ₀, hξ₀, hjet₀⟩ := R.core_smooth b₀ hb₀
  obtain ⟨Cn, hCn, hNorm⟩ := sr_norm hc
  have hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u.map) closedStrip := u.smooth
  -- the ambient structure of the selected section
  let Jt := spatialAmbientStructure (⇑i) C.normalize A.complexStructure
  have hiC : ContMDiff I 𝓘(ℝ, W) ∞ (⇑i) := i.contMDiff
  have hJt : ∀ t (x : M) (v : TangentSpace I x), Jt (t, i x) (mfderiv I 𝓘(ℝ, W) i x v) =
      mfderiv I 𝓘(ℝ, W) i x (A.complexStructure.tangentEndomorphism (t, x) v) :=
    fun t x v ↦ spatialAmbientStructure_apply_inclusion (⇑i) C.normalize A.complexStructure
      C.O_open hiC C.normalize_smooth (fun x _ ↦ C.ambientInclusion (mem_range_self x))
      C.normalize_left t x v
  have hJs : ∀ t (x : M), ContDiffAt ℝ 1 Jt (t, i x) := fun t x ↦
    ((contDiffOn_spatialAmbientStructure (⇑i) C.normalize A.complexStructure C.O_open hiC
      C.normalize_smooth).contDiffAt (prod_mem_nhds univ_mem
        (C.O_open.mem_nhds (C.ambientInclusion (mem_range_self x))))).of_le (by simp)
  have hiInj : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) i x) := fun x ↦
    i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) x
  have hiN : ∀ (x : M) (v : E), ‖(show W from mfderiv I 𝓘(ℝ, W) i x v)‖ = ‖v‖ := by
    intro x v
    have h := hiNorm x v
    rw [mvfderiv_apply_eq_mfderiv_apply] at h
    exact h
  let q : Point → Square := fun z ↦ (stripParameter z.1, chordParameter z.2)
  have hval : ∀ z ∈ closedStrip, R.val b₀ z = ξ₀ z := fun z hz ↦ R.val_eq ξ₀ b₀ hξ₀ hjet₀ z hz
  have hball : ∀ z ∈ closedStrip, ξ₀ z ∈ ball (0 : E) R.radius := fun z hz ↦ by
    rw [← hval z hz]; exact (R.map_eq b₀ hb₀R z hz).1
  have hpt : ∀ z, stripMap (c.map b₀) z = u.map (q z) := fun z ↦ by rw [hmap]; rfl
  have hM_eq : ∀ (z : Point) (v : E),
      Fr.matrix (q z) v = mfderiv I 𝓘(ℝ, W) i (u.map (q z)) (Fr.frame (q z) v) :=
    fun z v ↦ Fr.matrix_eq (q z) v
  have hMinj : ∀ qq, Injective (Fr.matrix qq) := fun qq a b h ↦ by
    rw [Fr.matrix_eq, Fr.matrix_eq] at h
    exact (Fr.frame qq).injective (hiInj _ h)
  have hFrc : ∀ (qa qb : Square), qa = qb → ∀ v : E, (Fr.frame qa v : E) = Fr.frame qb v := by
    rintro qa qb rfl v; rfl
  -- the chart's ambient fibre derivative
  have hVcl : ∀ z ∈ closedStrip, ∀ (ξ : Point → E) (v : StripW1p δ c.planes 4),
      ContDiffOn ℝ ∞ ξ closedStrip → (v.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ →
      vertical (R.ambient (⇑i)) z (ξ₀ z) (ξ z) =
        Fr.matrix (q z) ((Fr.frame (q z)).symm ((c.frame b₀ z).symm (ξ z))) := by
    intro z hz ξ v hξ hv
    rw [← hval z hz, R.vertical_ambient_frame (⇑i) hiC hc hb₀ hξ hv hz, hM_eq,
      ContinuousLinearEquiv.apply_symm_apply]
    exact RealTube.mfderiv_congr_point (⇑i) (hpt z) _
  have hVc : ∀ z ∈ openStrip, ∀ e : E, vertical (R.ambient (⇑i)) z (ξ₀ z) e =
      mfderiv I 𝓘(ℝ, W) i (u.map (q z)) ((c.frame b₀ z).symm e) := by
    intro z hz e
    rw [← hval z (Ioo_subset_Icc_self hz), R.vertical_ambient_frame_interior (⇑i) hiC hc hb₀ hz e]
    exact RealTube.mfderiv_congr_point (⇑i) (hpt z) _
  have hVcInj : ∀ z ∈ openStrip, Injective (vertical (R.ambient (⇑i)) z (ξ₀ z)) := fun z hz ↦ by
    rw [← hval z (Ioo_subset_Icc_self hz)]
    exact R.injective_vertical_ambient (⇑i) hiC hc hiInj hb₀ hz
  have hRange : ∀ z ∈ openStrip, ∀ y : W,
      (∃ a, vertical (R.ambient (⇑i)) z (ξ₀ z) a = y) ↔ (∃ a, Fr.matrix (q z) a = y) := by
    intro z hz y
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨(Fr.frame (q z)).symm ((c.frame b₀ z).symm a), ?_⟩
      rw [hM_eq, ContinuousLinearEquiv.apply_symm_apply, hVc z hz]
    · rintro ⟨a, rfl⟩
      refine ⟨c.frame b₀ z (Fr.frame (q z) a), ?_⟩
      rw [hVc z hz, ContinuousLinearEquiv.symm_apply_apply, hM_eq]
  -- the gauge and its inverse
  let g : Point → E →L[ℝ] E := fun z ↦
    (cobordismFixedBoundary_smoothLeftInverse (vertical (R.ambient (⇑i)) z (ξ₀ z))).comp (Fr.matrix (q z))
  let g' : Point → E →L[ℝ] E := fun z ↦
    (cobordismFixedBoundary_smoothLeftInverse (Fr.matrix (q z))).comp (vertical (R.ambient (⇑i)) z (ξ₀ z))
  have hg_apply : ∀ z ∈ openStrip, ∀ v : E, g z v = c.frame b₀ z (Fr.frame (q z) v) := by
    intro z hz v
    have h : Fr.matrix (q z) v = vertical (R.ambient (⇑i)) z (ξ₀ z) (c.frame b₀ z (Fr.frame (q z) v)) := by
      rw [hVc z hz, ContinuousLinearEquiv.symm_apply_apply, hM_eq]
    simp only [g, ContinuousLinearMap.comp_apply]
    rw [h, cobordismFixedBoundary_smoothLeftInverse_left _ (hVcInj z hz)]
  have hgg' : ∀ z ∈ openStrip, ∀ v : E, g' z (g z v) = v := by
    intro z hz v
    simp only [g', ContinuousLinearMap.comp_apply]
    rw [hg_apply z hz, hVc z hz, ContinuousLinearEquiv.symm_apply_apply, ← hM_eq,
      cobordismFixedBoundary_smoothLeftInverse_left _ (hMinj _)]
  obtain ⟨Bm, hBm⟩ : ∃ Bm, ∀ qq, ‖Fr.matrix qq‖ ≤ Bm := by
    obtain ⟨B, hB⟩ := (isCompact_range Fr.matrix.continuous).isBounded.exists_norm_le
    exact ⟨B, fun qq ↦ hB _ (mem_range_self qq)⟩
  have hLcont : Continuous fun qq ↦ cobordismFixedBoundary_smoothLeftInverse (Fr.matrix qq) :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.continuousOn.comp_continuous
      Fr.matrix.continuous fun qq ↦ hMinj qq
  obtain ⟨Br, hBr⟩ : ∃ Br, ∀ qq, ‖cobordismFixedBoundary_smoothLeftInverse (Fr.matrix qq)‖ ≤ Br := by
    obtain ⟨B, hB⟩ := (isCompact_range hLcont).isBounded.exists_norm_le
    exact ⟨B, fun qq ↦ hB _ (mem_range_self qq)⟩
  have hg_bound : ∀ z ∈ openStrip, ‖g z‖ ≤ Cn * Bm := by
    intro z hz
    have hBm0 : 0 ≤ Bm := (norm_nonneg _).trans (hBm (q z))
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hCn.le hBm0) fun v ↦ ?_
    rw [hg_apply z hz]
    have h1 := (hNorm b₀ hb₀R z (Ioo_subset_Icc_self hz) (Fr.frame (q z) v)).1
    have h2 : ‖tangentSpaceCastModel I (stripMap (c.map b₀) z) (Fr.frame (q z) v)‖ =
        ‖Fr.matrix (q z) v‖ := by
      rw [hM_eq]
      exact (hiN _ _).symm
    calc ‖c.frame b₀ z (Fr.frame (q z) v)‖
        ≤ Cn * ‖tangentSpaceCastModel I (stripMap (c.map b₀) z) (Fr.frame (q z) v)‖ := h1
      _ = Cn * ‖Fr.matrix (q z) v‖ := by rw [h2]
      _ ≤ Cn * (Bm * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((Fr.matrix (q z)).le_of_opNorm_le (hBm _) v) hCn.le
      _ = Cn * Bm * ‖v‖ := by ring
  have hg'_bound : ∀ z ∈ openStrip, ‖g' z‖ ≤ Br * Cn := by
    intro z hz
    have hBr0 : 0 ≤ Br := (norm_nonneg _).trans (hBr (q z))
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBr0 hCn.le) fun e ↦ ?_
    simp only [g', ContinuousLinearMap.comp_apply]
    rw [hVc z hz]
    have h2 := (hNorm b₀ hb₀R z (Ioo_subset_Icc_self hz) ((c.frame b₀ z).symm e)).2
    rw [ContinuousLinearEquiv.apply_symm_apply] at h2
    calc ‖cobordismFixedBoundary_smoothLeftInverse (Fr.matrix (q z))
          (show W from mfderiv I 𝓘(ℝ, W) i (u.map (q z)) ((c.frame b₀ z).symm e))‖
        ≤ Br * ‖(show W from mfderiv I 𝓘(ℝ, W) i (u.map (q z)) ((c.frame b₀ z).symm e))‖ :=
          (cobordismFixedBoundary_smoothLeftInverse (Fr.matrix (q z))).le_of_opNorm_le (hBr _) _
      _ = Br * ‖tangentSpaceCastModel I (stripMap (c.map b₀) z) ((c.frame b₀ z).symm e)‖ := by
          rw [hiN]
          rfl
      _ ≤ Br * (Cn * ‖e‖) := mul_le_mul_of_nonneg_left h2 hBr0
      _ = Br * Cn * ‖e‖ := by ring
  have hopen : MeasurableSet (openStrip : Set Point) :=
    (isOpen_Ioo.preimage continuous_snd).measurableSet
  have hsub : (openStrip : Set Point) ⊆ closedStrip := fun z hz ↦ Ioo_subset_Icc_self hz
  have hVcont : ContDiffOn ℝ ∞ (fun z ↦ vertical (R.ambient (⇑i)) z (ξ₀ z)) closedStrip :=
    contDiffOn_vertical_along (R.contDiffOn_ambient (⇑i) hiC) uniqueDiffOn_closedStrip hξ₀ hball
  have hMcont : ContDiffOn ℝ ∞ (fun z ↦ Fr.matrix (q z)) closedStrip := Fr.matrix_smooth
  have hLc : ContinuousOn (fun z ↦ cobordismFixedBoundary_smoothLeftInverse
      (vertical (R.ambient (⇑i)) z (ξ₀ z))) openStrip :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.continuousOn.comp
      (hVcont.continuousOn.mono hsub) (fun z hz ↦ hVcInj z hz)
  have hLs : ContDiffOn ℝ ∞ (fun z ↦ cobordismFixedBoundary_smoothLeftInverse
      (Fr.matrix (q z))) closedStrip :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hMcont (fun z _ ↦ hMinj _)
  have hgc : ContinuousOn g openStrip := hLc.clm_comp (hMcont.continuousOn.mono hsub)
  have hg'c : ContinuousOn g' openStrip :=
    (hLs.continuousOn.mono hsub).clm_comp (hVcont.continuousOn.mono hsub)
  have hgm : MemLp g ∞ μ := memLp_top_of_bound (hgc.aestronglyMeasurable hopen) (Cn * Bm)
    (by filter_upwards [openStrip_ae] with z hz; exact hg_bound z hz)
  have hg'm : MemLp g' ∞ μ := memLp_top_of_bound (hg'c.aestronglyMeasurable hopen) (Br * Cn)
    (by filter_upwards [openStrip_ae] with z hz; exact hg'_bound z hz)
  let G := hgm.toLp g
  let G' := hg'm.toLp g'
  have hGG' : ∀ᵐ z ∂μ, ∀ v, G' z (G z v) = v := by
    filter_upwards [hgm.coeFn_toLp, hg'm.coeFn_toLp, openStrip_ae] with z h₁ h₂ hz v
    simp only [G, G']
    rw [h₁, h₂]
    exact hgg' z hz v
  have hscale (z : Point) (x : E × E × E) :
      Real.exp (-(δ * |z.1|)) • (Real.exp (δ * |z.1|) • x) = x := by
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  -- the transfer
  refine surjective_of_denseSpan_intertwining_of_isFredholm (fderiv ℝ c.sectionMap b₀)
    C.linearization (Lp.operatorMultiplication 4 G') hT
    (surjective_operatorMultiplication_of_rightInverse G' G hGG') hFred
    {k : StripW1p δ c.planes 4 | k.val ∈ stripCore δ c.planes 4}
    (topologicalClosure_span_stripCore_preimage δ c.planes 4) ?_
  rintro k ⟨η, hη, hηc, hηb, hk⟩
  -- the selected field `ζ`
  let ζ : Point → E := fun z ↦
    cobordismFixedBoundary_smoothLeftInverse (Fr.matrix (q z)) (vertical (R.ambient (⇑i)) z (ξ₀ z) (η z))
  have hζ : ContDiffOn ℝ ∞ ζ closedStrip := hLs.clm_apply (hVcont.clm_apply hη)
  have hζc : HasCompactSupport ζ := by
    refine hηc.mono fun z hz ↦ ?_
    rw [Function.mem_support] at hz ⊢
    intro h0
    apply hz
    simp only [ζ, h0, map_zero]
  have hζmat : ∀ z ∈ closedStrip, Fr.matrix (q z) (ζ z) = vertical (R.ambient (⇑i)) z (ξ₀ z) (η z) := by
    intro z hz
    exact apply_smoothLeftInverse_of_exists (hMinj _) ⟨_, (hVcl z hz η k hη hk).symm⟩
  have hζframe : ∀ z ∈ closedStrip,
      (Fr.frame (q z) (ζ z) : E) = ((c.frame b₀ z).symm (η z) : E) := by
    intro z hz
    have h := (hζmat z hz).trans (hVcl z hz η k hη hk)
    have h' := hMinj _ h
    rw [h', ContinuousLinearEquiv.apply_symm_apply]
  have hζb : ∀ s, ζ (s, 0) ∈ (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map Fr.frame h₀ h₁) false s ∧ ζ (s, 1) ∈ (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map Fr.frame h₀ h₁) true s := by
    intro s
    constructor
    · have hw : ((s, 0) : Point) ∈ closedStrip := by simp [closedStrip]
      have hq : q (s, 0) = (stripParameter s, chordStart) :=
        Prod.ext rfl (Set.projIcc_left (zero_le_one' ℝ))
      have htan : (cobordismFixedBoundary_embeddingBrane j₀).TangentAt (stripMap (c.map b₀) (s, 0))
          ((c.frame b₀ (s, 0)).symm (η (s, 0))) := by
        apply (sr_lower hc b₀ hb₀ s _).1
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact (hηb s).1
      have hy₀ : j₀ (h₀ (stripParameter s)).choose = stripMap (c.map b₀) (s, 0) := by
        rw [(h₀ (stripParameter s)).choose_spec, hpt, hq]
      obtain ⟨a, ha⟩ := exists_mfderiv_eq_of_tangentAt j₀ hy₀ htan
      simp only [cobordismFixedBoundaryTracePlanes, Bool.false_eq_true, ↓reduceIte,
        Submodule.mem_comap]
      rw [LinearMap.mem_range]
      refine ⟨a, ?_⟩
      change (mfderiv I₀ I j₀ (h₀ (stripParameter s)).choose a : E) =
        Fr.frame (stripParameter s, chordStart) (ζ (s, 0))
      rw [ha, ← hFrc _ _ hq, hζframe _ hw]
    · have hw : ((s, 1) : Point) ∈ closedStrip := by simp [closedStrip]
      have hq : q (s, 1) = (stripParameter s, chordFinish) :=
        Prod.ext rfl (Set.projIcc_right (zero_le_one' ℝ))
      have htan : (cobordismFixedBoundary_embeddingBrane j₁).TangentAt (stripMap (c.map b₀) (s, 1))
          ((c.frame b₀ (s, 1)).symm (η (s, 1))) := by
        apply (sr_upper hc b₀ hb₀ s _).1
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact (hηb s).2
      have hy₁ : j₁ (h₁ (stripParameter s)).choose = stripMap (c.map b₀) (s, 1) := by
        rw [(h₁ (stripParameter s)).choose_spec, hpt, hq]
      obtain ⟨a, ha⟩ := exists_mfderiv_eq_of_tangentAt j₁ hy₁ htan
      simp only [cobordismFixedBoundaryTracePlanes, ↓reduceIte, Submodule.mem_comap]
      rw [LinearMap.mem_range]
      refine ⟨a, ?_⟩
      change (mfderiv I₁ I j₁ (h₁ (stripParameter s)).choose a : E) =
        Fr.frame (stripParameter s, chordFinish) (ζ (s, 1))
      rw [ha, ← hFrc _ _ hq, hζframe _ hw]
  obtain ⟨ζjet, hζjet, -⟩ := mem_stripW1p_of_hasCompactSupport δ (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map Fr.frame h₀ h₁) hζ hζc hζb
  refine ⟨ζjet, (operatorMultiplication_cancel G' G hGG' _ _ ?_).symm⟩
  -- the pointwise identity `T k = g · S ζ`
  have hσ := hasFDerivAt_selection_centreSymbol T C hu
  have hS : (C.linearization ζjet : Point → E) =ᵐ[μ] fun z ↦ C.centreSymbol z (ζjet.val z) := by
    rw [C.linearization_eq_centreSymbol]
    exact stripJetOperator_ae δ (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map Fr.frame h₀ h₁) 4 C.centreSymbol ζjet
  filter_upwards [R.fderiv_sectionMap_ae (⇑i) hiC hc hiInj Jt hJt hJs hZero hb₀ hξ₀ hjet₀ k, hk,
    hζjet, hgm.coeFn_toLp, hS, hσ, openStrip_ae] with z h₁ h₂ h₃ h₄ h₅ h₆ hz
  have hzc : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hn : closedStrip ∈ 𝓝 z := closedStrip_mem_nhds hz
  rw [h₁, h₂, stripJet_eq_smul_pointJet δ η hz, hscale]
  simp only [G]
  rw [h₄, h₅, h₃, stripJet_eq_smul_pointJet δ ζ hz, map_smul, map_smul]
  congr 1
  have hτ1 : ContDiffAt ℝ 2 (R.ambient (⇑i)) (z, ξ₀ z) :=
    ((R.contDiffOn_ambient (⇑i) hiC).contDiffAt
      (prod_mem_nhds hn (isOpen_ball.mem_nhds (hball z hzc)))).of_le (by simp)
  have hτ2 : ContDiffAt ℝ 2 (selectionTube T) (z, 0) :=
    ((contDiffOn_selectionTube T hu).contDiffAt (prod_mem_nhds hn univ_mem)).of_le (by simp)
  have hx1 : ContDiffAt ℝ 2 ξ₀ z := ((hξ₀ z hzc).contDiffAt hn).of_le (by simp)
  have hη1 : ContDiffAt ℝ 2 η z := ((hη z hzc).contDiffAt hn).of_le (by simp)
  have hζ1 : ContDiffAt ℝ 2 ζ z := ((hζ z hzc).contDiffAt hn).of_le (by simp)
  have hJ : DifferentiableAt ℝ Jt (z.2, (R.ambient (⇑i)) (z, ξ₀ z)) :=
    (hJs z.2 (R.tube (z, ξ₀ z))).differentiableAt one_ne_zero
  have hinj2 : Injective (vertical (selectionTube T) z 0) := by
    rw [vertical_selectionTube_zero]; exact hMinj _
  have hrange : LinearMap.range (vertical (R.ambient (⇑i)) z (ξ₀ z) : E →ₗ[ℝ] W) =
      LinearMap.range (vertical (selectionTube T) z 0 : E →ₗ[ℝ] W) := by
    ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    rw [vertical_selectionTube_zero]
    exact hRange z hz y
  have hmapE : (fun w' ↦ (R.ambient (⇑i)) (w', ξ₀ w')) =ᶠ[𝓝 z] fun w' ↦ (selectionTube T) (w', 0) := by
    filter_upwards [hn] with w' hw'
    rw [selectionTube_zero T w', RealTube.ambient, ← hval w' hw',
      ← (R.map_eq b₀ hb₀R w' hw').2, hmap]
  have hvarE : (fun w' ↦ vertical (R.ambient (⇑i)) w' (ξ₀ w') (η w')) =ᶠ[𝓝 z]
      fun w' ↦ vertical (selectionTube T) w' 0 (ζ w') := by
    filter_upwards [hn] with w' hw'
    rw [vertical_selectionTube_zero, hζmat w' hw']
  have hzero : tubeAmbientResidual Jt (R.ambient (⇑i)) z (pointJet ξ₀ z) = 0 := by
    rw [← R.ambient_stripResidual (⇑i) hiC hc Jt hJt hZero hb₀ hξ₀ hjet₀ hz]
    have h0 : stripResidual A (c.map b₀) z = 0 := by
      rw [hmap]
      exact u.equation z hz
    rw [h0, map_zero]
  have hD1 : HasFDerivAt (tubeResidual Jt (R.ambient (⇑i)) z)
      (fderiv ℝ (tubeResidual Jt (R.ambient (⇑i)) z) (pointJet ξ₀ z)) (pointJet ξ₀ z) :=
    ((contDiffAt_tubeResidual hτ1 (hJs _ _) (hVcInj z hz) _).differentiableAt
      one_ne_zero).hasFDerivAt
  have hpj0 : pointJet (fun _ : Point ↦ (0 : E)) z = 0 := by simp [pointJet]
  have hD2 : HasFDerivAt (tubeResidual Jt (selectionTube T) z) (C.centreSymbol z)
      (pointJet (fun _ : Point ↦ (0 : E)) z) := by
    rw [hpj0]; exact h₆
  have hconj := tubeResidual_derivative_conjugate (Jt := Jt) (x₂ := fun _ : Point ↦ (0 : E))
    hτ1 hτ2 hx1 contDiffAt_const hη1 hζ1 hJ (hVcInj z hz) hinj2 hrange hmapE hvarE hzero hD1 hD2
  rw [hconj, vertical_selectionTube_zero]
  rfl

end Bridge

end JainFirst.Unconditional.CylindricalRegularity.Conjugacy
