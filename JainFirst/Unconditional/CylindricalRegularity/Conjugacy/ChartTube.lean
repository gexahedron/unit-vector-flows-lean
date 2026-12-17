module

public import JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity
public import JainFirst.Pairwise.NativeBaseStageComplexCoordinates
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.CompactJets
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.TubeSmooth
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.PointwiseDerivative

/-!
# A generic realized native chart, read through its own tube (package X5, step C1)

For **any** chart `c` with `c.SectionRealized A input output lower upper` (the hypothesis shape of
`ActualStripStateRegular`), on any manifold with a smooth ambient map `i : M → W` with injective
differential and an ambient structure `Jt` extending the strip structure along `i`, zero Hamiltonian:

* `RealTube c`, `nonempty_realTube`: the tubular realization read in real strip coordinates;
* `RealTube.frame_symm_apply`: on the core, the inverse frame is the fibre differential of the tube
  (derivative clause of the realization); at interior points this holds for every vector (bumps);
* `RealTube.ambient_vertical_apply`, `RealTube.frame_apply_eq_readout`: the frame is the Gram readout of
  the ambient vertical differential of `τ = i ∘ tube`;
* `RealTube.ambient_stripResidual`: the ambient image of the strip residual of a core map is
  `tubeAmbientResidual Jt τ`;
* `RealTube.fderiv_sectionMap_ae`: the derivative of the chart section at a core point is the pointwise
  derivative of the weighted residual readout `tubeResidual Jt τ`, for every direction.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CylindricalRegularity.Conjugacy

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁} {δ : ℝ}

/-- The complex coordinate of a real strip point. -/
def toComplexPoint (z : Point) : ℂ := Complex.equivRealProdCLM.symm z

theorem toComplexPoint_eq (z : Point) : toComplexPoint z = (z.1 : ℂ) + z.2 * Complex.I :=
  Complex.equivRealProdCLM_symm_apply z

theorem toComplexPoint_re (z : Point) : (toComplexPoint z).re = z.1 := by
  simp [toComplexPoint_eq]

theorem toComplexPoint_im (z : Point) : (toComplexPoint z).im = z.2 := by
  simp [toComplexPoint_eq]

/-- The tubular realization of a chart, read in real strip coordinates. -/
structure RealTube (c : StripSectionChart A input output 4 δ) where
  val : StripW1p δ c.planes 4 → Point → E
  val_add_smul : ∀ (b v : StripW1p δ c.planes 4) (t : ℝ) (z : Point),
    val (b + t • v) z = val b z + t • val v z
  tube : Point × E → M
  radius : ℝ
  radius_pos : 0 < radius
  smooth : ContMDiffOn 𝓘(ℝ, Point × E) I ∞ tube (closedStrip ×ˢ ball 0 radius)
  map_eq : ∀ b ∈ c.region, ∀ z ∈ closedStrip,
    val b z ∈ ball (0 : E) radius ∧ stripMap (c.map b) z = tube (z, val b z)
  val_eq : ∀ (ξ : Point → E) (v : StripW1p δ c.planes 4), ContDiffOn ℝ ∞ ξ closedStrip →
    (v.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ → ∀ z ∈ closedStrip, val v z = ξ z
  core_smooth : ∀ b ∈ c.core, ∃ ξ : Point → E, ContDiffOn ℝ ∞ ξ closedStrip ∧
    (b.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ

theorem nonempty_realTube (c : StripSectionChart A input output 4 δ) (lower upper : BraneData I M)
    (hc : c.SectionRealized A input output lower upper) (hne : c.region.Nonempty) :
    Nonempty (RealTube c) := by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨cj, hcj, value, tube, r, hr, hValue, hCore, hTubeSmooth, hMap,
    -⟩, -⟩ := hc
  have hcj' := NativeBaseStage.complexJets_eq_canonical cj hcj
  subst hcj'
  have hmem (z : Point) (hz : z ∈ closedStrip) :
      toComplexPoint z ∈ {w : ℂ | (w.re, w.im) ∈ closedStrip} := by
    simpa [toComplexPoint_re, toComplexPoint_im] using hz
  let val : StripW1p δ c.planes 4 → Point → E := fun b z ↦
    if hz : z ∈ closedStrip then value b ⟨toComplexPoint z, hmem z hz⟩ else 0
  obtain ⟨b₀, hb₀⟩ := hne
  let φ : Point × E → (Fin 0 → ℝ) × ℂ × E := fun p ↦ (0, toComplexPoint p.1, p.2)
  have hφ : ContMDiff 𝓘(ℝ, Point × E) 𝓘(ℝ, (Fin 0 → ℝ) × ℂ × E) ∞ φ := by
    apply ContDiff.contMDiff
    exact contDiff_const.prodMk
      ((Complex.equivRealProdCLM.symm.toContinuousLinearMap.contDiff.comp contDiff_fst).prodMk
        contDiff_snd)
  have hmaps : MapsTo φ (closedStrip ×ˢ ball (0 : E) r)
      {q | (∃ b ∈ c.region, (fun _ ↦ (0 : Fin 0 → ℝ)) b = q.1) ∧
        q.2.1 ∈ {w : ℂ | (w.re, w.im) ∈ closedStrip} ∧ ‖q.2.2‖ < r} := by
    rintro ⟨z, y⟩ ⟨hz, hy⟩
    exact ⟨⟨b₀, hb₀, Subsingleton.elim _ _⟩, hmem z hz, mem_ball_zero_iff.1 hy⟩
  refine ⟨⟨val, ?_, fun p ↦ tube (φ p), r, hr, hTubeSmooth.comp hφ.contMDiffOn hmaps, ?_, ?_, ?_⟩⟩
  · intro b v t z
    by_cases hz : z ∈ closedStrip
    · simp only [val, hz, dite_true, map_add, map_smul, ContinuousMap.add_apply,
        ContinuousMap.smul_apply]
    · simp only [val, hz, dite_false, smul_zero, add_zero]
  · intro b hb z hz
    obtain ⟨h₁, h₂⟩ := hMap b hb ⟨toComplexPoint z, hmem z hz⟩
    simp only [ContinuousLinearMap.id_apply] at h₁ h₂
    refine ⟨mem_ball_zero_iff.2 (by simpa only [val, hz, dite_true] using h₁), ?_⟩
    simp only [val, hz, dite_true, φ]
    have hz' : ((toComplexPoint z).re, (toComplexPoint z).im) = z := by
      rw [toComplexPoint_re, toComplexPoint_im]
    simpa only [hz'] using h₂
  · intro ξ v hξ hv z hz
    let ξc : ℂ → E := ξ ∘ Complex.equivRealProdCLM
    have hξc : ContDiffOn ℝ ∞ ξc {w : ℂ | (w.re, w.im) ∈ closedStrip} :=
      hξ.comp Complex.equivRealProdCLM.toContinuousLinearMap.contDiff.contDiffOn (fun _ hw ↦ hw)
    have he : (fun w : ℝ × ℝ ↦ ξc (w.1 + w.2 * Complex.I)) = ξ := by
      funext w
      simp only [ξc, comp_apply]
      rw [← Complex.equivRealProdCLM_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    have hraw := (stripComplexJets_raw_iff v ξc).2 (by rw [he]; exact hv)
    have h := hValue ξc v hξc hraw ⟨toComplexPoint z, hmem z hz⟩
    simp only [val, hz, dite_true]
    refine h.trans ?_
    simp only [ξc, comp_apply, toComplexPoint, ContinuousLinearEquiv.apply_symm_apply]
  · intro b hb
    exact (NativeBaseStage.stripComplex_represented_iff_real b).1 (hCore b hb)

section Realized

variable {c : StripSectionChart A input output 4 δ} {lower upper : BraneData I M}
  (hc : c.SectionRealized A input output lower upper)
include hc

theorem sr_isOpen : IsOpen c.region := hc.2.2.2.2.1

theorem sr_core_subset : c.core ⊆ c.region := hc.2.2.2.2.2.1

theorem sr_dense : c.region ⊆ closure c.core := hc.2.2.2.2.2.2.1

theorem sr_smooth : ContDiffOn ℝ ∞ c.sectionMap c.region := hc.2.2.2.2.2.2.2.1

theorem sr_coreResidual : ∀ b ∈ c.core,
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (stripMap (c.map b)) closedStrip ∧
      (c.sectionMap b : ℝ × ℝ → E) =ᵐ[μ]
        (fun w ↦ Real.exp (δ * |w.1|) • c.frame b w (stripResidual A (c.map b) w)) :=
  hc.2.2.2.2.2.2.2.2.2.1

theorem sr_lower : ∀ b ∈ c.core, ∀ s v,
    (c.frame b (s, 0) v ∈ c.planes false s ↔ lower.TangentAt (stripMap (c.map b) (s, 0)) v) :=
  hc.2.2.2.2.2.2.2.2.2.2.1

theorem sr_upper : ∀ b ∈ c.core, ∀ s v,
    (c.frame b (s, 1) v ∈ c.planes true s ↔ upper.TangentAt (stripMap (c.map b) (s, 1)) v) :=
  hc.2.2.2.2.2.2.2.2.2.2.2.1

theorem sr_norm : ∃ C : ℝ, 0 < C ∧ ∀ b ∈ c.region, ∀ w ∈ closedStrip, ∀ v,
    ‖c.frame b w v‖ ≤ C * ‖tangentSpaceCastModel I (stripMap (c.map b) w) v‖ ∧
      ‖tangentSpaceCastModel I (stripMap (c.map b) w) v‖ ≤ C * ‖c.frame b w v‖ :=
  hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end Realized

namespace RealTube

variable {c : StripSectionChart A input output 4 δ} (R : RealTube c)

/-- Points of the tube. -/
theorem fibre_contMDiffAt {z : Point} (hz : z ∈ closedStrip) {y : E} (hy : y ∈ ball (0 : E) R.radius) :
    ContMDiffAt 𝓘(ℝ, E) I ∞ (fun y' ↦ R.tube (z, y')) y := by
  have hm : MapsTo (fun y' : E ↦ ((z, y') : Point × E)) (ball 0 R.radius)
      (closedStrip ×ˢ ball 0 R.radius) := fun y' hy' ↦ ⟨hz, hy'⟩
  have h : ContMDiffOn 𝓘(ℝ, E) I ∞ (fun y' ↦ R.tube (z, y')) (ball 0 R.radius) :=
    R.smooth.comp ((contDiff_const (c := z)).prodMk contDiff_id).contMDiff.contMDiffOn hm
  exact h.contMDiffAt (isOpen_ball.mem_nhds hy)

theorem mfderiv_congr_point {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : M → F) {x x' : M} (h : x = x') (v : E) :
    (mfderiv I 𝓘(ℝ, F) f x v : F) = mfderiv I 𝓘(ℝ, F) f x' v := by
  subst h
  rfl

section Frame

variable {lower upper : BraneData I M} (hc : c.SectionRealized A input output lower upper)
include hc

/-- **Frame on the core.** The inverse frame of a core state is the fibre differential of the tube, in
the direction of every smooth realized jet. -/
theorem frame_symm_apply {b : StripW1p δ c.planes 4} (hb : b ∈ c.core) {ξ : Point → E}
    {v : StripW1p δ c.planes 4} (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hv : (v.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ) {z : Point} (hz : z ∈ closedStrip) :
    ((c.frame b z).symm (ξ z) : E) =
      (mfderiv 𝓘(ℝ, E) I (fun y ↦ R.tube (z, y)) (R.val b z) (ξ z) : E) := by
  obtain ⟨-, -, -, -, hRegOpen, hCoreSub, -, -, -, -, -, -, -, hDeriv, -⟩ := hc
  have hbR : b ∈ c.region := hCoreSub hb
  have hd := hDeriv b hb ξ v hξ hv z hz
  let F : E → M := fun y ↦ R.tube (z, y)
  let γ : ℝ → E := fun t ↦ R.val b z + t • ξ z
  have hγ0 : γ 0 = R.val b z := by simp [γ]
  have hF : MDifferentiableAt 𝓘(ℝ, E) I F (γ 0) := by
    rw [hγ0]
    exact (R.fibre_contMDiffAt hz (R.map_eq b hbR z hz).1).mdifferentiableAt (by simp)
  have hγ' : HasDerivAt γ (ξ z) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (ξ z)).const_add (R.val b z)
    simpa [γ] using h
  have hγ : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E) γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ z)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 hγ'.hasFDerivAt
  have hcomp := hF.hasMFDerivAt.comp 0 hγ
  have hcont : Tendsto (fun t : ℝ ↦ b + t • v) (𝓝 0) (𝓝 b) := by
    have h : Continuous (fun t : ℝ ↦ b + t • v) := continuous_const.add (continuous_id.smul continuous_const)
    simpa using h.tendsto 0
  have heq : (fun t : ℝ ↦ stripMap (c.map (b + t • v)) z) =ᶠ[𝓝 0] F ∘ γ := by
    filter_upwards [hcont.eventually (hRegOpen.mem_nhds hbR)] with t ht
    rw [(R.map_eq _ ht z hz).2, R.val_add_smul, R.val_eq ξ v hξ hv z hz]
    rfl
  have hcomp' := hcomp.congr_of_eventuallyEq heq
  have hE := hd.mfderiv.symm.trans hcomp'.mfderiv
  have h0 := DFunLike.congr_fun hE (1 : ℝ)
  have e1 : ((1 : ℝ →L[ℝ] ℝ).smulRight ((c.frame b z).symm (ξ z))) (1 : ℝ) =
      ((c.frame b z).symm (ξ z) : E) := by simp
  have e2 : ((mfderiv 𝓘(ℝ, E) I F (γ 0)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ z))) (1 : ℝ) =
      (mfderiv 𝓘(ℝ, E) I F (γ 0) (ξ z) : E) := by simp
  have h1 : ((c.frame b z).symm (ξ z) : E) = (mfderiv 𝓘(ℝ, E) I F (γ 0) (ξ z) : E) := by
    rw [← e1, ← e2]
    exact h0
  have key : ∀ y : E, y = R.val b z →
      (mfderiv 𝓘(ℝ, E) I F y (ξ z) : E) = mfderiv 𝓘(ℝ, E) I F (R.val b z) (ξ z) := by
    rintro y rfl; rfl
  exact h1.trans (key _ hγ0)

/-- At interior points the frame identification holds for every vector. -/
theorem frame_symm_apply_interior {b : StripW1p δ c.planes 4} (hb : b ∈ c.core) {z : Point}
    (hz : z ∈ openStrip) (e : E) :
    ((c.frame b z).symm e : E) = (mfderiv 𝓘(ℝ, E) I (fun y ↦ R.tube (z, y)) (R.val b z) e : E) := by
  obtain ⟨ξ, hξ, hcs, hzero, hξz⟩ := exists_interior_bump hz e
  obtain ⟨v, hv, -⟩ := mem_stripW1p_of_hasCompactSupport δ c.planes hξ hcs
    (fun s ↦ ⟨by rw [(hzero s).1]; exact zero_mem _, by rw [(hzero s).2]; exact zero_mem _⟩)
  have h := R.frame_symm_apply hc hb hξ hv (Ioo_subset_Icc_self hz)
  rwa [hξz] at h

end Frame

/-! ## The ambient tube -/

section Ambient

variable (i : M → W) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i)

/-- The ambient tube `τ = i ∘ tube`. -/
def ambient (p : Point × E) : W := i (R.tube p)

include hi in
theorem contDiffOn_ambient :
    ContDiffOn ℝ ∞ (R.ambient i) (closedStrip ×ˢ ball 0 R.radius) :=
  contMDiffOn_iff_contDiffOn.1 (hi.comp_contMDiffOn R.smooth)

include hi in
theorem vertical_ambient_apply {z : Point} (hz : z ∈ closedStrip) {y : E}
    (hy : y ∈ ball (0 : E) R.radius) (e : E) :
    vertical (R.ambient i) z y e =
      mfderiv I 𝓘(ℝ, W) i (R.tube (z, y)) (mfderiv 𝓘(ℝ, E) I (fun y' ↦ R.tube (z, y')) y e) := by
  have hF := (R.fibre_contMDiffAt hz hy).mdifferentiableAt (by simp)
  have hI : MDifferentiableAt I 𝓘(ℝ, W) i (R.tube (z, y)) := hi.mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply y hI hF e
  rw [mfderiv_eq_fderiv] at h
  exact h

variable {lower upper : BraneData I M} (hc : c.SectionRealized A input output lower upper)

include hc hi in
/-- On the core, along a smooth realized jet (also at boundary points): the ambient fibre derivative is
the ambient differential of the inverse frame. -/
theorem vertical_ambient_frame {b : StripW1p δ c.planes 4} (hb : b ∈ c.core) {ξ : Point → E}
    {v : StripW1p δ c.planes 4} (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hv : (v.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ) {z : Point} (hz : z ∈ closedStrip) :
    vertical (R.ambient i) z (R.val b z) (ξ z) =
      mfderiv I 𝓘(ℝ, W) i (stripMap (c.map b) z) ((c.frame b z).symm (ξ z)) := by
  have hm := R.map_eq b (sr_core_subset hc hb) z hz
  rw [R.vertical_ambient_apply i hi hz hm.1, ← R.frame_symm_apply hc hb hξ hv hz]
  exact mfderiv_congr_point i hm.2.symm _

include hc hi in
theorem vertical_ambient_frame_interior {b : StripW1p δ c.planes 4} (hb : b ∈ c.core) {z : Point}
    (hz : z ∈ openStrip) (e : E) :
    vertical (R.ambient i) z (R.val b z) e =
      mfderiv I 𝓘(ℝ, W) i (stripMap (c.map b) z) ((c.frame b z).symm e) := by
  have hm := R.map_eq b (sr_core_subset hc hb) z (Ioo_subset_Icc_self hz)
  rw [R.vertical_ambient_apply i hi (Ioo_subset_Icc_self hz) hm.1,
    ← R.frame_symm_apply_interior hc hb hz e]
  exact mfderiv_congr_point i hm.2.symm _

include hc hi in
theorem injective_vertical_ambient (hiInj : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) i x))
    {b : StripW1p δ c.planes 4} (hb : b ∈ c.core) {z : Point} (hz : z ∈ openStrip) :
    Injective (vertical (R.ambient i) z (R.val b z)) := by
  intro e e' h
  rw [R.vertical_ambient_frame_interior i hi hc hb hz, R.vertical_ambient_frame_interior i hi hc hb hz]
    at h
  exact (c.frame b z).symm.injective (hiInj _ h)

include hc hi in
/-- **The frame is the Gram readout of the ambient differential.** -/
theorem frame_apply_eq_readout (hiInj : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) i x))
    {b : StripW1p δ c.planes 4} (hb : b ∈ c.core) {z : Point} (hz : z ∈ openStrip)
    (y : TangentSpace I (stripMap (c.map b) z)) :
    c.frame b z y = cobordismFixedBoundary_smoothLeftInverse (vertical (R.ambient i) z (R.val b z))
      (mfderiv I 𝓘(ℝ, W) i (stripMap (c.map b) z) y) := by
  have h := R.vertical_ambient_frame_interior i hi hc hb hz (c.frame b z y)
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  rw [← h]
  exact (cobordismFixedBoundary_smoothLeftInverse_left _
    (R.injective_vertical_ambient i hi hc hiInj hb hz) _).symm

include hc hi in
/-- **The ambient strip residual of a core map** is the ambient residual of the tube along the smooth
fibre coordinate of the state. -/
theorem ambient_stripResidual (Jt : ℝ × W → W →L[ℝ] W)
    (hJt : ∀ t x v, Jt (t, i x) (mfderiv I 𝓘(ℝ, W) i x v) =
      mfderiv I 𝓘(ℝ, W) i x (A.complexStructure.tangentEndomorphism (t, x) v))
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    {b : StripW1p δ c.planes 4} (hb : b ∈ c.core) {ξ : Point → E} (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hjet : (b.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ) {z : Point} (hz : z ∈ openStrip) :
    mfderiv I 𝓘(ℝ, W) i (stripMap (c.map b) z) (stripResidual A (c.map b) z) =
      tubeAmbientResidual Jt (R.ambient i) z (pointJet ξ z) := by
  have hbR := sr_core_subset hc hb
  have hzc : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hn : closedStrip ∈ 𝓝 z := closedStrip_mem_nhds hz
  have hsm : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (c.map b)) closedStrip :=
    (sr_coreResidual hc b hb).1
  have hmd : MDifferentiableAt 𝓘(ℝ, Point) I (stripMap (c.map b)) z :=
    ((hsm z hzc).contMDiffAt hn).mdifferentiableAt (by simp)
  have hval (z' : Point) (hz' : z' ∈ closedStrip) : R.val b z' = ξ z' := R.val_eq ξ b hξ hjet z' hz'
  have hball : ξ z ∈ ball (0 : E) R.radius := by rw [← hval z hzc]; exact (R.map_eq b hbR z hzc).1
  have hev : (i ∘ stripMap (c.map b)) =ᶠ[𝓝 z] fun z' ↦ R.ambient i (z', ξ z') := by
    filter_upwards [hn] with z' hz'
    simp only [comp_apply, ambient, (R.map_eq b hbR z' hz').2, hval z' hz']
  have hτd : DifferentiableAt ℝ (R.ambient i) (z, ξ z) :=
    ((R.contDiffOn_ambient i hi).contDiffAt (prod_mem_nhds hn (isOpen_ball.mem_nhds hball))).differentiableAt
      (by simp)
  have hξd : DifferentiableAt ℝ ξ z := ((hξ z hzc).contDiffAt hn).differentiableAt (by simp)
  have hD (v : Point) : mfderiv I 𝓘(ℝ, W) i (stripMap (c.map b) z)
      (mfderiv 𝓘(ℝ, Point) I (stripMap (c.map b)) z v) =
        horizontal (R.ambient i) z (ξ z) v + vertical (R.ambient i) z (ξ z) (fderiv ℝ ξ z v) := by
    have h := mfderiv_comp_apply z (hi.mdifferentiableAt (by simp)) hmd v
    rw [mfderiv_eq_fderiv, hev.fderiv_eq] at h
    rw [← h]
    exact fderiv_tube_section_apply hτd hξd v
  have hx : i (stripMap (c.map b) z) = R.ambient i (z, ξ z) := by
    simp only [ambient, (R.map_eq b hbR z hzc).2, hval z hzc]
  have hT : stripTimeDerivative A (c.map b) z = mfderiv 𝓘(ℝ, Point) I (stripMap (c.map b)) z (0, 1) := by
    rw [stripTimeDerivative, show (fun x ↦ A.hamiltonian (z.2, x)) = fun _ ↦ 0 from funext (hZero z.2),
      SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero]
  simp only [stripResidual]
  rw [hT, map_add, ← hJt, hD, hD, hx]
  simp only [tubeAmbientResidual, pointJet, add_assoc]

include hc hi in
/-- **Core formula.** -/
theorem frame_stripResidual_eq (hiInj : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) i x))
    (Jt : ℝ × W → W →L[ℝ] W)
    (hJt : ∀ t x v, Jt (t, i x) (mfderiv I 𝓘(ℝ, W) i x v) =
      mfderiv I 𝓘(ℝ, W) i x (A.complexStructure.tangentEndomorphism (t, x) v))
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    {b : StripW1p δ c.planes 4} (hb : b ∈ c.core) {ξ : Point → E} (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hjet : (b.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ) {z : Point} (hz : z ∈ openStrip) :
    c.frame b z (stripResidual A (c.map b) z) = tubeResidual Jt (R.ambient i) z (pointJet ξ z) := by
  rw [R.frame_apply_eq_readout i hi hc hiInj hb hz,
    R.ambient_stripResidual i hi hc Jt hJt hZero hb hξ hjet hz, tubeResidual,
    R.val_eq ξ b hξ hjet z (Ioo_subset_Icc_self hz)]
  rfl

include hc hi in
/-- **The derivative of the chart section at a core state** is, for every direction, the pointwise
derivative of the weighted residual readout of the ambient tube. -/
theorem fderiv_sectionMap_ae (hiInj : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) i x))
    (Jt : ℝ × W → W →L[ℝ] W)
    (hJt : ∀ t x v, Jt (t, i x) (mfderiv I 𝓘(ℝ, W) i x v) =
      mfderiv I 𝓘(ℝ, W) i x (A.complexStructure.tangentEndomorphism (t, x) v))
    (hJs : ∀ t x, ContDiffAt ℝ 1 Jt (t, i x))
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    {b₀ : StripW1p δ c.planes 4} (hb₀ : b₀ ∈ c.core) {ξ₀ : Point → E}
    (hξ₀ : ContDiffOn ℝ ∞ ξ₀ closedStrip) (hjet₀ : (b₀.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ₀)
    (k : StripW1p δ c.planes 4) :
    (fderiv ℝ c.sectionMap b₀ k : Point → E) =ᵐ[μ] fun z ↦
      Real.exp (δ * |z.1|) • fderiv ℝ (tubeResidual Jt (R.ambient i) z) (pointJet ξ₀ z)
        (Real.exp (-(δ * |z.1|)) • k.val z) := by
  have hb₀R := sr_core_subset hc hb₀
  have hf : HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap b₀) b₀ :=
    (((sr_smooth hc).contDiffAt ((sr_isOpen hc).mem_nhds hb₀R)).differentiableAt
      (by simp)).hasFDerivAt
  let ι := (StripW1p δ c.planes 4).subtypeL
  let N : Point → E × E × E → E := fun z y ↦
    Real.exp (δ * |z.1|) • tubeResidual Jt (R.ambient i) z (Real.exp (-(δ * |z.1|)) • y)
  let D : Point → (E × E × E) →L[ℝ] E := fun z ↦
    Real.exp (δ * |z.1|) • (fderiv ℝ (tubeResidual Jt (R.ambient i) z) (pointJet ξ₀ z)).comp
      (Real.exp (-(δ * |z.1|)) • ContinuousLinearMap.id ℝ (E × E × E))
  have hscale (z : Point) (q : E × E × E) :
      Real.exp (-(δ * |z.1|)) • (Real.exp (δ * |z.1|) • q) = q := by
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have hN : ∀ b ∈ c.core, (c.sectionMap b : Point → E) =ᵐ[μ] fun z ↦ N z (ι b z) := by
    intro b hb
    obtain ⟨ξ, hξ, hjet⟩ := R.core_smooth b hb
    filter_upwards [(sr_coreResidual hc b hb).2, hjet, openStrip_ae] with z h₁ h₂ hz
    change _ = N z (b.val z)
    rw [h₁, h₂, stripJet_eq_smul_pointJet δ ξ hz]
    simp only [N, hscale]
    rw [R.frame_stripResidual_eq i hi hc hiInj Jt hJt hZero hb hξ hjet hz]
  have hD : ∀ᵐ z ∂μ, HasFDerivAt (N z) (D z) (ι b₀ z) := by
    filter_upwards [hjet₀, openStrip_ae] with z h₂ hz
    have hzc : z ∈ closedStrip := Ioo_subset_Icc_self hz
    have hval : R.val b₀ z = ξ₀ z := R.val_eq ξ₀ b₀ hξ₀ hjet₀ z hzc
    have hball : ξ₀ z ∈ ball (0 : E) R.radius := by
      rw [← hval]; exact (R.map_eq b₀ hb₀R z hzc).1
    have hτ2 : ContDiffAt ℝ 2 (R.ambient i) (z, ξ₀ z) :=
      ((R.contDiffOn_ambient i hi).contDiffAt
        (prod_mem_nhds (closedStrip_mem_nhds hz) (isOpen_ball.mem_nhds hball))).of_le (by simp)
    have hJ1 : ContDiffAt ℝ 1 Jt (z.2, R.ambient i (z, ξ₀ z)) := hJs z.2 _
    have hinj : Injective (vertical (R.ambient i) z (ξ₀ z)) := by
      rw [← hval]; exact R.injective_vertical_ambient i hi hc hiInj hb₀ hz
    have hR : DifferentiableAt ℝ (tubeResidual Jt (R.ambient i) z) (pointJet ξ₀ z) :=
      (contDiffAt_tubeResidual hτ2 hJ1 hinj _).differentiableAt one_ne_zero
    change HasFDerivAt (N z) (D z) (b₀.val z)
    rw [h₂, stripJet_eq_smul_pointJet δ ξ₀ hz]
    have hlin : HasFDerivAt (fun y : E × E × E ↦ Real.exp (-(δ * |z.1|)) • y)
        (Real.exp (-(δ * |z.1|)) • ContinuousLinearMap.id ℝ (E × E × E))
        (Real.exp (δ * |z.1|) • pointJet ξ₀ z) :=
      (Real.exp (-(δ * |z.1|)) • ContinuousLinearMap.id ℝ (E × E × E)).hasFDerivAt
    have hR' : HasFDerivAt (tubeResidual Jt (R.ambient i) z)
        (fderiv ℝ (tubeResidual Jt (R.ambient i) z) (pointJet ξ₀ z))
        ((fun y : E × E × E ↦ Real.exp (-(δ * |z.1|)) • y) (Real.exp (δ * |z.1|) • pointJet ξ₀ z)) := by
      simp only [hscale]
      exact hR.hasFDerivAt
    exact (hR'.comp _ hlin).const_smul _
  have hmain := fderiv_ae_of_core_formula ι c.sectionMap (fderiv ℝ c.sectionMap b₀) hf
    (sr_isOpen hc) hb₀R (sr_dense hc) hb₀ N D hN hD k
  filter_upwards [hmain] with z hz
  rw [hz]
  rfl

end Ambient

end RealTube

end JainFirst.Unconditional.CylindricalRegularity.Conjugacy
