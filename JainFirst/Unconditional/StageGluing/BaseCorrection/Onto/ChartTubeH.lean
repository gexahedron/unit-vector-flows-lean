module

public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.ChartTube
public import JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.Residual

/-!
# A realized native chart read through its own tube, with a Hamiltonian (package O2)

Copies of the three residual lemmas of `CylindricalRegularity/Conjugacy/ChartTube.lean:324–451` for a
datum `A` with an **arbitrary** Hamiltonian. The originals assume
`hZero : ∀ t x, A.hamiltonian (t, x) = 0` and use it at exactly one place: in
`RealTube.ambient_stripResidual` (`ChartTube.lean:357–359`), to identify `stripTimeDerivative A u z`
with the plain time derivative `∂ₜu` (`hamiltonianVectorField_const`). Here the Hamiltonian term is
carried instead, through an ambient field `X : ℝ × W → W` extending the Hamiltonian vector field along
`i`:

  `hX : ∀ t x, X (t, i x) = mfderiv I 𝓘(ℝ, W) i x (form.hamiltonianVectorField (fun y ↦ A.hamiltonian (t, y)) x)`,

and the residuals become the `H`-versions of `Onto/Residual.lean`:

* `RealTube.ambient_stripResidualH`: the ambient image of the strip residual of a core map is
  `tubeAmbientResidualH Jt X τ`;
* `RealTube.frame_stripResidual_eqH`: core formula, `tubeResidualH Jt X τ`;
* `RealTube.fderiv_sectionMap_aeH`: the derivative of the chart section at a core point is the
  pointwise derivative of the weighted readout `tubeResidualH Jt X τ` (with `X` of class `C¹` along `i`).

Argument order: the originals' order, with `X hX` (resp. `X hX hXs`) at the position of `hZero`. The
structure `RealTube` and all lemmas not involving the residual are the originals (imported, not edited).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.StageGluing.BaseCorrection.Onto

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)

local instance bo1ChartTubeH_factOneLeFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The ambient strip residual of a core map** (with the Hamiltonian term) is the ambient residual
`tubeAmbientResidualH Jt X` of the tube along the smooth fibre coordinate of the state. -/
theorem RealTube.ambient_stripResidualH {form : SmoothTwoForm I M} {A : StripData form}
    {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} {δ : ℝ}
    {c : StripSectionChart A input output 4 δ} (R : RealTube c)
    (i : M → W) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i) {lower upper : BraneData I M}
    (hc : c.SectionRealized A input output lower upper) (Jt : ℝ × W → W →L[ℝ] W)
    (hJt : ∀ t x v, Jt (t, i x) (mfderiv I 𝓘(ℝ, W) i x v) =
      mfderiv I 𝓘(ℝ, W) i x (A.complexStructure.tangentEndomorphism (t, x) v))
    (X : ℝ × W → W)
    (hX : ∀ t x, X (t, i x) = mfderiv I 𝓘(ℝ, W) i x
      (form.hamiltonianVectorField (fun y ↦ A.hamiltonian (t, y)) x))
    {b : StripW1p δ c.planes 4} (hb : b ∈ c.core) {ξ : Point → E} (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hjet : (b.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ) {z : Point} (hz : z ∈ openStrip) :
    mfderiv I 𝓘(ℝ, W) i (stripMap (c.map b) z) (stripResidual A (c.map b) z) =
      tubeAmbientResidualH Jt X (R.ambient i) z (pointJet ξ z) := by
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
    simp only [comp_apply, RealTube.ambient, (R.map_eq b hbR z' hz').2, hval z' hz']
  have hτd : DifferentiableAt ℝ (R.ambient i) (z, ξ z) :=
    ((R.contDiffOn_ambient i hi).contDiffAt
      (prod_mem_nhds hn (isOpen_ball.mem_nhds hball))).differentiableAt (by simp)
  have hξd : DifferentiableAt ℝ ξ z := ((hξ z hzc).contDiffAt hn).differentiableAt (by simp)
  have hD (v : Point) : mfderiv I 𝓘(ℝ, W) i (stripMap (c.map b) z)
      (mfderiv 𝓘(ℝ, Point) I (stripMap (c.map b)) z v) =
        horizontal (R.ambient i) z (ξ z) v + vertical (R.ambient i) z (ξ z) (fderiv ℝ ξ z v) := by
    have h := mfderiv_comp_apply z (hi.mdifferentiableAt (by simp)) hmd v
    rw [mfderiv_eq_fderiv, hev.fderiv_eq] at h
    rw [← h]
    exact fderiv_tube_section_apply hτd hξd v
  have hx : i (stripMap (c.map b) z) = R.ambient i (z, ξ z) := by
    simp only [RealTube.ambient, (R.map_eq b hbR z hzc).2, hval z hzc]
  simp only [stripResidual]
  -- the only change from the original: the Hamiltonian term of `stripTimeDerivative` is carried
  -- through `hX` instead of being dropped by `hZero`
  rw [map_add, ← hJt, stripTimeDerivative, map_sub, ← hX z.2 (stripMap (c.map b) z), hD, hD, hx]
  simp only [tubeAmbientResidualH, pointJet, add_assoc]

/-- **Core formula** (with the Hamiltonian term). -/
theorem RealTube.frame_stripResidual_eqH {form : SmoothTwoForm I M} {A : StripData form}
    {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} {δ : ℝ}
    {c : StripSectionChart A input output 4 δ} (R : RealTube c)
    (i : M → W) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i) {lower upper : BraneData I M}
    (hc : c.SectionRealized A input output lower upper)
    (hiInj : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) i x))
    (Jt : ℝ × W → W →L[ℝ] W)
    (hJt : ∀ t x v, Jt (t, i x) (mfderiv I 𝓘(ℝ, W) i x v) =
      mfderiv I 𝓘(ℝ, W) i x (A.complexStructure.tangentEndomorphism (t, x) v))
    (X : ℝ × W → W)
    (hX : ∀ t x, X (t, i x) = mfderiv I 𝓘(ℝ, W) i x
      (form.hamiltonianVectorField (fun y ↦ A.hamiltonian (t, y)) x))
    {b : StripW1p δ c.planes 4} (hb : b ∈ c.core) {ξ : Point → E} (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hjet : (b.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ) {z : Point} (hz : z ∈ openStrip) :
    c.frame b z (stripResidual A (c.map b) z) = tubeResidualH Jt X (R.ambient i) z (pointJet ξ z) := by
  rw [R.frame_apply_eq_readout i hi hc hiInj hb hz,
    RealTube.ambient_stripResidualH R i hi hc Jt hJt X hX hb hξ hjet hz, tubeResidualH,
    R.val_eq ξ b hξ hjet z (Ioo_subset_Icc_self hz)]
  rfl

/-- **The derivative of the chart section at a core state** (with the Hamiltonian term) is, for every
direction, the pointwise derivative of the weighted residual readout `tubeResidualH Jt X` of the
ambient tube. -/
theorem RealTube.fderiv_sectionMap_aeH {form : SmoothTwoForm I M} {A : StripData form}
    {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} {δ : ℝ}
    {c : StripSectionChart A input output 4 δ} (R : RealTube c)
    (i : M → W) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i) {lower upper : BraneData I M}
    (hc : c.SectionRealized A input output lower upper)
    (hiInj : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) i x))
    (Jt : ℝ × W → W →L[ℝ] W)
    (hJt : ∀ t x v, Jt (t, i x) (mfderiv I 𝓘(ℝ, W) i x v) =
      mfderiv I 𝓘(ℝ, W) i x (A.complexStructure.tangentEndomorphism (t, x) v))
    (hJs : ∀ t x, ContDiffAt ℝ 1 Jt (t, i x))
    (X : ℝ × W → W)
    (hX : ∀ t x, X (t, i x) = mfderiv I 𝓘(ℝ, W) i x
      (form.hamiltonianVectorField (fun y ↦ A.hamiltonian (t, y)) x))
    (hXs : ∀ t x, ContDiffAt ℝ 1 X (t, i x))
    {b₀ : StripW1p δ c.planes 4} (hb₀ : b₀ ∈ c.core) {ξ₀ : Point → E}
    (hξ₀ : ContDiffOn ℝ ∞ ξ₀ closedStrip) (hjet₀ : (b₀.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ₀)
    (k : StripW1p δ c.planes 4) :
    (fderiv ℝ c.sectionMap b₀ k : Point → E) =ᵐ[μ] fun z ↦
      Real.exp (δ * |z.1|) • fderiv ℝ (tubeResidualH Jt X (R.ambient i) z) (pointJet ξ₀ z)
        (Real.exp (-(δ * |z.1|)) • k.val z) := by
  have hb₀R := sr_core_subset hc hb₀
  have hf : HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap b₀) b₀ :=
    (((sr_smooth hc).contDiffAt ((sr_isOpen hc).mem_nhds hb₀R)).differentiableAt
      (by simp)).hasFDerivAt
  let ι := (StripW1p δ c.planes 4).subtypeL
  let N : Point → E × E × E → E := fun z y ↦
    Real.exp (δ * |z.1|) • tubeResidualH Jt X (R.ambient i) z (Real.exp (-(δ * |z.1|)) • y)
  let D : Point → (E × E × E) →L[ℝ] E := fun z ↦
    Real.exp (δ * |z.1|) • (fderiv ℝ (tubeResidualH Jt X (R.ambient i) z) (pointJet ξ₀ z)).comp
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
    rw [RealTube.frame_stripResidual_eqH R i hi hc hiInj Jt hJt X hX hb hξ hjet hz]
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
    have hX1 : ContDiffAt ℝ 1 X (z.2, R.ambient i (z, ξ₀ z)) := hXs z.2 _
    have hinj : Injective (vertical (R.ambient i) z (ξ₀ z)) := by
      rw [← hval]; exact R.injective_vertical_ambient i hi hc hiInj hb₀ hz
    have hR : DifferentiableAt ℝ (tubeResidualH Jt X (R.ambient i) z) (pointJet ξ₀ z) :=
      (contDiffAt_tubeResidualH hτ2 hJ1 hX1 hinj _).differentiableAt one_ne_zero
    change HasFDerivAt (N z) (D z) (b₀.val z)
    rw [h₂, stripJet_eq_smul_pointJet δ ξ₀ hz]
    have hlin : HasFDerivAt (fun y : E × E × E ↦ Real.exp (-(δ * |z.1|)) • y)
        (Real.exp (-(δ * |z.1|)) • ContinuousLinearMap.id ℝ (E × E × E))
        (Real.exp (δ * |z.1|) • pointJet ξ₀ z) :=
      (Real.exp (-(δ * |z.1|)) • ContinuousLinearMap.id ℝ (E × E × E)).hasFDerivAt
    have hR' : HasFDerivAt (tubeResidualH Jt X (R.ambient i) z)
        (fderiv ℝ (tubeResidualH Jt X (R.ambient i) z) (pointJet ξ₀ z))
        ((fun y : E × E × E ↦ Real.exp (-(δ * |z.1|)) • y)
          (Real.exp (δ * |z.1|) • pointJet ξ₀ z)) := by
      simp only [hscale]
      exact hR.hasFDerivAt
    exact (hR'.comp _ hlin).const_smul _
  have hmain := fderiv_ae_of_core_formula ι c.sectionMap (fderiv ℝ c.sectionMap b₀) hf
    (sr_isOpen hc) hb₀R (sr_dense hc) hb₀ N D hN hD k
  filter_upwards [hmain] with z hz
  rw [hz]
  rfl

end JainFirst.Unconditional.StageGluing.BaseCorrection.Onto
