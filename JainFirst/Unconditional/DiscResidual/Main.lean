module

public import JainFirst.Unconditional.DiscResidual.Pointwise

/-!
# The weighted residual of the actual disc preglue tends to zero

Action `face-pregluing--disc-residual`, Agent B.

From the pointwise bound `residualNorm ≤ C · profile ε ζ` (`exists_residualNorm_le_profile`,
`Pointwise.lean`) and the plane analysis of the profile (`Profile.lean`, Agent A):

* (D4) `exists_weighted_lintegral_residual_le`: `∫⁻ (exp(δ|z.1|) · residualNorm)⁴ over the open
  strip ≤ (C exp(δ(|node| + 1/4)))⁴ ε²`, one `C` before the node, the scale and the weight;
  `weightedResidualL4` is its fourth root and `tendsto_weightedResidualL4` its limit `0` as
  `ε → 0⁺`.
* (D5) `exists_stripLp_of_le_residualNorm`: every a.e.-strongly measurable representation `f`
  of the weighted residual, `‖f z‖ ≤ B exp(δ|z.1|) residualNorm`, is an element of the strip
  equation space `StripLp 4` of norm `≤ B C exp(δ(|node| + 1/4)) √ε`;
  `exists_stripLp_frame_residual`: the same for `exp(δ|z.1|) • Φ z (stripResidual …)` in every
  frame `Φ` bounded by the datum's metric.
* (D6) `exists_common_residualNorm_le_profile` and its `L⁴`/`StripLp` consequences: one constant
  for every member of a finite family of holomorphic attached discs of the same datum.
-/

@[expose] public noncomputable section

open Bundle Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscResidual

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.NativeDiscFacePreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {x : HamiltonianChord A L₀ L₁} {upper : Bool}

/-! ### From a pointwise profile bound to the weighted `L⁴` statements -/

section Generic

variable (A) (upper : Bool) (node : ℝ) {ε C : ℝ} (m : C(ChordInterval × ChordInterval, M))

theorem lintegral_residual_le_of_profile (hC : 0 ≤ C) (hε : 0 < ε) (hε1 : ε ≤ 1) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (h : ∀ z ∈ Floer.openStrip,
      residualNorm A m z ≤ C * profile ε (sideCoordinate upper node z)) :
    ∫⁻ z in Floer.openStrip, ENNReal.ofReal (Real.exp (δ * |z.1|) * residualNorm A m z) ^ 4 ≤
      ENNReal.ofReal ((C * profileLpConst * Real.exp (δ * (|node| + 1 / 4))) ^ 4 * ε ^ 2) := by
  have hmain := lintegral_weighted_pow_four_le_of_le_profile upper node (g := residualNorm A m)
    hC hδ hε hε1 (ae_openStrip_of_forall h)
  refine hmain.trans (le_of_eq ?_)
  congr 1
  rw [mul_pow, mul_pow, mul_pow, profileLpConst_pow_four]
  ring

theorem stripLp_of_profile {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hC : 0 ≤ C) (hε : 0 < ε) (hε1 : ε ≤ 1) {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (h : ∀ z ∈ Floer.openStrip,
      residualNorm A m z ≤ C * profile ε (sideCoordinate upper node z))
    {f : ℝ × ℝ → F} (hf : AEStronglyMeasurable f (volume.restrict Floer.openStrip))
    (hfb : ∀ᵐ z ∂(volume.restrict Floer.openStrip),
      ‖f z‖ ≤ B * Real.exp (δ * |z.1|) * residualNorm A m z) :
    ∃ g : StripLp (E := F) 4, (g : ℝ × ℝ → F) =ᵐ[volume.restrict Floer.openStrip] f ∧
      ‖g‖ ≤ B * (C * profileLpConst) * Real.exp (δ * (|node| + 1 / 4)) * Real.sqrt ε := by
  have hbound : ∀ᵐ z ∂(volume.restrict Floer.openStrip),
      ‖f z‖ ≤ (B * C) * Real.exp (δ * |z.1|) * profile ε (sideCoordinate upper node z) := by
    filter_upwards [hfb, Floer.openStrip_ae] with z hz hzs
    calc ‖f z‖ ≤ B * Real.exp (δ * |z.1|) * residualNorm A m z := hz
      _ ≤ B * Real.exp (δ * |z.1|) * (C * profile ε (sideCoordinate upper node z)) := by
          gcongr
          exact h z hzs
      _ = (B * C) * Real.exp (δ * |z.1|) * profile ε (sideCoordinate upper node z) := by ring
  obtain ⟨g, hg, hnorm⟩ := exists_stripLp_of_le_weighted_profile upper node hf
    (mul_nonneg hB hC) hδ hε hε1 hbound
  refine ⟨g, hg, hnorm.trans (le_of_eq ?_)⟩
  ring

end Generic

/-! ### (D4) The weighted `L⁴` bound and its limit -/

/-- (D4) One constant `C`, chosen before the node, the scale and the weight: the weighted
fourth-power integral of the residual of the actual preglue is at most
`(C exp(δ(|node| + 1/4)))⁴ ε²`. -/
theorem exists_weighted_lintegral_residual_le (hω : form.IsNondegenerate)
    (d : AttachedDisc x upper)
    (hd : d.disc.IsHolomorphic (A.complexStructure.freezeSmooth (sideTime upper))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ δ : ℝ, 0 ≤ δ →
      ∫⁻ z in Floer.openStrip,
          ENNReal.ofReal (Real.exp (δ * |z.1|) *
            residualNorm A (compactifiedMap hω d node hε) z) ^ 4 ≤
        ENNReal.ofReal ((C * Real.exp (δ * (|node| + 1 / 4))) ^ 4 * ε ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_residualNorm_le_profile hω d hd
  refine ⟨C * profileLpConst, mul_nonneg hC profileLpConst_pos.le, ?_⟩
  intro node ε hε hε1 δ hδ
  exact lintegral_residual_le_of_profile A upper node _ hC hε hε1 hδ (h node ε hε hε1)

/-- A family of trial maps indexed by the node and the positive scale. -/
abbrev PreglueFamily (M : Type) [TopologicalSpace M] :=
  ∀ (_node ε : ℝ), 0 < ε → C(ChordInterval × ChordInterval, M)

/-- The weighted `L⁴` norm of the residual of a family of trial maps at scale `ε` (the maps are
defined for `0 < ε`; the value `0` is used otherwise). -/
def familyWeightedL4 (A : StripData form) (u : PreglueFamily M) (node δ ε : ℝ) : ℝ≥0∞ :=
  if hε : 0 < ε then
    (∫⁻ z in Floer.openStrip, ENNReal.ofReal (Real.exp (δ * |z.1|) *
      residualNorm A (u node ε hε) z) ^ 4) ^ ((4 : ℝ)⁻¹)
  else 0

/-- The weighted `L⁴` norm of the residual of the actual preglue at scale `ε`. -/
def weightedResidualL4 (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (node δ ε : ℝ) : ℝ≥0∞ :=
  familyWeightedL4 A (fun node _ hε ↦ compactifiedMap hω d node hε) node δ ε

theorem rpow_four_inv_ofReal_le {X ε : ℝ} (hX : 0 ≤ X) (hε : 0 ≤ ε) {L : ℝ≥0∞}
    (h : L ≤ ENNReal.ofReal (X ^ 4 * ε ^ 2)) :
    L ^ ((4 : ℝ)⁻¹) ≤ ENNReal.ofReal (X * Real.sqrt ε) := by
  have hs : Real.sqrt ε ^ 4 = ε ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hε]
  have hX4 : X ^ 4 * ε ^ 2 = (X * Real.sqrt ε) ^ 4 := by rw [mul_pow, hs]
  rw [hX4, ENNReal.ofReal_pow (mul_nonneg hX (Real.sqrt_nonneg _)), ← ENNReal.rpow_natCast] at h
  calc L ^ ((4 : ℝ)⁻¹) ≤ (ENNReal.ofReal (X * Real.sqrt ε) ^ ((4 : ℕ) : ℝ)) ^ ((4 : ℝ)⁻¹) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = ENNReal.ofReal (X * Real.sqrt ε) := by
        rw [Nat.cast_ofNat, ENNReal.rpow_rpow_inv (by norm_num)]

/-- (D4) The weighted `L⁴` norm is `O(√ε)`, with one constant. -/
theorem exists_weightedResidualL4_le (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (hd : d.disc.IsHolomorphic (A.complexStructure.freezeSmooth (sideTime upper))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (node ε : ℝ), 0 < ε → ε ≤ 1 → ∀ δ : ℝ, 0 ≤ δ →
      weightedResidualL4 hω d node δ ε ≤
        ENNReal.ofReal (C * Real.exp (δ * (|node| + 1 / 4)) * Real.sqrt ε) := by
  obtain ⟨C, hC, h⟩ := exists_weighted_lintegral_residual_le hω d hd
  refine ⟨C, hC, fun node ε hε hε1 δ hδ ↦ ?_⟩
  simp only [weightedResidualL4, familyWeightedL4, hε, ↓reduceDIte]
  exact rpow_four_inv_ofReal_le (by positivity) hε.le (h node ε hε hε1 δ hδ)

/-- (D4) For a fixed node and weight, the weighted `L⁴` norm of the residual of the actual
preglue tends to `0` as `ε → 0⁺`. -/
theorem tendsto_weightedResidualL4 (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (hd : d.disc.IsHolomorphic (A.complexStructure.freezeSmooth (sideTime upper)))
    (node : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    Tendsto (fun ε ↦ weightedResidualL4 hω d node δ ε) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := exists_weightedResidualL4_le hω d hd
  have hlim := tendsto_ofReal_mul_sqrt_nhdsGT_zero (C * Real.exp (δ * (|node| + 1 / 4)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) 1 :=
    Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hev] with ε hε
  exact h node ε hε.1 hε.2 δ hδ

/-! ### (D5) Every representation lies in the strip equation space -/

/-- (D5) One constant `C`: every a.e.-strongly measurable function on the open strip bounded by
`B exp(δ|z.1|) residualNorm` is an element of `StripLp 4` of norm
`≤ B C exp(δ(|node| + 1/4)) √ε`. -/
theorem exists_stripLp_of_le_residualNorm (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (hd : d.disc.IsHolomorphic (A.complexStructure.freezeSmooth (sideTime upper))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ (δ B : ℝ), 0 ≤ δ → 0 ≤ B →
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × ℝ → F),
        AEStronglyMeasurable f (volume.restrict Floer.openStrip) →
        (∀ᵐ z ∂(volume.restrict Floer.openStrip),
          ‖f z‖ ≤ B * Real.exp (δ * |z.1|) * residualNorm A (compactifiedMap hω d node hε) z) →
        ∃ g : StripLp (E := F) 4, (g : ℝ × ℝ → F) =ᵐ[volume.restrict Floer.openStrip] f ∧
          ‖g‖ ≤ B * C * Real.exp (δ * (|node| + 1 / 4)) * Real.sqrt ε := by
  obtain ⟨C, hC, h⟩ := exists_residualNorm_le_profile hω d hd
  refine ⟨C * profileLpConst, mul_nonneg hC profileLpConst_pos.le, ?_⟩
  intro node ε hε hε1 δ B hδ hB F _ _ f hf hfb
  exact stripLp_of_profile A upper node _ hC hε hε1 hδ hB (h node ε hε hε1) hf hfb

/-- (D5) The weighted residual read in any frame bounded by the datum's own metric is an element
of `StripLp 4`, with the same constant. -/
theorem exists_stripLp_frame_residual (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (hd : d.disc.IsHolomorphic (A.complexStructure.freezeSmooth (sideTime upper))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ (δ B : ℝ), 0 ≤ δ → 0 ≤ B →
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (Φ : ∀ z : ℝ × ℝ, TangentSpace I (stripMap (compactifiedMap hω d node hε) z) →L[ℝ] F),
        (∀ z ∈ Floer.openStrip, ∀ v, ‖Φ z v‖ ≤
          B * tameNorm A z.2 (stripMap (compactifiedMap hω d node hε) z) v) →
        AEStronglyMeasurable (fun z ↦ Real.exp (δ * |z.1|) •
          Φ z (stripResidual A (compactifiedMap hω d node hε) z))
          (volume.restrict Floer.openStrip) →
        ∃ g : StripLp (E := F) 4,
          (g : ℝ × ℝ → F) =ᵐ[volume.restrict Floer.openStrip] (fun z ↦ Real.exp (δ * |z.1|) •
            Φ z (stripResidual A (compactifiedMap hω d node hε) z)) ∧
          ‖g‖ ≤ B * C * Real.exp (δ * (|node| + 1 / 4)) * Real.sqrt ε := by
  obtain ⟨C, hC, h⟩ := exists_stripLp_of_le_residualNorm hω d hd
  refine ⟨C, hC, ?_⟩
  intro node ε hε hε1 δ B hδ hB F _ _ Φ hΦ hmeas
  refine h node ε hε hε1 δ B hδ hB _ hmeas ?_
  filter_upwards [Floer.openStrip_ae] with z hz
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (δ * |z.1|) * ‖Φ z (stripResidual A (compactifiedMap hω d node hε) z)‖
      ≤ Real.exp (δ * |z.1|) * (B * residualNorm A (compactifiedMap hω d node hε) z) := by
        gcongr
        exact hΦ z hz _
    _ = B * Real.exp (δ * |z.1|) * residualNorm A (compactifiedMap hω d node hε) z := by ring

/-! ### (D6) One constant for a finite carrier -/

/-- A chord of the datum, a side, a disc attached there and its holomorphicity for the datum's
structure frozen at the side time: the input of one disc-face preglue. -/
structure HolomorphicAttachedDisc (A : StripData form) (L₀ L₁ : Set M) where
  /-- The chord of the stationary strip. -/
  chord : HamiltonianChord A L₀ L₁
  /-- The side carrying the disc. -/
  side : Bool
  /-- The attached disc. -/
  disc : AttachedDisc chord side
  /-- Holomorphicity for the datum's structure frozen at the side time. -/
  holomorphic : disc.disc.IsHolomorphic (A.complexStructure.freezeSmooth (sideTime side))

/-- (D6) One constant for every member of a finite family of holomorphic attached discs of the
same datum. -/
theorem exists_common_residualNorm_le_profile (hω : form.IsNondegenerate) {ι : Type*} [Finite ι]
    (m : ι → HolomorphicAttachedDisc A L₀ L₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ι) (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ z ∈ Floer.openStrip,
      residualNorm A (compactifiedMap hω (m i).disc node hε) z ≤
        C * profile ε (sideCoordinate (m i).side node z) := by
  have hall := fun i ↦ exists_residualNorm_le_profile hω (m i).disc (m i).holomorphic
  choose C hC h using hall
  have := Fintype.ofFinite ι
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ ↦ hC i, ?_⟩
  intro i node ε hε hε1 z hz
  have hle : C i ≤ ∑ j, C j := Finset.single_le_sum (fun j _ ↦ hC j) (Finset.mem_univ i)
  refine (h i node ε hε hε1 z hz).trans ?_
  gcongr
  exact profile_sideCoordinate_nonneg _ node hε.le (openStrip_subset_closedStrip hz)

/-- (D6) The weighted `L⁴` bound with one constant for a finite family. -/
theorem exists_common_weighted_lintegral_residual_le (hω : form.IsNondegenerate) {ι : Type*}
    [Finite ι] (m : ι → HolomorphicAttachedDisc A L₀ L₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ι) (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ δ : ℝ, 0 ≤ δ →
      ∫⁻ z in Floer.openStrip,
          ENNReal.ofReal (Real.exp (δ * |z.1|) *
            residualNorm A (compactifiedMap hω (m i).disc node hε) z) ^ 4 ≤
        ENNReal.ofReal ((C * Real.exp (δ * (|node| + 1 / 4))) ^ 4 * ε ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_common_residualNorm_le_profile hω m
  refine ⟨C * profileLpConst, mul_nonneg hC profileLpConst_pos.le, ?_⟩
  intro i node ε hε hε1 δ hδ
  exact lintegral_residual_le_of_profile A (m i).side node _ hC hε hε1 hδ (h i node ε hε hε1)

/-- (D6) Every representation, with one constant for a finite family. -/
theorem exists_common_stripLp_of_le_residualNorm (hω : form.IsNondegenerate) {ι : Type*}
    [Finite ι] (m : ι → HolomorphicAttachedDisc A L₀ L₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ι) (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ (δ B : ℝ), 0 ≤ δ → 0 ≤ B →
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × ℝ → F),
        AEStronglyMeasurable f (volume.restrict Floer.openStrip) →
        (∀ᵐ z ∂(volume.restrict Floer.openStrip), ‖f z‖ ≤
          B * Real.exp (δ * |z.1|) * residualNorm A (compactifiedMap hω (m i).disc node hε) z) →
        ∃ g : StripLp (E := F) 4, (g : ℝ × ℝ → F) =ᵐ[volume.restrict Floer.openStrip] f ∧
          ‖g‖ ≤ B * C * Real.exp (δ * (|node| + 1 / 4)) * Real.sqrt ε := by
  obtain ⟨C, hC, h⟩ := exists_common_residualNorm_le_profile hω m
  refine ⟨C * profileLpConst, mul_nonneg hC profileLpConst_pos.le, ?_⟩
  intro i node ε hε hε1 δ B hδ hB F _ _ f hf hfb
  exact stripLp_of_profile A (m i).side node _ hC hε hε1 hδ hB (h i node ε hε hε1) hf hfb


/-! ### The complete residual control of a family of trial maps -/

/-- The complete residual control, with pointwise constant `C`, of a family `u` of trial maps
inserted on the side `upper`: support (D2), pointwise bound (D3), weighted `L⁴` bound with rate
`ε²` and its limit (D4), and every representation in `StripLp 4` (D5). `profileLpConst` is the
absolute constant of the profile (`Profile.lean`). -/
structure ResidualControl (A : StripData form) (upper : Bool) (u : PreglueFamily M) (C : ℝ) :
    Prop where
  nonneg : 0 ≤ C
  support : ∀ (node ε : ℝ) (hε : 0 < ε), ∀ z ∈ Floer.openStrip,
    1 / 4 ≤ ‖sideCoordinate upper node z‖ → stripResidual A (u node ε hε) z = 0
  pointwise : ∀ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ z ∈ Floer.openStrip,
    residualNorm A (u node ε hε) z ≤ C * profile ε (sideCoordinate upper node z)
  weightedL4 : ∀ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ δ : ℝ, 0 ≤ δ →
    ∫⁻ z in Floer.openStrip,
        ENNReal.ofReal (Real.exp (δ * |z.1|) * residualNorm A (u node ε hε) z) ^ 4 ≤
      ENNReal.ofReal ((C * profileLpConst * Real.exp (δ * (|node| + 1 / 4))) ^ 4 * ε ^ 2)
  weightedL4Norm : ∀ (node ε : ℝ), 0 < ε → ε ≤ 1 → ∀ δ : ℝ, 0 ≤ δ →
    familyWeightedL4 A u node δ ε ≤
      ENNReal.ofReal (C * profileLpConst * Real.exp (δ * (|node| + 1 / 4)) * Real.sqrt ε)
  tendsto : ∀ (node δ : ℝ), 0 ≤ δ →
    Tendsto (fun ε ↦ familyWeightedL4 A u node δ ε) (𝓝[>] 0) (𝓝 0)
  stripLp : ∀ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ (δ B : ℝ), 0 ≤ δ → 0 ≤ B →
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × ℝ → F),
      AEStronglyMeasurable f (volume.restrict Floer.openStrip) →
      (∀ᵐ z ∂(volume.restrict Floer.openStrip),
        ‖f z‖ ≤ B * Real.exp (δ * |z.1|) * residualNorm A (u node ε hε) z) →
      ∃ g : StripLp (E := F) 4, (g : ℝ × ℝ → F) =ᵐ[volume.restrict Floer.openStrip] f ∧
        ‖g‖ ≤ B * (C * profileLpConst) * Real.exp (δ * (|node| + 1 / 4)) * Real.sqrt ε

/-- The support statement and the pointwise bound give the complete residual control. -/
theorem ResidualControl.of_pointwise {u : PreglueFamily M} {C : ℝ} (hC : 0 ≤ C)
    (hsupp : ∀ (node ε : ℝ) (hε : 0 < ε), ∀ z ∈ Floer.openStrip,
      1 / 4 ≤ ‖sideCoordinate upper node z‖ → stripResidual A (u node ε hε) z = 0)
    (h : ∀ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ z ∈ Floer.openStrip,
      residualNorm A (u node ε hε) z ≤ C * profile ε (sideCoordinate upper node z)) :
    ResidualControl A upper u C := by
  have hL4 : ∀ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ δ : ℝ, 0 ≤ δ →
      ∫⁻ z in Floer.openStrip,
          ENNReal.ofReal (Real.exp (δ * |z.1|) * residualNorm A (u node ε hε) z) ^ 4 ≤
        ENNReal.ofReal ((C * profileLpConst * Real.exp (δ * (|node| + 1 / 4))) ^ 4 * ε ^ 2) :=
    fun node ε hε hε1 δ hδ ↦
      lintegral_residual_le_of_profile A upper node _ hC hε hε1 hδ (h node ε hε hε1)
  have hNorm : ∀ (node ε : ℝ), 0 < ε → ε ≤ 1 → ∀ δ : ℝ, 0 ≤ δ →
      familyWeightedL4 A u node δ ε ≤
        ENNReal.ofReal (C * profileLpConst * Real.exp (δ * (|node| + 1 / 4)) * Real.sqrt ε) := by
    intro node ε hε hε1 δ hδ
    simp only [familyWeightedL4, hε, ↓reduceDIte]
    exact rpow_four_inv_ofReal_le (by have := profileLpConst_pos; positivity) hε.le
      (hL4 node ε hε hε1 δ hδ)
  refine ⟨hC, hsupp, h, hL4, hNorm, ?_, ?_⟩
  · intro node δ hδ
    have hlim := tendsto_ofReal_mul_sqrt_nhdsGT_zero
      (C * profileLpConst * Real.exp (δ * (|node| + 1 / 4)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) 1 :=
      Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hev] with ε hε
    exact hNorm node ε hε.1 hε.2 δ hδ
  · intro node ε hε hε1 δ B hδ hB F _ _ f hf hfb
    exact stripLp_of_profile A upper node _ hC hε hε1 hδ hB (h node ε hε hε1) hf hfb

/-- The complete residual control of the actual compactified preglue of a disc holomorphic for
the structure frozen at the side time. -/
theorem exists_residualControl (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (hd : d.disc.IsHolomorphic (A.complexStructure.freezeSmooth (sideTime upper))) :
    ∃ C : ℝ, ResidualControl A upper (fun node _ hε ↦ compactifiedMap hω d node hε) C := by
  obtain ⟨C, hC, h⟩ := exists_residualNorm_le_profile hω d hd
  exact ⟨C, ResidualControl.of_pointwise hC
    (fun node ε hε z hz hfar ↦ stripResidual_compactifiedMap_eq_zero hω d node hε hz hfar) h⟩

/-- (D6) The complete residual control with one constant for every member of a finite family of
holomorphic attached discs of the same datum. -/
theorem exists_common_residualControl (hω : form.IsNondegenerate) {ι : Type*} [Finite ι]
    (m : ι → HolomorphicAttachedDisc A L₀ L₁) :
    ∃ C : ℝ, ∀ i : ι, ResidualControl A (m i).side
      (fun node _ hε ↦ compactifiedMap hω (m i).disc node hε) C := by
  obtain ⟨C, hC, h⟩ := exists_common_residualNorm_le_profile hω m
  exact ⟨C, fun i ↦ ResidualControl.of_pointwise hC
    (fun node ε hε z hz hfar ↦ stripResidual_compactifiedMap_eq_zero hω (m i).disc node hε hz hfar)
    (h i)⟩

end JainFirst.Unconditional.DiscResidual
