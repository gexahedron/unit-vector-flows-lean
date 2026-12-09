module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored
import all JainFirst.Native.SliceStationaryStrips

/-!
# Native continuation solutions are zeros of the restored breaking sections: generic layer

Blueprint action `continuation-maps--breaking-native-zero-readback` (lane
`continuation_breaking_zero_readback`): "For any sufficiently long retained breaking preglue, every
state y in its coordinate region whose literal tube map is a native solution of K satisfies
F_b,R(y)=0 in the retained L⁴ target." Assumptions of the record: the reverse readback is proved for
the ACTUAL restored section, including its nonzero centre residual.

This file proves the readback for EVERY record `W : FramedSectionAt K δ … A centre` of the frames
lane (`continuation-maps--breaking-uniform-frames`), hence for every member of every admissible type
of retained families (`BreakingFrameFamily`, `NegativeBreakingFrames`, `PositiveBreakingFrames`, the
compact and moving class types), in particular for the retained one and for any neck-continuous
member a later action re-selects. The section is the field `W.sectionMap`, the RESTORED section
(`W.section_eq`: the completed spatial section plus the offset, whose value at the centre is the
offset, the weighted framed residual of the preglue, `FramedSectionAt.sectionMap_zero_ae`); the
target is `StripLp 4` and equality there is a.e. equality on the open strip.

* `physical_residual_of_restored`: on every smooth state the restored section is
  `exp(δ|s|) · frame · (K residual)`, re-derived from the restored formula `section_eq`, the native
  identifications of the fixed coefficients and the offset (`restoredSection_physical`); the offset
  is accounted for exactly (it is what turns the completed section, zero at the centre, into the
  physical one, nonzero at the centre).
* `sectionMap_eq_zero_of_core_ae`: a smooth state whose map solves `K` a.e. on the open strip is a
  zero; `sectionMap_eq_zero_iff_of_core`: on smooth states this is an equivalence.
* `sectionMap_eq_zero_of_native` (**the record's readback**): a state of the coordinate region whose
  literal tube map is the map of a `K`-strip `ContinuationStrip K lower upper input output` (the same
  `K`, tracks and full ends as the section) is a zero (`core_of_native`, then the physical identity,
  then the native equation of the strip); `sectionMap_eq_zero_of_native_eqOn`: the same when the maps
  agree on the closed strip (`map_eq_of_stripMap_eqOn`); `spatialSection_eq_neg_offset_of_native`: equivalently, the
  completed spatial section at that state is minus the centre value.
* Widened form: `mem_core_of_smooth`, `sectionMap_eq_zero_of_smooth_ae`, `sectionMap_eq_zero_of_smooth`:
  for `0 ≤ δ`, any state of the region whose literal map is smooth on the closed strip and solves
  `K`'s native equation (a.e.) on the open strip is a zero (ends and tracks are automatic,
  finite energy is not used).
* `ZeroReadback T` (fields `native`, `smooth`) for one admissible family `T : BreakingFrameFamily …`,
  for every neck length `R ≥ T.start`, and `zeroReadback` proving it.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationBreakingZeroReadback

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

variable {X H M Amb : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (Point →L[ℝ] F))]
  {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M} {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)} {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F}

/-! ## One framed section -/

section Record

variable {centre : C(Square, M)}

/-- The native equation of a `K`-strip, as the vanishing of `K`'s native residual of its map at
every point of the open strip. -/
theorem continuationNativeResidual_eq_zero_of_strip
    (v : ContinuationStrip K lower upper input output) {z : Point} (hz : z ∈ Floer.openStrip) :
    continuationNativeResidual K v.map z = 0 :=
  v.equation z hz

/-- **The restored physical identity.** On every smooth state of the tube the retained section is
`exp(δ|s|)` times the framed `K` residual of its literal map (weight centred at the original
`s = 0`). Re-derived from the restored formula `section_eq` (completed spatial section plus the
offset), the native identifications `principal_native`, `zeroth_native` of the fixed coefficients and
the offset `offset_ae`, by `restoredSection_physical`; it does not use the field `physical_residual`. -/
theorem physical_residual_of_restored
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    {x : StripW1p δ W.planes 4} (hx : x ∈ W.tube.core) :
    (W.sectionMap x : Point → X) =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.1|) • W.tube.frame x z (continuationNativeResidual K (W.tube.map x) z) := by
  rw [W.section_eq x]
  exact restoredSection_physical W.tube W.background A.domain A.domain_open A.principal A.zeroth
    (A.principal_smooth.mono (prod_mono subset_rfl (ball_subset_ball W.tube_radius.le)))
    (A.zeroth_smooth.mono (prod_mono subset_rfl (ball_subset_ball W.tube_radius.le))) W.offset K
    W.background_mem_domain
    (fun z hz y hy ↦ W.principal_native z hz y (W.tube_radius ▸ hy))
    (fun z hz y hy ↦ W.zeroth_native z hz y (W.tube_radius ▸ hy)) W.offset_ae hx

/-- **Zeros on smooth states.** A smooth state whose literal map solves `K`'s native equation almost
everywhere on the open strip is a zero of the retained restored section in `StripLp 4`. -/
theorem sectionMap_eq_zero_of_core_ae
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    {x : StripW1p δ W.planes 4} (hx : x ∈ W.tube.core)
    (hres : ∀ᵐ z ∂ν, continuationNativeResidual K (W.tube.map x) z = 0) :
    W.sectionMap x = 0 := by
  apply Lp.ext
  filter_upwards [physical_residual_of_restored W hx, hres, Lp.coeFn_zero X 4 ν]
    with z hz hr h0
  rw [hz, h0, hr, _root_.map_zero, smul_zero]
  rfl

/-- **Exactness on smooth states.** On a smooth state the retained restored section vanishes iff
`K`'s native residual of its literal map vanishes almost everywhere on the open strip (the frame is a
linear equivalence and the weight is positive). -/
theorem sectionMap_eq_zero_iff_of_core
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    {x : StripW1p δ W.planes 4} (hx : x ∈ W.tube.core) :
    W.sectionMap x = 0 ↔ ∀ᵐ z ∂ν, continuationNativeResidual K (W.tube.map x) z = 0 := by
  refine ⟨fun h ↦ ?_, sectionMap_eq_zero_of_core_ae W hx⟩
  have h1 := physical_residual_of_restored W hx
  rw [h] at h1
  filter_upwards [h1, Lp.coeFn_zero X 4 ν] with z hz h0
  rw [h0] at hz
  have hsm : Real.exp (δ * |z.1|) •
      W.tube.frame x z (continuationNativeResidual K (W.tube.map x) z) = 0 := hz.symm
  rcases smul_eq_zero.mp hsm with he | he
  · exact absurd he (Real.exp_ne_zero _)
  · exact (W.tube.frame x z).map_eq_zero_iff.mp he

/-- **The reverse zero readback (the record).** Every state of the coordinate region of the retained
tube whose literal tube map is the map of a native `K`-strip (with `K`'s tracks and the section's
full ends) is a zero of the retained restored section `W.sectionMap` in `StripLp 4`: the state is
smooth (`core_of_native`), the section there is `exp(δ|s|)` times the framed `K` residual
(`physical_residual_of_restored`), and that residual vanishes (the equation of the strip). -/
theorem sectionMap_eq_zero_of_native
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    {x : StripW1p δ W.planes 4} (hx : x ∈ W.tube.region)
    (v : ContinuationStrip K lower upper input output) (hv : W.tube.map x = v.map) :
    W.sectionMap x = 0 := by
  refine sectionMap_eq_zero_of_core_ae W (W.core_of_native x hx v hv) ?_
  refine ae_restrict_of_forall_mem (isOpen_Ioo.preimage continuous_snd).measurableSet
    fun z hz ↦ ?_
  rw [hv]
  exact continuationNativeResidual_eq_zero_of_strip v hz

/-- Two compactified maps that agree at every point of the closed strip are equal (both end faces are
limits of the strip; the strip parameter has dense range). -/
theorem map_eq_of_stripMap_eqOn {u v : C(Square, M)}
    (h : EqOn (stripMap u) (stripMap v) Floer.closedStrip) : u = v := by
  have hc : (u.curry : ChordInterval → C(ChordInterval, M)) = v.curry := by
    apply JainFirst.Native.Slice.Block.denseRange_stripParameter.equalizer u.curry.continuous
      v.curry.continuous
    funext s
    apply ContinuousMap.ext
    intro t
    have he := h (show (s, (t : ℝ)) ∈ Floer.closedStrip from t.property)
    change u (stripParameter s, t) = v (stripParameter s, t)
    change u (stripParameter s, chordParameter (t : ℝ)) =
      v (stripParameter s, chordParameter (t : ℝ)) at he
    rwa [show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property] at he
  ext p
  exact congrArg (fun G : ChordInterval → C(ChordInterval, M) ↦ G p.1 p.2) hc

/-- **The record's readback, pointwise form of "is the tube map of".** If the literal tube map of a
state of the coordinate region agrees with the map of a native `K`-strip at every point of the
closed strip, the state is a zero of the retained restored section. -/
theorem sectionMap_eq_zero_of_native_eqOn
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    {x : StripW1p δ W.planes 4} (hx : x ∈ W.tube.region)
    (v : ContinuationStrip K lower upper input output)
    (hv : EqOn (stripMap (W.tube.map x)) (stripMap v.map) Floer.closedStrip) :
    W.sectionMap x = 0 :=
  sectionMap_eq_zero_of_native W hx v (map_eq_of_stripMap_eqOn hv)

/-- **The readback in offset form.** At a state whose literal tube map is a native `K`-strip, the
completed spatial section (zero at the centre) equals minus the offset, i.e. minus the nonzero centre
value `W.sectionMap 0` (`FramedSectionAt.sectionMap_zero`) of the restored section. -/
theorem spatialSection_eq_neg_offset_of_native
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    {x : StripW1p δ W.planes 4} (hx : x ∈ W.tube.region)
    (v : ContinuationStrip K lower upper input output) (hv : W.tube.map x = v.map) :
    W.tube.spatialSection W.background A.domain A.domain_open A.principal A.zeroth
      (A.principal_smooth.mono (prod_mono subset_rfl (ball_subset_ball W.tube_radius.le)))
      (A.zeroth_smooth.mono (prod_mono subset_rfl (ball_subset_ball W.tube_radius.le))) x =
      -W.offset := by
  have h := sectionMap_eq_zero_of_native W hx v hv
  rw [W.section_eq x] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The centre value subtracted in `spatialSection_eq_neg_offset_of_native` is the value of the
restored section at the centre. -/
theorem neg_offset_eq_neg_sectionMap_zero
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre) :
    -W.offset = -W.sectionMap 0 := by
  rw [W.sectionMap_zero]

/-- **Smooth native maps are smooth states.** For `0 ≤ δ`, a state of the coordinate region whose
literal map is smooth on the closed strip lies in the smooth core: the published proof of
`core_of_native` (`core_of_native_of_readout`), with the fixed readout, the features and the readout
identity of the record (the fibre is finite-dimensional and the feature space complete, both read
off the proper spaces of the record). -/
theorem mem_core_of_smooth (hδ : 0 ≤ δ)
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    {x : StripW1p δ W.planes 4} (hx : x ∈ W.tube.region)
    (hs : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (W.tube.map x)) Floer.closedStrip) :
    x ∈ W.tube.core :=
  have : FiniteDimensional ℝ X := .of_locallyCompactSpace ℝ
  have : CompleteSpace F := .fst_of_prod (β := Point →L[ℝ] F)
  W.tube.mem_core_of_fullBoundedValue_contDiffOn hδ hx
    (W.tube.continuation_value_smooth_of_physicalSmooth incl W.features W.features_smooth A.readout
      A.readout_smooth (fun z hz y hy ↦ W.readout_tube z hz y (W.tube_radius ▸ hy)) hx hs)

/-- **The readback in its widest form.** For `0 ≤ δ`, every state of the coordinate region whose
literal map is smooth on the closed strip and solves `K`'s native equation almost everywhere on the
open strip is a zero of the retained restored section. -/
theorem sectionMap_eq_zero_of_smooth_ae (hδ : 0 ≤ δ)
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    {x : StripW1p δ W.planes 4} (hx : x ∈ W.tube.region)
    (hs : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (W.tube.map x)) Floer.closedStrip)
    (hres : ∀ᵐ z ∂ν, continuationNativeResidual K (W.tube.map x) z = 0) :
    W.sectionMap x = 0 :=
  sectionMap_eq_zero_of_core_ae W (mem_core_of_smooth hδ W hx hs) hres

/-- **The readback for smooth closed-strip solutions.** For `0 ≤ δ`, every state of the coordinate
region whose literal map is smooth on the closed strip and solves `K`'s native equation at every
point of the open strip is a zero of the retained restored section. -/
theorem sectionMap_eq_zero_of_smooth (hδ : 0 ≤ δ)
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    {x : StripW1p δ W.planes 4} (hx : x ∈ W.tube.region)
    (hs : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (W.tube.map x)) Floer.closedStrip)
    (hres : ∀ z ∈ Floer.openStrip, continuationNativeResidual K (W.tube.map x) z = 0) :
    W.sectionMap x = 0 :=
  sectionMap_eq_zero_of_smooth_ae hδ W hx hs
    (ae_restrict_of_forall_mem (isOpen_Ioo.preimage continuous_snd).measurableSet hres)

end Record

/-! ## One admissible retained family -/

section Family

variable {preglue : ℝ → C(Square, M)}

/-- **The zero readback of one admissible retained family** `T` (any member of the type
`BreakingFrameFamily`, hence of `NegativeBreakingFrames`, `PositiveBreakingFrames` and of the compact
and moving class types): at EVERY neck length `R ≥ T.start`, about the preglue `preglue R`,
* `native`: every state of the coordinate region whose literal tube map is the map of a native
  `K`-strip with `K`'s tracks and the family's full ends is a zero of the retained restored section
  `(T.frames R hR).sectionMap` in `StripLp 4`;
* `smooth`: every state of the coordinate region whose literal map is smooth on the closed strip and
  solves `K`'s native equation almost everywhere on the open strip is such a zero. -/
structure ZeroReadback
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue) :
    Prop where
  /-- Native `K`-strips are zeros. -/
  native : ∀ (R : ℝ) (hR : T.start ≤ R) (b : StripW1p δ (T.frames R hR).planes 4),
    b ∈ (T.frames R hR).tube.region →
    ∀ v : ContinuationStrip K lower upper input output, (T.frames R hR).tube.map b = v.map →
      (T.frames R hR).sectionMap b = 0
  /-- Smooth closed-strip solutions are zeros. -/
  smooth : ∀ (R : ℝ) (hR : T.start ≤ R) (b : StripW1p δ (T.frames R hR).planes 4),
    b ∈ (T.frames R hR).tube.region →
    ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap ((T.frames R hR).tube.map b)) Floer.closedStrip →
    (∀ᵐ z ∂ν, continuationNativeResidual K ((T.frames R hR).tube.map b) z = 0) →
      (T.frames R hR).sectionMap b = 0

/-- **The reverse zero readback for one admissible retained family**, at every neck length beyond its
start (no new threshold): native `K`-strips and smooth closed-strip solutions in the coordinate region
are zeros of the retained restored sections. Needs only `0 ≤ δ` (the index of the family). -/
theorem zeroReadback (hδ : 0 ≤ δ)
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue) :
    ZeroReadback T where
  native R hR _ hb v hv := sectionMap_eq_zero_of_native (T.frames R hR) hb v hv
  smooth R hR _ hb hs hres := sectionMap_eq_zero_of_smooth_ae hδ (T.frames R hR) hb hs hres

/-- **The record's clause for one admissible retained family, without any hypothesis on `δ`**: at
every `R ≥ T.start`, a state of the coordinate region whose literal tube map is a native `K`-strip is
a zero of the retained restored section. -/
theorem family_sectionMap_eq_zero_of_native
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue)
    (R : ℝ) (hR : T.start ≤ R) {b : StripW1p δ (T.frames R hR).planes 4}
    (hb : b ∈ (T.frames R hR).tube.region)
    (v : ContinuationStrip K lower upper input output) (hv : (T.frames R hR).tube.map b = v.map) :
    (T.frames R hR).sectionMap b = 0 :=
  sectionMap_eq_zero_of_native (T.frames R hR) hb v hv

end Family

end JainFirst.Unconditional.ContinuationBreakingZeroReadback
