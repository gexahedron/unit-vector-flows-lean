module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored
public import JainFirst.Unconditional.StageGluing.Nonlinear.Interfaces
public import JainFirst.Unconditional.StageGluing.Nonlinear.Estimate.SubBall
public import JainFirst.Floer.V4.PairExistence.SpatialStripUniformValue
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceCompactQuadratic
import all JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation

/-!
# The continuation nonlinear remainder: the generic estimate on the framed sections

Blueprint action `continuation-maps--breaking-nonlinear-remainder` ("Bound the continuation
nonlinear remainder"), lane `continuation_breaking_nonlinear`, generic layer.

The retained frames of `continuation-maps--breaking-uniform-frames`
(`JainFirst/Unconditional/ContinuationBreakingFrames/`) fix BEFORE the neck length, for each
breaking, the coefficient data `A : FixedCoefficients incl F`: the tube radius, one open coefficient
domain, the two coefficient maps `A.principal`, `A.zeroth` (the same maps at every neck length; on
the open strip they are `K`'s principal part and zeroth residual in the tube frame, fields
`principal_native`, `zeroth_native` of `FramedSectionAt`) and one compact set `A.backgroundSet`
containing every background. The section of every neck length is the restored section with these
maps (`FramedSectionAt.section_eq`). The stage route of `nonlinear-estimates--proper-stage` is
therefore generic here:

* the fibre Lipschitz constant of the principal map and of the Hadamard factor of the zeroth map on
  `A.backgroundSet × ball 0 (A.radius / 2)` (`exists_spatialSplice_fibre_lipschitz_of_compact`);
* the Sobolev value bound, uniform over all spatial strip tubes and trace planes
  (`SpatialStripTube.exists_uniform_spatialStripTube_value_norm`, `0 ≤ δ`);
* the sub-ball quadratic estimate of the restored section relative to its own derivative at the
  centre (`Estimate.spatialOffsetSection_quadratic_of_subBall`).

Results:

* `exists_fixedRemainderConstants A hδ`: one radius `ρ > 0` and one constant `C ≥ 0`, depending on
  `A` and `δ` only, such that EVERY framed section with the coefficient data `A` (any datum `K`, any
  tracks, branes and ends, any centre) has its closed source ball of radius `ρ` in the coordinate
  region of its tube and the quadratic remainder estimate there, with the remainder taken relative
  to the actual derivative of the section at the centre (`framedSection_fderiv_zero`);
* `fixedRemainderRadius`, `fixedRemainderConstant`: these constants, as named functions of `A`, `δ`;
* `FamilyRemainderEstimate T ρ C`: the estimate at every neck length `R ≥ T.start` of a retained
  family `T`; `BreakingRemainderBound T`: a radius, a constant and the estimate as FIELDS;
  `familyRemainderBound T hδ`: the bound of a family, with the constants of its fixed coefficient data
  (hence independent of the neck length); `negativeRemainderBound`, `positiveRemainderBound`;
* "only thresholds may increase": `FamilyRemainderEstimate.mono`, `FamilyRemainderEstimate.anti`;
* finite uniformity: `exists_uniform_of_finite` (one radius and one constant for any finite family
  of estimates monotone in the radius and the constant) and `exists_le_of_finite` (one neck
  threshold); `BreakingIndex`: the matched pairs of one continuation datum.

The finite carrier of allowed breakings is the Open action
`continuation-maps--breaking-carrier-finite` (an input of the consumers, not of this action); the
uniform statements here hold for every finite set of breakings, and the consumer instantiates them
with the carrier.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationBreakingNonlinear

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingPreglue JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.StageGluing.Nonlinear (QuadraticRemainderOn)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

/-! ## Finite uniformity -/

/-- **One radius and one constant for a finite family.** If each member of a finite family of
properties of a radius and a constant is inherited by smaller radii and larger constants and holds
for some radius `ρ > 0` and constant `C ≥ 0`, then one radius and one constant serve the whole
family. -/
theorem exists_uniform_of_finite {ι : Type*} [Finite ι] (P : ι → ℝ → ℝ → Prop)
    (hanti : ∀ i ρ C ρ' C', ρ' ≤ ρ → C ≤ C' → P i ρ C → P i ρ' C')
    (h : ∀ i, ∃ ρ > (0 : ℝ), ∃ C ≥ (0 : ℝ), P i ρ C) :
    ∃ ρ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ i, P i ρ C := by
  choose ρf hρf Cf hCf hP using h
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, 0, le_rfl, fun i ↦ (IsEmpty.false i).elim⟩
  · cases nonempty_fintype ι
    refine ⟨Finset.univ.inf' Finset.univ_nonempty ρf,
      (Finset.lt_inf'_iff _).2 fun i _ ↦ hρf i, ∑ i, Cf i,
      Finset.sum_nonneg fun i _ ↦ hCf i, fun i ↦ ?_⟩
    exact hanti i (ρf i) (Cf i) _ _ (Finset.inf'_le _ (Finset.mem_univ i))
      (Finset.single_le_sum (fun j _ ↦ hCf j) (Finset.mem_univ i)) (hP i)

/-- **One threshold for a finite family**: finitely many reals have a common upper bound. -/
theorem exists_le_of_finite {ι : Type*} [Finite ι] (f : ι → ℝ) : ∃ N : ℝ, ∀ i, f i ≤ N := by
  obtain ⟨N, hN⟩ := (Set.finite_range f).bddAbove
  exact ⟨N, fun i ↦ hN (mem_range_self i)⟩

section Generic

variable {X H M Amb : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (Point →L[ℝ] F))]

/-! ## The estimate at one framed section -/

/-- **The estimate at one framed section, from fibre Lipschitz bounds on the fixed background set.**
If the fixed principal map and the Hadamard factor of the fixed zeroth map are `K₀`-Lipschitz in the
fibre on the ball of radius `r ≤ A.radius` at every point of the fixed background set, the value
reader of the tube is bounded by `C` and `C ρ < r`, then the closed source ball of radius `ρ` lies in
the coordinate region of the tube and the section satisfies the quadratic remainder estimate there,
with constant `2 K₀ C`, relative to its actual derivative at the centre. -/
theorem framedSection_remainder_of_lipschitz {form : SmoothTwoForm I M}
    {K : ContinuationData form} {δ : ℝ} {lower upper : ChordInterval → Set M}
    {lowerBrane upperBrane : ChordInterval → BraneData I M} {input output : C(ChordInterval, M)}
    {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb} {A : FixedCoefficients incl F}
    {centre : C(Square, M)}
    (S : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    {ρ r C K₀ : ℝ} (hK₀ : 0 ≤ K₀) (hValue : ‖S.tube.fullBoundedValue‖ ≤ C) (hρ : C * ρ < r)
    (hr : r ≤ A.radius)
    (hLip : ∀ q ∈ A.backgroundSet, ∀ x ∈ ball (0 : X) r, ∀ y ∈ ball (0 : X) r,
      ‖A.principal (q, x) - A.principal (q, y)‖ ≤ K₀ * ‖x - y‖ ∧
      ‖fiberHadamardFactor A.zeroth (q, x) - fiberHadamardFactor A.zeroth (q, y)‖ ≤
        K₀ * ‖x - y‖) :
    closedBall (0 : StripW1p δ S.planes 4) ρ ⊆ S.tube.region ∧
      QuadraticRemainderOn S.sectionMap (fderiv ℝ S.sectionMap 0) ρ (2 * K₀ * C) := by
  have hEq : S.sectionMap = S.tube.spatialOffsetSection S.background A.domain A.domain_open
      A.principal A.zeroth
      (A.principal_smooth.mono (prod_mono subset_rfl (ball_subset_ball S.tube_radius.le)))
      (A.zeroth_smooth.mono (prod_mono subset_rfl (ball_subset_ball S.tube_radius.le)))
      S.offset := by
    funext x
    exact (S.section_eq x).trans (add_comm _ _)
  rw [hEq]
  exact StageGluing.Nonlinear.Estimate.spatialOffsetSection_quadratic_of_subBall S.tube
    S.background A.domain A.domain_open A.principal A.zeroth _ _
    (FramedSectionAt.background_mem_domain S) S.offset hK₀ hValue hρ
    (hr.trans_eq S.tube_radius.symm)
    (fun z _ x hx y hy ↦ hLip _ (S.background_mem z) x hx y hy)

/-- **The constants of fixed coefficient data.** For the coefficient data `A` fixed before the
neck length and a weight `δ ≥ 0` there are a radius `ρ > 0` and a constant `C ≥ 0` such that EVERY
framed section with the coefficient data `A` — for any continuation datum `K`, tracks, branes, end
paths and centre — has its closed source ball of radius `ρ` in the coordinate region of its tube and
satisfies the quadratic remainder estimate there with constant `C`, relative to its actual
derivative at the centre. `ρ = (A.radius / 2) / (2 C_val)` and `C = 2 K₀ C_val`, where `K₀` is the
fibre Lipschitz constant of the fixed maps on the fixed background set and `C_val` the uniform
Sobolev value bound of the weight. -/
theorem exists_fixedRemainderConstants {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
    (A : FixedCoefficients incl F) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ ρ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ {form : SmoothTwoForm I M} (K : ContinuationData form) (lower upper : ChordInterval → Set M)
        (lowerBrane upperBrane : ChordInterval → BraneData I M)
        (input output : C(ChordInterval, M)) (centre : C(Square, M))
        (S : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre),
        closedBall (0 : StripW1p δ S.planes 4) ρ ⊆ S.tube.region ∧
          QuadraticRemainderOn S.sectionMap (fderiv ℝ S.sectionMap 0) ρ C := by
  have : FiniteDimensional ℝ X := FiniteDimensional.of_locallyCompactSpace ℝ
  obtain ⟨K₀, hK₀, hLip⟩ := JainFirst.Floer.V4.exists_spatialSplice_fibre_lipschitz_of_compact
    A.principal A.zeroth A.backgroundSet_compact A.domain_open A.backgroundSet_subset
    A.radius_pos A.principal_smooth A.zeroth_smooth
  obtain ⟨C, hC, hValue⟩ := SpatialStripTube.exists_uniform_spatialStripTube_value_norm
    (E := X) (I := I) (M := M) δ hδ
  have hr := A.radius_pos
  have hρ : C * ((A.radius / 2) / (2 * C)) < A.radius / 2 := by
    rw [← mul_div_assoc, mul_comm (2 : ℝ) C, mul_div_mul_left (A.radius / 2) 2 hC.ne']
    exact half_lt_self (half_pos hr)
  refine ⟨(A.radius / 2) / (2 * C), by positivity, 2 * K₀ * C, by positivity, ?_⟩
  intro form K lower upper lowerBrane upperBrane input output centre S
  exact framedSection_remainder_of_lipschitz S hK₀ (hValue _ _) hρ (half_le_self hr.le)
    (fun q hq x hx y hy ↦ hLip q hq x y hx hy)

variable {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

/-- **The source radius of the nonlinear remainder estimate** of the coefficient data `A` at the
weight `δ ≥ 0` (a named function of `A` and `δ` only; chosen by `exists_fixedRemainderConstants`). -/
def fixedRemainderRadius (A : FixedCoefficients incl F) {δ : ℝ} (hδ : 0 ≤ δ) : ℝ :=
  (exists_fixedRemainderConstants A hδ).choose

/-- **The constant of the nonlinear remainder estimate** of the coefficient data `A` at the weight
`δ ≥ 0` (a named function of `A` and `δ` only). -/
def fixedRemainderConstant (A : FixedCoefficients incl F) {δ : ℝ} (hδ : 0 ≤ δ) : ℝ :=
  (exists_fixedRemainderConstants A hδ).choose_spec.2.choose

/-- The source radius is positive. -/
theorem fixedRemainderRadius_pos (A : FixedCoefficients incl F) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 < fixedRemainderRadius A hδ :=
  (exists_fixedRemainderConstants A hδ).choose_spec.1

/-- The constant is nonnegative. -/
theorem fixedRemainderConstant_nonneg (A : FixedCoefficients incl F) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ fixedRemainderConstant A hδ :=
  (exists_fixedRemainderConstants A hδ).choose_spec.2.choose_spec.1

variable {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M} {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)} {A : FixedCoefficients incl F} {centre : C(Square, M)}

/-- **The section is defined on the source ball**: the closed source ball of the named radius lies
in the coordinate region of the tube of every framed section with the coefficient data `A`. -/
theorem framedSection_ball_subset_region
    (S : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (hδ : 0 ≤ δ) :
    closedBall (0 : StripW1p δ S.planes 4) (fixedRemainderRadius A hδ) ⊆ S.tube.region :=
  ((exists_fixedRemainderConstants A hδ).choose_spec.2.choose_spec.2 K lower upper lowerBrane
    upperBrane input output centre S).1

/-- **The quadratic remainder estimate at one framed section**, with the named radius and constant
of its coefficient data: for `x, y` in the closed source ball,
`‖N(x) − N(y)‖ ≤ C (‖x‖ + ‖y‖) ‖x − y‖`, `N(x) = F(x) − F(0) − DF(0) x`, `DF(0)` the actual
derivative of the section at the centre. -/
theorem framedSection_remainder_quadratic
    (S : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (hδ : 0 ≤ δ) :
    QuadraticRemainderOn S.sectionMap (fderiv ℝ S.sectionMap 0) (fixedRemainderRadius A hδ)
      (fixedRemainderConstant A hδ) :=
  ((exists_fixedRemainderConstants A hδ).choose_spec.2.choose_spec.2 K lower upper lowerBrane
    upperBrane input output centre S).2

/-- **The derivative in the remainder is the actual one**: the derivative of the section at the
centre is the spatial linearization of the record (`FramedSectionAt.hasFDerivAt_sectionMap_zero`). -/
theorem framedSection_fderiv_zero
    (S : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre) :
    fderiv ℝ S.sectionMap 0 =
      S.tube.spatialLinearization S.background A.domain A.domain_open A.principal A.zeroth
        (A.principal_smooth.mono (prod_mono subset_rfl (ball_subset_ball S.tube_radius.le)))
        (A.zeroth_smooth.mono (prod_mono subset_rfl (ball_subset_ball S.tube_radius.le))) :=
  (FramedSectionAt.hasFDerivAt_sectionMap_zero S).fderiv

/-! ## Retained families -/

variable {preglue : ℝ → C(Square, M)}

/-- **The estimate on a retained family**: at every neck length `R ≥ T.start` the closed source
ball of radius `ρ` lies in the coordinate region of the retained tube and the retained section
satisfies the quadratic remainder estimate there with constant `C`, relative to its actual
derivative at the centre. -/
def FamilyRemainderEstimate
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue)
    (ρ C : ℝ) : Prop :=
  ∀ (R : ℝ) (hR : T.start ≤ R),
    closedBall (0 : StripW1p δ (T.frames R hR).planes 4) ρ ⊆ (T.frames R hR).tube.region ∧
      QuadraticRemainderOn (T.frames R hR).sectionMap (fderiv ℝ (T.frames R hR).sectionMap 0) ρ C

/-- The estimate persists for a smaller radius and a larger constant. -/
theorem FamilyRemainderEstimate.anti
    {T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue}
    {ρ C ρ' C' : ℝ} (h : FamilyRemainderEstimate T ρ C) (hρ : ρ' ≤ ρ) (hC : C ≤ C') :
    FamilyRemainderEstimate T ρ' C' := by
  intro R hR
  obtain ⟨hBall, hQuad⟩ := h R hR
  refine ⟨(closedBall_subset_closedBall hρ).trans hBall, fun x hx y hy ↦ ?_⟩
  refine (hQuad x (closedBall_subset_closedBall hρ hx) y (closedBall_subset_closedBall hρ hy)).trans
    ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (add_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)

/-- **Only thresholds may increase**: the estimate of a family holds for the family with a raised
start (`BreakingFrameFamily.mono`), with the same radius and constant. -/
theorem FamilyRemainderEstimate.mono
    {T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue}
    {ρ C : ℝ} (h : FamilyRemainderEstimate T ρ C) (R₁ : ℝ) (hR₁ : T.start ≤ R₁) :
    FamilyRemainderEstimate (T.mono R₁ hR₁) ρ C :=
  fun R hR ↦ h R (hR₁.trans hR)

/-- **The remainder bound of a retained family**, as FIELDS: a radius `radius > 0`, a constant
`constant ≥ 0`, and the estimate at every neck length `R ≥ T.start` (`estimate`). -/
structure BreakingRemainderBound
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue) where
  /-- The source radius, fixed before the neck length. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The constant, fixed before the neck length. -/
  constant : ℝ
  constant_nonneg : 0 ≤ constant
  /-- The source ball lies in the coordinate region and the quadratic remainder estimate holds,
  at every neck length `R ≥ T.start`. -/
  estimate : FamilyRemainderEstimate T radius constant

/-- **The remainder bound of a retained family**: the named radius and constant of its coefficient
data fixed before the neck length (`fixedRemainderRadius T.coefficients hδ`,
`fixedRemainderConstant T.coefficients hδ`), hence the same for every neck length, with the estimate
at every `R ≥ T.start`. -/
def familyRemainderBound
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue)
    (hδ : 0 ≤ δ) : BreakingRemainderBound T where
  radius := fixedRemainderRadius T.coefficients hδ
  radius_pos := fixedRemainderRadius_pos T.coefficients hδ
  constant := fixedRemainderConstant T.coefficients hδ
  constant_nonneg := fixedRemainderConstant_nonneg T.coefficients hδ
  estimate R hR := ⟨framedSection_ball_subset_region (T.frames R hR) hδ,
    framedSection_remainder_quadratic (T.frames R hR) hδ⟩

/-- The radius of the remainder bound is the named radius of the fixed coefficient data. -/
theorem familyRemainderBound_radius
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue)
    (hδ : 0 ≤ δ) : (familyRemainderBound T hδ).radius = fixedRemainderRadius T.coefficients hδ :=
  rfl

/-- The constant of the remainder bound is the named constant of the fixed coefficient data. -/
theorem familyRemainderBound_constant
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue)
    (hδ : 0 ≤ δ) :
    (familyRemainderBound T hδ).constant = fixedRemainderConstant T.coefficients hδ :=
  rfl

/-- Raising the start keeps the radius and the constant of the remainder bound. -/
theorem familyRemainderBound_mono
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue)
    (hδ : 0 ≤ δ) (R₁ : ℝ) (hR₁ : T.start ≤ R₁) :
    (familyRemainderBound (T.mono R₁ hR₁) hδ).radius = (familyRemainderBound T hδ).radius ∧
      (familyRemainderBound (T.mono R₁ hR₁) hδ).constant = (familyRemainderBound T hδ).constant :=
  ⟨rfl, rfl⟩

section Breakings

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : StripData form} {L₀ L₁ : Set M} {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

/-- **The remainder bound of the retained frames of a negative breaking** `(w, u)`: the bound of
its family about `negativeBreakingPreglue C w u`, with the constants of its fixed coefficient data,
at every neck length `R ≥ start` (and `start` lies beyond a preglue threshold, `preglue_at`). -/
def negativeRemainderBound {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u) (hδ : 0 ≤ δ) :
    BreakingRemainderBound T.toBreakingFrameFamily :=
  familyRemainderBound T.toBreakingFrameFamily hδ

/-- **The remainder bound of the retained frames of a positive breaking** `(w, u)`, about
`positiveBreakingPreglue C w u`. -/
def positiveRemainderBound {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u) (hδ : 0 ≤ δ) :
    BreakingRemainderBound T.toBreakingFrameFamily :=
  familyRemainderBound T.toBreakingFrameFamily hδ

end Breakings

end Generic

/-! ## The matched pairs of one datum -/

section Index

variable {X H M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M}

/-- **The matched pairs (allowed breakings) of one continuation datum** `K`, in the index of the
retained frames: a negative breaking `(input, x, y, w, u)` (a `K`-strip `w` ending at the chord `x`
of the end datum `Pm` and a strip `u` of `Pm` from `x` to `y`) or a positive breaking
`(output, x, y, w, u)` (a `K`-strip `w` starting at the chord `x` of `Pp` and a strip `u` of `Pp`
from `y` to `x`). -/
def BreakingIndex (K : ContinuationData form) (lower upper : ChordInterval → Set M)
    (Pm Pp : StripData form) (L₀m L₁m L₀p L₁p : Set M) : Type :=
  (Σ (input : C(ChordInterval, M)) (x y : HamiltonianChord Pm L₀m L₁m),
      ContinuationStrip K lower upper input x.val × Strip Pm x y) ⊕
    (Σ (output : C(ChordInterval, M)) (x y : HamiltonianChord Pp L₀p L₁p),
      ContinuationStrip K lower upper x.val output × Strip Pp y x)

end Index

end JainFirst.Unconditional.ContinuationBreakingNonlinear
