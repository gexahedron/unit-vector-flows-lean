module

public import JainFirst.ParametricTransversality

/-!
# One relative parameter for the original homotopy sections

The geometric parameter is part of the state block. The independent
relative parameter is selected once for all of the supplied countably
many sections, whose state and target spaces may differ. All derivative
statements concern these literal sections on their original domains.

Sard--Smale is used only at positive geometric parameter. At the identity
face the relative directions may vanish. Surjectivity of the actual
identity state derivative instead implies surjectivity after adjoining
the geometric parameter. This extends the same selected parameter to
every nonnegative geometric parameter without a second selection.

The geometric construction of the joint sections, their native charts,
Fredholmness and total surjectivity remain explicit predecessor inputs.
No residual regularity or desired fixed-parameter surjectivity is assumed.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti TopologicalSpace Topology
open scoped ContDiff

namespace JainFirst.Unconditional.RelativeHomotopyRegularity

set_option autoImplicit false

section RegularityPredicates

variable {ι : Type*} {X Y : ι → Type*} {P : Type*}
  [∀ j, NormedAddCommGroup (X j)] [∀ j, NormedSpace ℝ (X j)]
  [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]

/-- Regularity at every positive-neck zero of the supplied original
sections, with the geometric line included in the differentiated state. -/
def PositiveRegularParameter
    (F : ∀ j, ((X j × ℝ) × P) → Y j)
    (U : ∀ j, Set ((X j × ℝ) × P)) (c : P) : Prop :=
  ∀ j (q : X j × ℝ), (q, c) ∈ U j → F j (q, c) = 0 → 0 < q.2 →
    Surjective (fderiv ℝ (fun y : X j × ℝ ↦ F j (y, c)) q)

/-- The same literal regularity assertion, now including the identity
face at geometric parameter zero. No regularity outside the original
domains or at a negative geometric parameter is asserted. -/
def NonnegativeRegularParameter
    (F : ∀ j, ((X j × ℝ) × P) → Y j)
    (U : ∀ j, Set ((X j × ℝ) × P)) (c : P) : Prop :=
  ∀ j (q : X j × ℝ), (q, c) ∈ U j → F j (q, c) = 0 → 0 ≤ q.2 →
    Surjective (fderiv ℝ (fun y : X j × ℝ ↦ F j (y, c)) q)

end RegularityPredicates

section PositiveSelection

variable {ι : Type*} [Countable ι] {X Y : ι → Type*} {P : Type*}
  [∀ j, NormedAddCommGroup (X j)] [∀ j, NormedSpace ℝ (X j)]
  [∀ j, CompleteSpace (X j)]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
  [∀ j, CompleteSpace (Y j)]
  [∀ j, SecondCountableTopology ((X j × ℝ) × P)]
  (F : ∀ j, ((X j × ℝ) × P) → Y j)
  (U : ∀ j, Set ((X j × ℝ) × P))
  (hSmooth : ∀ j z, z ∈ U j → 0 < z.1.2 → F j z = 0 →
    ContDiffAt ℝ ∞ (F j) z)
  (hFredholm : ∀ j z, z ∈ U j → 0 < z.1.2 → F j z = 0 →
    ((fderiv ℝ (F j) z).comp
      (ContinuousLinearMap.inl ℝ (X j × ℝ) P)).IsFredholm)
  (hTotalOnto : ∀ j z, z ∈ U j → 0 < z.1.2 → F j z = 0 →
    Surjective (fderiv ℝ (F j) z))

include hSmooth hFredholm hTotalOnto

/-- The parameters regular at all positive-neck zeros of all the
original sections form a residual set. The analytic hypotheses are
required only at positive-neck zeros, and allow arbitrary Fredholm index. -/
theorem residual_positiveRegularParameters :
    ∀ᶠ c in residual P, PositiveRegularParameter F U c := by
  have hEach (j : ι) : ∀ᶠ c in residual P,
      IsRegularParameterOn (F j) {z | z ∈ U j ∧ 0 < z.1.2} 0 c := by
    exact JainFirst.residual_isRegularParameterOn_of_fredholm
      (k := ∞)
      (fun z hz hzero ↦ hSmooth j z hz.1 hz.2 hzero)
      (fun z hz hzero ↦ hFredholm j z hz.1 hz.2 hzero)
      (fun z hz hzero ↦ hTotalOnto j z hz.1 hz.2 hzero)
      (fun _ _ _ ↦ by simp)
  have hAll := eventually_countable_forall.2 hEach
  filter_upwards [hAll] with c hc
  intro j q hq hzero htime
  have hd : DifferentiableAt ℝ (F j) (q, c) :=
    (hSmooth j (q, c) hq htime hzero).differentiableAt (by simp)
  rw [JainFirst.fderiv_fixedParameter hd]
  exact isRegularParameterOn_iff.1 (hc j) q ⟨hq, htime⟩ hzero

/-- The residual positive-neck regular parameters are dense in the same
Banach parameter space. No solution-energy or index cutoff is imposed. -/
theorem dense_positiveRegularParameters :
    Dense {c | PositiveRegularParameter F U c} :=
  dense_of_mem_residual
    (residual_positiveRegularParameters F U hSmooth hFredholm hTotalOnto)

/-- Choose one common relative parameter in any prescribed nonempty
open set, retaining every original section and domain. -/
theorem exists_positiveRegularParameter_mem_open
    {V : Set P} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ c ∈ V, PositiveRegularParameter F U c := by
  obtain ⟨c, hc, hcV⟩ :=
    (dense_positiveRegularParameters F U hSmooth hFredholm hTotalOnto).exists_mem_open hV hne
  exact ⟨c, hcV, hc⟩

/-- The one common parameter can be selected in an arbitrarily small
original parameter ball, fixed before the choice. -/
theorem exists_positiveRegularParameter_mem_ball
    (c₀ : P) {r : ℝ} (hr : 0 < r) :
    ∃ c ∈ Metric.ball c₀ r, PositiveRegularParameter F U c :=
  exists_positiveRegularParameter_mem_open F U hSmooth hFredholm hTotalOnto
    Metric.isOpen_ball ⟨c₀, Metric.mem_ball_self hr⟩

end PositiveSelection

section IdentityFace

variable {X P Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Onto-ness of the literal identity state derivative implies onto-ness
of the same section's state-plus-time derivative. The proof inserts a
zero time tangent; it does not invoke relative perturbation directions. -/
theorem identity_state_surjective_joint
    (F : ((X × ℝ) × P) → Y) (x : X) (c : P)
    (hJoint : DifferentiableAt ℝ (fun q : X × ℝ ↦ F (q, c)) (x, 0))
    (hState : Surjective (fderiv ℝ (fun y : X ↦ F ((y, 0), c)) x)) :
    Surjective (fderiv ℝ (fun q : X × ℝ ↦ F (q, c)) (x, 0)) := by
  have hEq : fderiv ℝ (fun y : X ↦ F ((y, 0), c)) x =
      (fderiv ℝ (fun q : X × ℝ ↦ F (q, c)) (x, 0)).comp
        (ContinuousLinearMap.inl ℝ X ℝ) :=
    JainFirst.fderiv_fixedParameter hJoint
  intro y
  obtain ⟨v, hv⟩ := hState y
  refine ⟨(v, 0), ?_⟩
  rw [hEq] at hv
  exact hv

end IdentityFace

section IncludeIdentityFace

variable {ι : Type*} {X Y : ι → Type*} {P : Type*}
  [∀ j, NormedAddCommGroup (X j)] [∀ j, NormedSpace ℝ (X j)]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
  (F : ∀ j, ((X j × ℝ) × P) → Y j)
  (U : ∀ j, Set ((X j × ℝ) × P))

/-- Extend positive-neck regularity of the already selected parameter
using the original identity-face state derivatives at that same parameter. -/
theorem nonnegativeRegularParameter_of_positive (c : P)
    (hPositive : PositiveRegularParameter F U c)
    (hIdentitySmooth : ∀ j (x : X j), ((x, 0), c) ∈ U j →
      F j ((x, 0), c) = 0 → ContDiffAt ℝ ∞ (F j) ((x, 0), c))
    (hIdentityOnto : ∀ j (x : X j), ((x, 0), c) ∈ U j →
      F j ((x, 0), c) = 0 →
      Surjective (fderiv ℝ (fun y : X j ↦ F j ((y, 0), c)) x)) :
    NonnegativeRegularParameter F U c := by
  intro j q hq hzero htime
  rcases q with ⟨x, t⟩
  rcases lt_or_eq_of_le htime with ht | ht
  · exact hPositive j (x, t) hq hzero ht
  · have htzero : t = 0 := ht.symm
    subst t
    have hd : DifferentiableAt ℝ (F j) ((x, 0), c) :=
      (hIdentitySmooth j x hq hzero).differentiableAt (by simp)
    have hJoint :
        DifferentiableAt ℝ (fun q : X j × ℝ ↦ F j (q, c)) (x, 0) :=
      hd.comp (x, 0) (hasFDerivAt_prodMk_left (x, 0) c).differentiableAt
    exact identity_state_surjective_joint (F j) x c hJoint
      (hIdentityOnto j x hq hzero)

end IncludeIdentityFace

section FullSelection

variable {ι : Type*} [Countable ι] {X Y : ι → Type*} {P : Type*}
  [∀ j, NormedAddCommGroup (X j)] [∀ j, NormedSpace ℝ (X j)]
  [∀ j, CompleteSpace (X j)]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
  [∀ j, CompleteSpace (Y j)]
  [∀ j, SecondCountableTopology ((X j × ℝ) × P)]
  (F : ∀ j, ((X j × ℝ) × P) → Y j)
  (U : ∀ j, Set ((X j × ℝ) × P))
  (hSmooth : ∀ j z, z ∈ U j → 0 < z.1.2 → F j z = 0 →
    ContDiffAt ℝ ∞ (F j) z)
  (hFredholm : ∀ j z, z ∈ U j → 0 < z.1.2 → F j z = 0 →
    ((fderiv ℝ (F j) z).comp
      (ContinuousLinearMap.inl ℝ (X j × ℝ) P)).IsFredholm)
  (hTotalOnto : ∀ j z, z ∈ U j → 0 < z.1.2 → F j z = 0 →
    Surjective (fderiv ℝ (F j) z))
  (hIdentitySmooth : ∀ j (x : X j) c, ((x, 0), c) ∈ U j →
    F j ((x, 0), c) = 0 → ContDiffAt ℝ ∞ (F j) ((x, 0), c))
  (hIdentityOnto : ∀ j (x : X j) c, ((x, 0), c) ∈ U j →
    F j ((x, 0), c) = 0 →
    Surjective (fderiv ℝ (fun y : X j ↦ F j ((y, 0), c)) x))

include hSmooth hFredholm hTotalOnto hIdentitySmooth hIdentityOnto

/-- The same selection is residual for every original nonnegative-neck
zero. Identity-face state regularity replaces the vanishing relative
directions at neck zero. -/
theorem residual_regularParameters :
    ∀ᶠ c in residual P, NonnegativeRegularParameter F U c := by
  filter_upwards
    [residual_positiveRegularParameters F U hSmooth hFredholm hTotalOnto] with c hc
  exact nonnegativeRegularParameter_of_positive F U c hc
    (fun j x ↦ hIdentitySmooth j x c) (fun j x ↦ hIdentityOnto j x c)

/-- Regular parameters for the entire retained nonnegative-neck family
are dense in the same original Banach parameter space. -/
theorem dense_regularParameters :
    Dense {c | NonnegativeRegularParameter F U c} :=
  dense_of_mem_residual
    (residual_regularParameters F U hSmooth hFredholm hTotalOnto
      hIdentitySmooth hIdentityOnto)

/-- Select one parameter, in a prescribed open set, whose literal fixed-
parameter state-plus-neck derivative is onto at every original zero
with nonnegative neck in every supplied chart. -/
theorem exists_regularParameter_mem_open
    {V : Set P} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ c ∈ V, NonnegativeRegularParameter F U c := by
  obtain ⟨c, hc, hcV⟩ :=
    (dense_regularParameters F U hSmooth hFredholm hTotalOnto
      hIdentitySmooth hIdentityOnto).exists_mem_open hV hne
  exact ⟨c, hcV, hc⟩

/-- Choose that same all-chart, all-nonnegative-neck regular parameter
inside any original positive-radius parameter ball. -/
theorem exists_regularParameter_mem_ball
    (c₀ : P) {r : ℝ} (hr : 0 < r) :
    ∃ c ∈ Metric.ball c₀ r, NonnegativeRegularParameter F U c :=
  exists_regularParameter_mem_open F U hSmooth hFredholm hTotalOnto
    hIdentitySmooth hIdentityOnto Metric.isOpen_ball
    ⟨c₀, Metric.mem_ball_self hr⟩

end FullSelection

end JainFirst.Unconditional.RelativeHomotopyRegularity
