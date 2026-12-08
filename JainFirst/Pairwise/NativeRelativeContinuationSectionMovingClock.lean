module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionTails
public import JainFirst.Pairwise.NativeSelectedContinuationSectionGauge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import all JainFirst.Floer.StripDomain

/-!
# The actual geometric neck direction and its boundary-preserving chart change

The round-trip clock is differentiated in the neck parameter, not in the strip
translation variable.  At the identity face its derivative is twice the
derivative of the original transition; it need not vanish even though the
relative Hamiltonian perturbation is flat there.

The parameter-relative physical shear below transports the original full
moving lower boundary, fixes the entire upper boundary and both full chord
paths, and is literally the identity at the reference neck.  It constructs a
continuous physical map and the exact boundary contribution.  A completed
weighted section or a moving-boundary Fredholm attachment is not asserted.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving

open JainFirst.Floer JainFirst.Floer.V4
  JainFirst.Native.StripAnalysis
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeRelativeContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Square" => ChordInterval × ChordInterval

/-- The two translated transitions contribute with the same sign to the
geometric neck derivative. -/
theorem hasDerivAt_clock_parameter (T s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ clock r s)
      (deriv Real.smoothTransition (s + T) +
        deriv Real.smoothTransition (s - T)) T := by
  have hp := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (s + T)).hasDerivAt.comp T
    ((hasDerivAt_id T).const_add s)
  have hm := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (s - T)).hasDerivAt.comp T
    ((hasDerivAt_id T).const_sub s)
  have h := hp.sub hm
  change HasDerivAt (fun q : ℝ ↦ clock q s)
    (deriv Real.smoothTransition (s + T) * 1 -
      deriv Real.smoothTransition (s - T) * (-1)) T at h
  simpa only [mul_one, mul_neg_one, sub_neg_eq_add] using h

theorem deriv_clock_parameter (T s : ℝ) :
    deriv (fun r : ℝ ↦ clock r s) T =
      deriv Real.smoothTransition (s + T) +
        deriv Real.smoothTransition (s - T) :=
  (hasDerivAt_clock_parameter T s).deriv

/-- The identity-face geometric direction is not the flat Hamiltonian gate. -/
theorem deriv_clock_parameter_zero (s : ℝ) :
    deriv (fun r : ℝ ↦ clock r s) 0 = 2 * deriv Real.smoothTransition s := by
  simpa only [add_zero, sub_zero, two_mul] using deriv_clock_parameter 0 s

theorem deriv_clock_parameter_zero_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < deriv (fun r : ℝ ↦ clock r s) 0 := by
  rw [deriv_clock_parameter_zero]
  exact mul_pos (by norm_num) (cylindricalTestTransition_deriv_pos hs)

/-- Reversing the original comparison reverses its geometric neck direction. -/
theorem hasDerivAt_compactClock_parameter (forward : Bool) (T s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ compactClock forward r (stripParameter s))
      ((if forward then (1 : ℝ) else -1) *
        (deriv Real.smoothTransition (s + T) +
          deriv Real.smoothTransition (s - T))) T := by
  cases forward
  · simpa [compactClock_stripParameter] using
      (hasDerivAt_clock_parameter T s).const_sub 1
  · simpa [compactClock_stripParameter] using hasDerivAt_clock_parameter T s

theorem contDiff_compactClock_parameter (forward : Bool) (q : ChordInterval) :
    ContDiff ℝ ∞ (fun T : ℝ ↦ compactClock forward T q) := by
  have h : ContDiff ℝ ∞
      (fun T : ℝ ↦ clock T (finiteStripParameter (q : ℝ))) :=
    contDiff_clock.comp
      (f := fun T : ℝ ↦ (T, finiteStripParameter (q : ℝ)))
      (contDiff_id.prodMk contDiff_const)
  by_cases hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1
  · simp only [compactClock, ite_eq_left hq]
    cases forward
    · simpa using contDiff_const.sub h
    · simpa using h
  · simp only [compactClock, ite_eq_right hq]
    exact contDiff_const

/-- The full compactified clock is continuous for every finite real neck;
the actual exact tail theorem supplies both endpoint values. -/
theorem continuous_compactClock (forward : Bool) (T : ℝ) :
    Continuous (compactClock forward T) := by
  let f (s : ℝ) := compactClock forward T (stripParameter s)
  have hf : Continuous f :=
    ((contDiff_compactClock_stripParameter forward).comp
      (contDiff_const.prodMk contDiff_id)).continuous
  have htail {s : ℝ} (hs : s ∈ sourceTails (|T| + 1)) :
      f s = if forward then 0 else 1 := by
    dsimp only [f]
    rw [compactClock_stripParameter, moving_clock_common_tails le_rfl hs]
    cases forward <;> norm_num
  obtain ⟨c, hc, h₀, h₁⟩ :=
    exists_stripPlateauCompactification f hf
      (if forward then 0 else 1) (if forward then 0 else 1) (|T| + 1)
      (fun _ hs ↦ htail (Or.inl hs)) (fun _ hs ↦ htail (Or.inr hs))
  have heq : (c : ChordInterval → ℝ) = compactClock forward T := by
    funext q
    by_cases hq₀ : (q : ℝ) = 0
    · have hq : q = chordStart := Subtype.ext hq₀
      rw [hq, h₀, compactClock_chordStart]
    by_cases hq₁ : (q : ℝ) = 1
    · have hq : q = chordFinish := Subtype.ext hq₁
      rw [hq, h₁, compactClock_chordFinish]
    · have hi : (q : ℝ) ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne q.property.1 (Ne.symm hq₀),
          lt_of_le_of_ne q.property.2 hq₁⟩
      exact (congrArg c (stripParameter_finiteStripParameter q hi)).symm.trans
        ((hc _).trans (congrArg (compactClock forward T)
          (stripParameter_finiteStripParameter q hi)))
  rw [← heq]
  exact c.continuous

/-- Relative to the reference neck, move only the lower edge by its actual
clock difference.  The upper edge and both full chord faces are fixed. -/
def sectionGaugeClock (forward : Bool) (T₀ T : ℝ) (q : Square) : ℝ :=
  (1 - (q.2 : ℝ)) * (compactClock forward T q.1 - compactClock forward T₀ q.1)

@[simp] theorem sectionGaugeClock_reference (forward : Bool) (T : ℝ) (q : Square) :
    sectionGaugeClock forward T T q = 0 := by simp [sectionGaugeClock]

@[simp] theorem sectionGaugeClock_upper (forward : Bool) (T₀ T : ℝ) (c : ChordInterval) :
    sectionGaugeClock forward T₀ T (c, chordFinish) = 0 := by simp [sectionGaugeClock]

@[simp] theorem sectionGaugeClock_chordStart (forward : Bool) (T₀ T : ℝ)
    (t : ChordInterval) :
    sectionGaugeClock forward T₀ T (chordStart, t) = 0 := by
  change (1 - (t : ℝ)) *
    (compactClock forward T chordStart - compactClock forward T₀ chordStart) = 0
  rw [compactClock_chordStart, compactClock_chordStart, sub_self, mul_zero]

@[simp] theorem sectionGaugeClock_chordFinish (forward : Bool) (T₀ T : ℝ)
    (t : ChordInterval) :
    sectionGaugeClock forward T₀ T (chordFinish, t) = 0 := by
  change (1 - (t : ℝ)) *
    (compactClock forward T chordFinish - compactClock forward T₀ chordFinish) = 0
  rw [compactClock_chordFinish, compactClock_chordFinish, sub_self, mul_zero]

theorem continuous_sectionGaugeClock (forward : Bool) (T₀ T : ℝ) :
    Continuous (sectionGaugeClock forward T₀ T) :=
  (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
    (((continuous_compactClock forward T).comp continuous_fst).sub
      ((continuous_compactClock forward T₀).comp continuous_fst))

/-- Successive chart changes use the same original clock differences. -/
theorem sectionGaugeClock_add (forward : Bool) (T₀ T₁ T₂ : ℝ) (q : Square) :
    sectionGaugeClock forward T₁ T₂ q + sectionGaugeClock forward T₀ T₁ q =
      sectionGaugeClock forward T₀ T₂ q := by
  dsimp only [sectionGaugeClock]
  ring

/-- In a neighborhood of one finite neck the entire chart change is zero
on the common physical tails, for every point of the closed time interval. -/
theorem sectionGaugeClock_local_tails (forward : Bool) (T₀ : ℝ) {T s : ℝ}
    (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1))
    (hs : s ∈ sourceTails (|T₀| + 2)) (t : ChordInterval) :
    sectionGaugeClock forward T₀ T (stripParameter s, t) = 0 := by
  have h₀ : T₀ ∈ Ioo (T₀ - 1) (T₀ + 1) := by constructor <;> linarith
  rw [sectionGaugeClock, moving_compactClock_local_tails forward T₀ hT hs,
    moving_compactClock_local_tails forward T₀ h₀ hs, sub_self, mul_zero]

theorem contDiff_sectionGaugeClock_parameter (forward : Bool) (T₀ : ℝ) (q : Square) :
    ContDiff ℝ ∞ (fun T : ℝ ↦ sectionGaugeClock forward T₀ T q) :=
  contDiff_const.mul ((contDiff_compactClock_parameter forward q.1).sub contDiff_const)

/-- Smoothness in both the geometric parameter and the original finite strip
coordinates, including the closed time boundaries. -/
theorem contDiffOn_sectionGaugeClock_spatial (forward : Bool) (T₀ : ℝ) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × (ℝ × ℝ) ↦ sectionGaugeClock forward T₀ p.1
        (stripParameter p.2.1, chordParameter p.2.2))
      (univ ×ˢ JainFirst.Floer.closedStrip) := by
  have hnow : ContDiff ℝ ∞
      (fun p : ℝ × (ℝ × ℝ) ↦ compactClock forward p.1 (stripParameter p.2.1)) :=
    (contDiff_compactClock_stripParameter forward).comp
      (f := fun p : ℝ × (ℝ × ℝ) ↦ (p.1, p.2.1))
      (contDiff_fst.prodMk contDiff_snd.fst)
  have href : ContDiff ℝ ∞
      (fun p : ℝ × (ℝ × ℝ) ↦ compactClock forward T₀ (stripParameter p.2.1)) :=
    (contDiff_compactClock_stripParameter forward).comp
      (f := fun p : ℝ × (ℝ × ℝ) ↦ (T₀, p.2.1))
      (contDiff_const.prodMk contDiff_snd.fst)
  have ht : ContDiffOn ℝ ∞
      (fun p : ℝ × (ℝ × ℝ) ↦ (chordParameter p.2.2 : ℝ))
      (univ ×ˢ JainFirst.Floer.closedStrip) :=
    contDiff_snd.snd.contDiffOn.congr
      (fun p hp ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hp.2))
  exact (contDiffOn_const.sub ht).mul (hnow.sub href).contDiffOn

theorem hasDerivAt_sectionGaugeClock_parameter
    (forward : Bool) (T₀ T s : ℝ) (t : ChordInterval) :
    HasDerivAt (fun r : ℝ ↦ sectionGaugeClock forward T₀ r (stripParameter s, t))
      ((1 - (t : ℝ)) * ((if forward then (1 : ℝ) else -1) *
        (deriv Real.smoothTransition (s + T) +
          deriv Real.smoothTransition (s - T)))) T := by
  simpa only [sectionGaugeClock] using
    ((hasDerivAt_compactClock_parameter forward T s).sub_const
      (compactClock forward T₀ (stripParameter s))).const_mul (1 - (t : ℝ))

theorem deriv_sectionGaugeClock_parameter_zero
    (forward : Bool) (T₀ s : ℝ) (t : ChordInterval) :
    deriv (fun r : ℝ ↦ sectionGaugeClock forward T₀ r (stripParameter s, t)) 0 =
      (1 - (t : ℝ)) * ((if forward then (1 : ℝ) else -1) *
        (2 * deriv Real.smoothTransition s)) := by
  simpa only [add_zero, sub_zero, two_mul] using
    (hasDerivAt_sectionGaugeClock_parameter forward T₀ 0 s t).deriv

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

/-- Apply the exact original ambient shear at the relative boundary clock. -/
def sectionGaugeMotion (T₀ T : ℝ) (q : Square) (x : Target) : Target :=
  planarGaugeMotion W (sectionGaugeClock forward T₀ T q) x

omit [Fintype D] in
@[simp] theorem sectionGaugeMotion_reference (T : ℝ) (q : Square) (x : Target) :
    sectionGaugeMotion W forward T T q x = x := by simp [sectionGaugeMotion]

omit [Fintype D] in
@[simp] theorem sectionGaugeMotion_upper (T₀ T : ℝ) (c : ChordInterval) (x : Target) :
    sectionGaugeMotion W forward T₀ T (c, chordFinish) x = x := by
  rw [sectionGaugeMotion, sectionGaugeClock_upper, planarGaugeMotion_zero]

omit [Fintype D] in
@[simp] theorem sectionGaugeMotion_chordStart
    (T₀ T : ℝ) (t : ChordInterval) (x : Target) :
    sectionGaugeMotion W forward T₀ T (chordStart, t) x = x := by
  rw [sectionGaugeMotion, sectionGaugeClock_chordStart, planarGaugeMotion_zero]

omit [Fintype D] in
@[simp] theorem sectionGaugeMotion_chordFinish
    (T₀ T : ℝ) (t : ChordInterval) (x : Target) :
    sectionGaugeMotion W forward T₀ T (chordFinish, t) x = x := by
  rw [sectionGaugeMotion, sectionGaugeClock_chordFinish, planarGaugeMotion_zero]

omit [Fintype D] in
/-- Every sphere coordinate is retained pointwise. -/
theorem sectionGaugeMotion_sphere_factors (T₀ T : ℝ) (q : Square) (x : Target) :
    (sectionGaugeMotion W forward T₀ T q x).1.2 = x.1.2 ∧
      (sectionGaugeMotion W forward T₀ T q x).2 = x.2 :=
  ⟨rfl, rfl⟩

omit [Fintype D] in
/-- The pointwise chart changes compose on the identical physical target. -/
theorem sectionGaugeMotion_comp (T₀ T₁ T₂ : ℝ) (q : Square) (x : Target) :
    sectionGaugeMotion W forward T₁ T₂ q (sectionGaugeMotion W forward T₀ T₁ q x) =
      sectionGaugeMotion W forward T₀ T₂ q x := by
  unfold sectionGaugeMotion
  rw [planarGaugeMotion_add, sectionGaugeClock_add]

omit [Fintype D] in
theorem sectionGaugeMotion_inverse (T₀ T : ℝ) (q : Square) (x : Target) :
    sectionGaugeMotion W forward T T₀ q (sectionGaugeMotion W forward T₀ T q x) = x := by
  rw [sectionGaugeMotion_comp, sectionGaugeMotion_reference]

omit [Fintype D] in
theorem sectionGaugeMotion_local_tails (T₀ : ℝ) {T s : ℝ}
    (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1))
    (hs : s ∈ sourceTails (|T₀| + 2)) (t : ChordInterval) (x : Target) :
    sectionGaugeMotion W forward T₀ T (stripParameter s, t) x = x := by
  rw [sectionGaugeMotion, sectionGaugeClock_local_tails forward T₀ hT hs,
    planarGaugeMotion_zero]

/-- Joint parameter/target smoothness of the literal pointwise chart change. -/
theorem contMDiff_sectionGaugeMotion_parameter (T₀ : ℝ) (q : Square) :
    ContMDiff ((𝓘(ℝ)).prod I) I ∞
      (fun p : ℝ × Target ↦ sectionGaugeMotion W forward T₀ p.1 q p.2) :=
  (contMDiff_planarGaugeMotion W).comp
    ((((contDiff_sectionGaugeClock_parameter forward T₀ q).contMDiff).comp
      contMDiff_fst).prodMk contMDiff_snd)

omit [Fintype D] in
/-- The same original lower graph at the reference neck is transported to
the actual graph at the new neck, without replacing the graph or labels. -/
theorem sectionGaugeMotion_lower_iff
    (T₀ T : ℝ) (c : ChordInterval) (x : Target)
    (K : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) :
    sectionGaugeMotion W forward T₀ T (c, chordStart) x ∈
        cobordismFixedBoundaryLower (profile W forward T c) K ↔
      x ∈ cobordismFixedBoundaryLower (profile W forward T₀ c) K := by
  have hclock : sectionGaugeClock forward T₀ T (c, chordStart) =
      compactClock forward T c - compactClock forward T₀ c := by
    simp [sectionGaugeClock]
  have hgraph (a : ℝ) :
      cylindricalTestComplexShear W.C W.H
          (compactClock forward T c - compactClock forward T₀ c)
          (cobordismFixedPlanarParam (profile W forward T₀ c) a) =
        cobordismFixedPlanarParam (profile W forward T c) a := by
    rw [← profile_eq_shear W forward T₀ c a, cylindricalTestComplexShear_add,
      sub_add_cancel]
    exact profile_eq_shear W forward T c a
  change (cylindricalTestComplexShear W.C W.H
      (sectionGaugeClock forward T₀ T (c, chordStart)) x.1.1 ∈
      range (cobordismFixedPlanarParam (profile W forward T c)) ∧ (x.1.2, x.2) ∈ K) ↔
    (x.1.1 ∈ range (cobordismFixedPlanarParam (profile W forward T₀ c)) ∧
      (x.1.2, x.2) ∈ K)
  rw [hclock]
  constructor
  · rintro ⟨⟨a, ha⟩, hx⟩
    refine ⟨⟨a, ?_⟩, hx⟩
    apply (cylindricalTestComplexShearHomeomorph W.C W.H
      (compactClock forward T c - compactClock forward T₀ c)).injective
    exact (hgraph a).trans ha
  · rintro ⟨⟨a, ha⟩, hx⟩
    exact ⟨⟨a, (hgraph a).symm.trans
      (congrArg (cylindricalTestComplexShear W.C W.H
        (compactClock forward T c - compactClock forward T₀ c)) ha)⟩, hx⟩

omit [Fintype D] in
/-- The actual planar boundary velocity in the original coordinates. It includes
the clock derivative even at neck zero. All sphere velocities are zero. -/
theorem hasDerivAt_sectionGaugeMotion_im
    (T₀ T s : ℝ) (t : ChordInterval) (x : Target) :
    HasDerivAt
      (fun r : ℝ ↦ (sectionGaugeMotion W forward T₀ r (stripParameter s, t) x).1.1.im)
      (((1 - (t : ℝ)) * ((if forward then (1 : ℝ) else -1) *
        (deriv Real.smoothTransition (s + T) +
          deriv Real.smoothTransition (s - T)))) *
        (W.incomingProfile x.1.1.re - W.outgoingProfile x.1.1.re)) T := by
  simpa only [sectionGaugeMotion, planarGaugeMotion, cylindricalTestComplexShear,
    NativeCylindricalTestWindow.incomingProfile, NativeCylindricalTestWindow.outgoingProfile] using
    ((hasDerivAt_sectionGaugeClock_parameter forward T₀ T s t).mul_const
      (W.incomingProfile x.1.1.re - W.outgoingProfile x.1.1.re)).const_add x.1.1.im

/-- The canonical same-map chart change is continuous on the entire compactified
strip, including both unchanged complete chord paths. -/
def sectionGaugePhysicalMap (T₀ T : ℝ) (u : C(Square, Target)) : C(Square, Target) :=
  ⟨fun q ↦ sectionGaugeMotion W forward T₀ T q (u q),
    (contMDiff_planarGaugeMotion W).continuous.comp
      ((continuous_sectionGaugeClock forward T₀ T).prodMk u.continuous)⟩

@[simp] theorem sectionGaugePhysicalMap_reference (T : ℝ) (u : C(Square, Target)) :
    sectionGaugePhysicalMap W forward T T u = u :=
  ContinuousMap.ext fun q ↦ sectionGaugeMotion_reference W forward T q (u q)

theorem sectionGaugePhysicalMap_chords (T₀ T : ℝ) (u : C(Square, Target))
    (t : ChordInterval) :
    sectionGaugePhysicalMap W forward T₀ T u (chordStart, t) = u (chordStart, t) ∧
      sectionGaugePhysicalMap W forward T₀ T u (chordFinish, t) = u (chordFinish, t) :=
  ⟨sectionGaugeMotion_chordStart W forward T₀ T t _, sectionGaugeMotion_chordFinish W forward T₀ T t _⟩

theorem sectionGaugePhysicalMap_upper (T₀ T : ℝ) (u : C(Square, Target))
    (c : ChordInterval) :
    sectionGaugePhysicalMap W forward T₀ T u (c, chordFinish) = u (c, chordFinish) :=
  sectionGaugeMotion_upper W forward T₀ T c _

theorem sectionGaugePhysicalMap_lower_iff (T₀ T : ℝ) (u : C(Square, Target))
    (c : ChordInterval) (K : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) :
    sectionGaugePhysicalMap W forward T₀ T u (c, chordStart) ∈
        cobordismFixedBoundaryLower (profile W forward T c) K ↔
      u (c, chordStart) ∈ cobordismFixedBoundaryLower (profile W forward T₀ c) K :=
  sectionGaugeMotion_lower_iff W forward T₀ T c _ K

/-- The full compactified physical maps obey the same chart cocycle law. -/
theorem sectionGaugePhysicalMap_comp (T₀ T₁ T₂ : ℝ) (u : C(Square, Target)) :
    sectionGaugePhysicalMap W forward T₁ T₂ (sectionGaugePhysicalMap W forward T₀ T₁ u) =
      sectionGaugePhysicalMap W forward T₀ T₂ u :=
  ContinuousMap.ext fun q ↦ sectionGaugeMotion_comp W forward T₀ T₁ T₂ q (u q)

theorem sectionGaugePhysicalMap_inverse (T₀ T : ℝ) (u : C(Square, Target)) :
    sectionGaugePhysicalMap W forward T T₀ (sectionGaugePhysicalMap W forward T₀ T u) = u := by
  rw [sectionGaugePhysicalMap_comp, sectionGaugePhysicalMap_reference]

theorem sectionGaugePhysicalMap_local_tails (T₀ : ℝ) {T s : ℝ}
    (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1))
    (hs : s ∈ sourceTails (|T₀| + 2)) (t : ChordInterval) (u : C(Square, Target)) :
    sectionGaugePhysicalMap W forward T₀ T u (stripParameter s, t) =
      u (stripParameter s, t) :=
  sectionGaugeMotion_local_tails W forward T₀ hT hs t _

/-- The canonical same-map chart change is jointly smooth in the neck and
both original strip coordinates whenever the original physical map is smooth.
This includes the source derivatives of the moving-boundary taper. -/
theorem sectionGaugePhysicalMap_jointSmooth (T₀ : ℝ) (u : C(Square, Target))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (stripMap u) JainFirst.Floer.closedStrip) :
    ContMDiffOn 𝓘(ℝ, ℝ × (ℝ × ℝ)) I ∞
      (fun p : ℝ × (ℝ × ℝ) ↦
        stripMap (sectionGaugePhysicalMap W forward T₀ p.1 u) p.2)
      (univ ×ˢ JainFirst.Floer.closedStrip) :=
  (contMDiff_planarGaugeMotion W).comp_contMDiffOn
    ((contDiffOn_sectionGaugeClock_spatial forward T₀).contMDiffOn.prodMk
      (hu.comp contDiff_snd.contMDiff.contMDiffOn (fun _ hp ↦ hp.2)))

end JainFirst.Pairwise.NativeRelativeContinuationMoving
