module

public import JainFirst.Pairwise.DoubleMappingCylinder

@[expose] public section

/-!
# Actual handle slides compatible with both attached ends

The homotopies below are constructed maps on the quotient. The interval
formulas fix both endpoints, so they descend over both attaching faces.
-/

namespace JainFirst.Pairwise.DoubleMappingCylinder
noncomputable section
open Set Topology
open scoped unitInterval

universe u v w
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {A : Type w} [TopologicalSpace A] {f : C(A, X)} {g : C(A, Y)}

/-- Slide the handle coordinate through an endpoint-fixing family. -/
def slide (f : C(A, X)) (g : C(A, Y)) (ρ : C(I × I, I))
    (h0 : ∀ t, ρ (t, 0) = 0) (h1 : ∀ t, ρ (t, 1) = 1) :
    C(I × DoubleMappingCylinder f g, DoubleMappingCylinder f g) :=
  ((lift
    (⟨fun p : X × I => left f g p.1, by fun_prop⟩ : C(X × I, DoubleMappingCylinder f g)).curry
    (⟨fun p : (I × A) × I => handle f g (ρ (p.2, p.1.1), p.1.2), by fun_prop⟩ :
      C((I × A) × I, DoubleMappingCylinder f g)).curry
    (⟨fun p : Y × I => right f g p.1, by fun_prop⟩ : C(Y × I, DoubleMappingCylinder f g)).curry
    (fun a => by
      apply ContinuousMap.ext
      intro t
      change handle f g (ρ (t, 0), a) = left f g (f a)
      rw [h0 t, handle_zero])
    (fun a => by
      apply ContinuousMap.ext
      intro t
      change handle f g (ρ (t, 1), a) = right f g (g a)
      rw [h1 t, handle_one])).uncurry).comp ContinuousMap.prodSwap

@[simp] theorem slide_left (ρ : C(I × I, I))
    (h0 : ∀ t, ρ (t, 0) = 0) (h1 : ∀ t, ρ (t, 1) = 1) (t : I) (x : X) :
    slide f g ρ h0 h1 (t, left f g x) = left f g x := rfl

@[simp] theorem slide_right (ρ : C(I × I, I))
    (h0 : ∀ t, ρ (t, 0) = 0) (h1 : ∀ t, ρ (t, 1) = 1) (t : I) (y : Y) :
    slide f g ρ h0 h1 (t, right f g y) = right f g y := rfl

@[simp] theorem slide_handle (ρ : C(I × I, I))
    (h0 : ∀ t, ρ (t, 0) = 0) (h1 : ∀ t, ρ (t, 1) = 1) (t s : I) (a : A) :
    slide f g ρ h0 h1 (t, handle f g (s, a)) = handle f g (ρ (t, s), a) := rfl

/-- The descended slide has exactly the prescribed interval coordinate. -/
theorem height_slide (ρ : C(I × I, I))
    (h0 : ∀ t, ρ (t, 0) = 0) (h1 : ∀ t, ρ (t, 1) = 1) (t : I)
    (q : DoubleMappingCylinder f g) :
    height f g (slide f g ρ h0 h1 (t, q)) = ρ (t, height f g q) := by
  induction q using ind with
  | hl x => simp [h0]
  | hh p => rcases p with ⟨s,a⟩; rfl
  | hr y => simp [h1]

/-- An interval family starting at the identity gives an actual homotopy
starting at the identity on the complete attached handle domain. -/
theorem slide_start (ρ : C(I × I, I))
    (h0 : ∀ t, ρ (t, 0) = 0) (h1 : ∀ t, ρ (t, 1) = 1)
    (hstart : ∀ s, ρ (0, s) = s) (q : DoubleMappingCylinder f g) :
    slide f g ρ h0 h1 (0, q) = q := by
  induction q using ind with
  | hl x => rfl
  | hh p => rcases p with ⟨s,a⟩; simp [hstart]
  | hr y => rfl

/-- A fixed endpoint-preserving compression of the left two thirds. -/
def leftTarget : C(I, I) :=
  ⟨fun s => ⟨max 0 (3 * (s : ℝ) - 2),
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [s.property.2])⟩⟩, by
    apply Continuous.subtype_mk
    fun_prop⟩

/-- A fixed endpoint-preserving compression of the right two thirds. -/
def rightTarget : C(I, I) :=
  ⟨fun s => ⟨min 1 (3 * (s : ℝ)),
    ⟨le_min zero_le_one (by linarith [s.property.1]), min_le_left _ _⟩⟩, by
    apply Continuous.subtype_mk
    fun_prop⟩

@[simp] theorem leftTarget_zero : leftTarget 0 = 0 := by ext; simp [leftTarget]
@[simp] theorem leftTarget_one : leftTarget 1 = 1 := by ext; norm_num [leftTarget]
@[simp] theorem rightTarget_zero : rightTarget 0 = 0 := by ext; simp [rightTarget]
@[simp] theorem rightTarget_one : rightTarget 1 = 1 := by ext; norm_num [rightTarget]

theorem leftTarget_le (s : I) : leftTarget s ≤ s := by
  change max 0 (3 * (s : ℝ) - 2) ≤ s
  exact max_le s.property.1 (by linarith [s.property.2])

theorem le_rightTarget (s : I) : s ≤ rightTarget s := by
  change (s : ℝ) ≤ min 1 (3 * (s : ℝ))
  exact le_min s.property.2 (by linarith [s.property.1])

theorem leftTarget_eq_zero {s : I} (hs : (s : ℝ) < 2 / 3) : leftTarget s = 0 := by
  apply Subtype.ext
  change max 0 (3 * (s : ℝ) - 2) = 0
  exact max_eq_left (by linarith)

theorem rightTarget_eq_one {s : I} (hs : 1 / 3 < (s : ℝ)) : rightTarget s = 1 := by
  apply Subtype.ext
  change min 1 (3 * (s : ℝ)) = 1
  exact min_eq_left (by linarith)

/-- Interpolate to the left compression while fixing both attached faces. -/
def leftTime : C(I × I, I) :=
  ⟨fun p => Icc.convexComb p.2 (leftTarget p.2) p.1,
    (Icc.continuous_convexComb_prod (a := 0) (b := 1)).comp
      (continuous_snd.prodMk ((leftTarget.continuous.comp continuous_snd).prodMk continuous_fst))⟩

/-- Interpolate to the right compression while fixing both attached faces. -/
def rightTime : C(I × I, I) :=
  ⟨fun p => Icc.convexComb p.2 (rightTarget p.2) p.1,
    (Icc.continuous_convexComb_prod (a := 0) (b := 1)).comp
      (continuous_snd.prodMk ((rightTarget.continuous.comp continuous_snd).prodMk continuous_fst))⟩

@[simp] theorem leftTime_zero_end (t : I) : leftTime (t, 0) = 0 := by simp [leftTime]
@[simp] theorem leftTime_one_end (t : I) : leftTime (t, 1) = 1 := by simp [leftTime]
@[simp] theorem rightTime_zero_end (t : I) : rightTime (t, 0) = 0 := by simp [rightTime]
@[simp] theorem rightTime_one_end (t : I) : rightTime (t, 1) = 1 := by simp [rightTime]
@[simp] theorem leftTime_start (s : I) : leftTime (0, s) = s := by simp [leftTime]
@[simp] theorem rightTime_start (s : I) : rightTime (0, s) = s := by simp [rightTime]
@[simp] theorem leftTime_finish (s : I) : leftTime (1, s) = leftTarget s := by simp [leftTime]
@[simp] theorem rightTime_finish (s : I) : rightTime (1, s) = rightTarget s := by simp [rightTime]

theorem leftTime_le (t s : I) : leftTime (t, s) ≤ s := by
  change Icc.convexComb s (leftTarget s) t ≤ s
  simpa only [Icc.convexComb_symm] using
    Icc.convexComb_le (leftTarget_le s) (unitInterval.symm t)

theorem le_rightTime (t s : I) : s ≤ rightTime (t, s) :=
  Icc.le_convexComb (le_rightTarget s) t

end
end JainFirst.Pairwise.DoubleMappingCylinder
