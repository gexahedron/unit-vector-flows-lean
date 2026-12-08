module

public import JainFirst.Unconditional.ContinuationEndWindowPassage.ExactWindow

/-! Energy accounting for fixed windows of autonomous tail levels. The
closed source edges are null, and the translated physical window is counted
with the original continuation density and its original measure. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer Extraction.SmallEnergy

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form} {P : StripData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)

/-- The exact-end autonomous mass on a measurable window of the closed
strip is the original continuation mass on its horizontally translated
physical window. The window may include either or both source boundaries. -/
theorem shifted_autonomous_tail_mass
    (u : ContinuationStrip D lower upper input output)
    {A : Set ℝ} (hD : D.ExactOnStripData P A) (a : ℝ) {W : Set R2}
    (hW : MeasurableSet W) (hS : W ⊆ closedStrip)
    (hA : ∀ z ∈ W ∩ openStrip, z.1 + a ∈ A) :
    (∫ z in W, stripDensity P (compactStripShift a u.map) z) =
      ∫ z in (fun w : R2 ↦ w + (a, 0)) '' W, continuationDensity D u.map z := by
  let T : R2 ≃ₜ R2 := Homeomorph.addRight (a, 0)
  have hV : MeasurePreserving T volume volume := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) a).prod
      (MeasurePreserving.id (volume : Measure ℝ))
    rw [← Measure.volume_eq_prod] at h
    convert h using 1
    ext z <;> simp [T]
  change (∫ z in W, stripDensity P (compactStripShift a u.map) z) =
    ∫ z in T '' W, continuationDensity D u.map z
  rw [hV.setIntegral_image_emb T.measurableEmbedding]
  apply setIntegral_congr_ae hW
  filter_upwards [closedStrip_ae_le_openStrip hS] with z hz hzW
  exact u.compactStripShift_density_onEnd hD a z (hz hzW) (hA z ⟨hzW,hz hzW⟩)

/-- The fixed comparison window of an escaping end centre has the same
mass as its actual moving physical window as soon as the centre's shift
places it in the unchanged end collar. -/
theorem eventually_shifted_autonomous_tail_mass
    (u : ℕ → ContinuationStrip D lower upper input output)
    {A : Set ℝ} (hD : D.ExactOnStripData P A) (a : ℕ → ℝ) {W : Set R2}
    (hW : MeasurableSet W) (hS : W ⊆ closedStrip)
    (hA : ∀ᶠ n in atTop, ∀ z ∈ W ∩ openStrip, z.1 + a n ∈ A) :
    ∀ᶠ n in atTop,
      (∫ z in W, stripDensity P (compactStripShift (a n) (u n).map) z) =
        ∫ z in (fun w : R2 ↦ w + (a n, 0)) '' W, continuationDensity D (u n).map z :=
  hA.mono fun n hn ↦ shifted_autonomous_tail_mass (u n) hD (a n) hW hS hn

/-- Any fixed window bounded to the right eventually lies in the negative
exact collar when its centre escapes to the left. -/
theorem eventually_negative_autonomous_tail_mass
    (u : ℕ → ContinuationStrip D lower upper input output)
    {c : ℝ} (hD : D.ExactOnStripData P (Iic c)) {a : ℕ → ℝ} (ha : Tendsto a atTop atBot)
    {W : Set R2} (hW : MeasurableSet W) (hS : W ⊆ closedStrip)
    {B : ℝ} (hB : ∀ z ∈ W, z.1 ≤ B) :
    ∀ᶠ n in atTop,
      (∫ z in W, stripDensity P (compactStripShift (a n) (u n).map) z) =
        ∫ z in (fun w : R2 ↦ w + (a n, 0)) '' W, continuationDensity D (u n).map z :=
  eventually_shifted_autonomous_tail_mass u hD a hW hS <|
    (ha.eventually (eventually_le_atBot (c - B))).mono fun _ hn z hz ↦
      mem_Iic.2 (by linarith [hB z hz.1])

/-- Any fixed window bounded to the left eventually lies in the positive
exact collar when its centre escapes to the right. -/
theorem eventually_positive_autonomous_tail_mass
    (u : ℕ → ContinuationStrip D lower upper input output)
    {c : ℝ} (hD : D.ExactOnStripData P (Ici c)) {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {W : Set R2} (hW : MeasurableSet W) (hS : W ⊆ closedStrip)
    {B : ℝ} (hB : ∀ z ∈ W, B ≤ z.1) :
    ∀ᶠ n in atTop,
      (∫ z in W, stripDensity P (compactStripShift (a n) (u n).map) z) =
        ∫ z in (fun w : R2 ↦ w + (a n, 0)) '' W, continuationDensity D (u n).map z :=
  eventually_shifted_autonomous_tail_mass u hD a hW hS <|
    (ha.eventually (eventually_ge_atTop (c - B))).mono fun _ hn z hz ↦
      mem_Ici.2 (by linarith [hB z hz.1])

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.shifted_autonomous_tail_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.shifted_autonomous_tail_mass

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.eventually_shifted_autonomous_tail_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.eventually_shifted_autonomous_tail_mass

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.eventually_negative_autonomous_tail_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.eventually_negative_autonomous_tail_mass

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.eventually_positive_autonomous_tail_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.eventually_positive_autonomous_tail_mass
