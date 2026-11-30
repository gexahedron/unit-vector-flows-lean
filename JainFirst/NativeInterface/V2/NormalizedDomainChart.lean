module

public import JainFirst.NativeInterface.V2.Analysis
public import JainFirst.NativeInterface.Coherence
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Polygon
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Fin.Tuple

/-!
# Global interior coordinates for normalized marked discs

After the first two normalized angles, the remaining angles are the cumulative sums
of positive gaps. The last gap fixes the scale, so the inverse coordinates are the
logarithms of the preceding gaps divided by that gap.
-/

public noncomputable section

open Function Set
open scoped BigOperators ContDiff

namespace JainFirst.NativeInterface.V2

private def lowerAngle : ℝ := 2 * Real.pi / 3

private def upperAngle : ℝ := 4 * Real.pi / 3

private theorem lowerAngle_pos : 0 < lowerAngle := by
  unfold lowerAngle
  linarith [Real.pi_pos]

private theorem angleRange_pos : 0 < upperAngle - lowerAngle := by
  unfold lowerAngle upperAngle
  linarith [Real.pi_pos]

private theorem upperAngle_lt : upperAngle < 2 * Real.pi := by
  unfold upperAngle
  linarith [Real.pi_pos]

private def gapWeight {k : ℕ} (t : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.snoc (fun j ↦ Real.exp (t j)) 1

private theorem gapWeight_pos {k : ℕ} (t : Fin k → ℝ) (i : Fin (k + 1)) :
    0 < gapWeight t i := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [gapWeight]
  · simp [gapWeight, Real.exp_pos]

private def gapTotal {k : ℕ} (t : Fin k → ℝ) : ℝ := ∑ i, gapWeight t i

private theorem gapTotal_pos {k : ℕ} (t : Fin k → ℝ) : 0 < gapTotal t :=
  Finset.sum_pos (fun i _ ↦ gapWeight_pos t i) Finset.univ_nonempty

private def gapScale {k : ℕ} (t : Fin k → ℝ) : ℝ := (upperAngle - lowerAngle) / gapTotal t

private theorem gapScale_pos {k : ℕ} (t : Fin k → ℝ) : 0 < gapScale t :=
  div_pos angleRange_pos (gapTotal_pos t)

private def normalizedGap {k : ℕ} (t : Fin k → ℝ) (i : Fin (k + 1)) : ℝ :=
  gapScale t * gapWeight t i

private theorem normalizedGap_pos {k : ℕ} (t : Fin k → ℝ) (i : Fin (k + 1)) :
    0 < normalizedGap t i :=
  mul_pos (gapScale_pos t) (gapWeight_pos t i)

private theorem sum_normalizedGap {k : ℕ} (t : Fin k → ℝ) :
    ∑ i, normalizedGap t i = upperAngle - lowerAngle := by
  simp only [normalizedGap, ← Finset.mul_sum]
  change ((upperAngle - lowerAngle) / gapTotal t) * gapTotal t = _
  exact div_mul_cancel₀ _ (gapTotal_pos t).ne'

private theorem partialSum_last {k : ℕ} (f : Fin k → ℝ) :
    Fin.partialSum f (Fin.last k) = ∑ i, f i := by
  unfold Fin.partialSum
  rw [List.take_of_length_le (by simp), Fin.sum_ofFn]

private def interiorTail {k : ℕ} (t : Fin k → ℝ) (i : Fin (k + 2)) : ℝ :=
  lowerAngle + Fin.partialSum (normalizedGap t) i

private theorem interiorTail_zero {k : ℕ} (t : Fin k → ℝ) : interiorTail t 0 = lowerAngle := by
  simp [interiorTail]

private theorem interiorTail_last {k : ℕ} (t : Fin k → ℝ) :
    interiorTail t (Fin.last (k + 1)) = upperAngle := by
  rw [interiorTail, partialSum_last, sum_normalizedGap]
  ring

private theorem interiorTail_ordered {k : ℕ} (t : Fin k → ℝ) : StrictMono (interiorTail t) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  simp only [interiorTail, Fin.partialSum_succ]
  linarith [normalizedGap_pos t i]

private def interiorAngles {k : ℕ} (t : Fin k → ℝ) : Fin (k + 3) → ℝ :=
  Fin.cons 0 (interiorTail t)

private theorem interiorAngles_last {k : ℕ} (t : Fin k → ℝ) :
    interiorAngles t (Fin.last (k + 2)) = upperAngle := by
  rw [← Fin.succ_last, interiorAngles, Fin.cons_succ, interiorTail_last]

/-- Place the punctures by cumulative sums of the normalized exponential gaps. -/
def normalizedDomainFromCoordinates {k : ℕ} (t : Fin k → ℝ) : NormalizedDomain (k + 2) := by
  have ht := interiorTail_ordered t
  have ha : StrictMono (interiorAngles t) :=
    Fin.strictMono_cons.mpr ⟨fun i ↦ lowerAngle_pos.trans_le
      (interiorTail_zero t ▸ ht.monotone (Fin.zero_le i)), ht⟩
  have hzero : interiorAngles t 0 = 0 := Fin.cons_zero _ _
  refine ⟨{ angle := interiorAngles t
            angle_nonneg := fun i ↦ hzero ▸ ha.monotone (Fin.zero_le i)
            angle_lt := fun i ↦ (ha.monotone (Fin.le_last i)).trans_lt
              (interiorAngles_last t ▸ upperAngle_lt)
            ordered := ha }, hzero, interiorAngles_last t, ?_⟩
  intro i hi
  have h : i = (0 : Fin (k + 2)).succ := Fin.ext hi
  change interiorAngles t i = lowerAngle
  rw [h, interiorAngles, Fin.cons_succ, interiorTail_zero]

private def originalTail {k : ℕ} (d : NormalizedDomain (k + 2)) (i : Fin (k + 2)) : ℝ :=
  d.val.angle i.succ

private def originalGap {k : ℕ} (d : NormalizedDomain (k + 2)) (i : Fin (k + 1)) : ℝ :=
  originalTail d i.succ - originalTail d i.castSucc

private theorem originalGap_pos {k : ℕ} (d : NormalizedDomain (k + 2)) (i : Fin (k + 1)) :
    0 < originalGap d i := by
  apply sub_pos.mpr
  exact d.val.ordered (Fin.succ_lt_succ_iff.mpr Fin.castSucc_lt_succ)

private theorem reconstruct_tail {k : ℕ} (d : NormalizedDomain (k + 2)) (i : Fin (k + 2)) :
    lowerAngle + Fin.partialSum (originalGap d) i = originalTail d i := by
  induction i using Fin.inductionOn with
  | zero =>
      simp only [Fin.partialSum_zero, add_zero, originalTail]
      exact (d.property.2.2 _ rfl).symm
  | succ j ih =>
      rw [Fin.partialSum_succ, ← add_assoc, ih, originalGap]
      ring

private theorem sum_originalGap {k : ℕ} (d : NormalizedDomain (k + 2)) :
    ∑ i, originalGap d i = upperAngle - lowerAngle := by
  have h := reconstruct_tail d (Fin.last (k + 1))
  rw [partialSum_last, originalTail, Fin.succ_last, d.property.2.1] at h
  change lowerAngle + (∑ i, originalGap d i) = upperAngle at h
  linarith

/-- Recover the free coordinates as logarithms of the ratios to the last gap. -/
def normalizedDomainCoordinates {k : ℕ} (d : NormalizedDomain (k + 2)) (i : Fin k) : ℝ :=
  Real.log (originalGap d i.castSucc / originalGap d (Fin.last k))

private theorem originalGap_fromCoordinates {k : ℕ} (t : Fin k → ℝ) :
    originalGap (normalizedDomainFromCoordinates t) = normalizedGap t := by
  funext i
  change interiorAngles t i.succ.succ - interiorAngles t i.castSucc.succ = normalizedGap t i
  simp only [interiorAngles, Fin.cons_succ, interiorTail, Fin.partialSum_succ]
  ring

private theorem normalizedCoordinates_left_inv {k : ℕ} (t : Fin k → ℝ) :
    normalizedDomainCoordinates (normalizedDomainFromCoordinates t) = t := by
  funext i
  simp only [normalizedDomainCoordinates, originalGap_fromCoordinates, normalizedGap,
    gapWeight, Fin.snoc_castSucc, Fin.snoc_last, mul_one]
  rw [mul_div_cancel_left₀ _ (gapScale_pos t).ne', Real.log_exp]

private theorem gapWeight_coordinates {k : ℕ} (d : NormalizedDomain (k + 2)) (i : Fin (k + 1)) :
    gapWeight (normalizedDomainCoordinates d) i = originalGap d i / originalGap d (Fin.last k) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [gapWeight, (originalGap_pos d (Fin.last k)).ne']
  · simp only [gapWeight, Fin.snoc_castSucc, normalizedDomainCoordinates]
    exact Real.exp_log (div_pos (originalGap_pos d j.castSucc) (originalGap_pos d (Fin.last k)))

private theorem normalizedGap_coordinates {k : ℕ} (d : NormalizedDomain (k + 2)) :
    normalizedGap (normalizedDomainCoordinates d) = originalGap d := by
  have htotal : gapTotal (normalizedDomainCoordinates d) =
      (upperAngle - lowerAngle) / originalGap d (Fin.last k) := by
    simp only [gapTotal, gapWeight_coordinates, ← Finset.sum_div, sum_originalGap]
  have hscale : gapScale (normalizedDomainCoordinates d) = originalGap d (Fin.last k) := by
    rw [gapScale, htotal, div_div_eq_mul_div, mul_div_cancel_left₀ _ angleRange_pos.ne']
  funext j
  rw [normalizedGap, hscale, gapWeight_coordinates]
  exact mul_div_cancel₀ _ (originalGap_pos d (Fin.last k)).ne'

private theorem domain_ext {n : ℕ} {d e : Domain n} (h : d.angle = e.angle) : d = e := by
  cases d
  cases e
  cases h
  rfl

private theorem normalizedCoordinates_right_inv {k : ℕ} (d : NormalizedDomain (k + 2)) :
    normalizedDomainFromCoordinates (normalizedDomainCoordinates d) = d := by
  apply Subtype.ext
  apply domain_ext
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact d.property.1.symm
  · change interiorAngles (normalizedDomainCoordinates d) j.succ = originalTail d j
    rw [interiorAngles, Fin.cons_succ, interiorTail, normalizedGap_coordinates]
    exact reconstruct_tail d j

private theorem contDiff_normalizedGap {k : ℕ} (i : Fin (k + 1)) :
    ContDiff ℝ ∞ (fun t : Fin k → ℝ ↦ normalizedGap t i) := by
  have hw (j : Fin (k + 1)) : ContDiff ℝ ∞ (fun t : Fin k → ℝ ↦ gapWeight t j) := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · simp only [gapWeight, Fin.snoc_last]
      exact contDiff_const
    · simp only [gapWeight, Fin.snoc_castSucc]
      exact Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ ↦ ℝ) j)
  have htotal : ContDiff ℝ ∞ (fun t : Fin k → ℝ ↦ gapTotal t) :=
    ContDiff.sum fun j _ ↦ hw j
  exact (contDiff_const.div htotal (fun t ↦ (gapTotal_pos t).ne')).mul (hw i)

/-- The global coordinates give a smooth family of actual angle lists. -/
theorem contDiff_normalizedDomain_angle (k : ℕ) :
    ContDiff ℝ ∞ (fun t : Fin k → ℝ ↦ (normalizedDomainFromCoordinates t).val.angle) := by
  have ht (i : Fin (k + 2)) : ContDiff ℝ ∞ (fun t : Fin k → ℝ ↦ interiorTail t i) := by
    induction i using Fin.inductionOn with
    | zero =>
        simp only [interiorTail_zero]
        exact contDiff_const
    | succ j ih =>
        simp only [interiorTail, Fin.partialSum_succ, ← add_assoc]
        exact ih.add (contDiff_normalizedGap j)
  apply contDiff_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change ContDiff ℝ ∞ (fun t : Fin k → ℝ ↦ interiorAngles t 0)
    simp only [interiorAngles, Fin.cons_zero]
    exact contDiff_const
  · simpa only [normalizedDomainFromCoordinates, interiorAngles, Fin.cons_succ] using ht j

/-- Global interior coordinates for the actual normalized stable disc domain. -/
def normalizedDomainHomeomorph (k : ℕ) : (Fin k → ℝ) ≃ₜ NormalizedDomain (k + 2) where
  toFun := normalizedDomainFromCoordinates
  invFun := normalizedDomainCoordinates
  left_inv := normalizedCoordinates_left_inv
  right_inv := normalizedCoordinates_right_inv
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_induced_rng.mpr (contDiff_normalizedDomain_angle k).continuous
  continuous_invFun := by
    have ha : Continuous (fun d : NormalizedDomain (k + 2) ↦ d.val.angle) :=
      (show Continuous (fun d : Domain (k + 2) ↦ d.angle) from continuous_induced_dom).comp
        continuous_subtype_val
    have hg (j : Fin (k + 1)) : Continuous (fun d : NormalizedDomain (k + 2) ↦ originalGap d j) :=
      ((continuous_apply j.succ.succ).comp ha).sub ((continuous_apply j.castSucc.succ).comp ha)
    exact continuous_pi fun i ↦ ((hg i.castSucc).div (hg (Fin.last k))
      (fun d ↦ (originalGap_pos d (Fin.last k)).ne')).log
      (fun d ↦ (div_pos (originalGap_pos d i.castSucc) (originalGap_pos d (Fin.last k))).ne')

/-- The global interior chart with the zero-edge sewing parameter convention. -/
def normalizedInteriorChart (k : ℕ) :
    OpenPartialHomeomorph (SewingParameters 0 k) (NormalizedDomain (k + 2)) := by
  letI : Unique (Fin 0 → ℝ) := ⟨⟨fun i ↦ Fin.elim0 i⟩, fun _ ↦ Subsingleton.elim _ _⟩
  exact ((Homeomorph.uniqueProd _ _).trans (normalizedDomainHomeomorph k)).toOpenPartialHomeomorph

theorem normalizedInteriorChart_source (k : ℕ) :
    (normalizedInteriorChart k).source = {p | SewingPositive p} := by
  ext p
  simp [normalizedInteriorChart, SewingPositive]

theorem normalizedInteriorChart_target (k : ℕ) : (normalizedInteriorChart k).target = univ := by
  simp [normalizedInteriorChart]

theorem normalizedInteriorChart_apply {k : ℕ} (p : SewingParameters 0 k) :
    normalizedInteriorChart k p = normalizedDomainFromCoordinates p.2 := by
  rfl

/-- The single-component interior patch, with its actual moving parent surface. -/
def normalizedInteriorSewingPatch {O : Type} {k : ℕ} (X : Fin (k + 3) → O)
    (thin : Set (SewingParameters 0 k × ℂ)) : SewingPatch O 0 k (k + 2) (k + 2) where
  parentLabels := X
  componentLabels := X
  parentDomain p := (normalizedDomainFromCoordinates p.2).val
  componentDomain p := (normalizedDomainFromCoordinates p.2).val
  region := {p | p.2 ∈ (normalizedDomainFromCoordinates p.1.2).val.surface}
  thin := thin
  embed _ := id

/-- The interior patch satisfies the coordinate clause for zero gluing parameters. -/
theorem normalizedInteriorSewingPatch_coordinates {O : Type} {k : ℕ} (X : Fin (k + 3) → O)
    (thin : Set (SewingParameters 0 k × ℂ)) :
    0 + k = (k + 2) - 2 ∧
      ∃ e : OpenPartialHomeomorph (SewingParameters 0 k) (NormalizedDomain (k + 2)),
        e.source = {p | SewingPositive p} ∧
        (∀ p ∈ e.source, SewingPositive p ∧
          (normalizedInteriorSewingPatch X thin).parentDomain p = (e p).val) ∧
        ∀ p z, (p, z) ∈ (normalizedInteriorSewingPatch X thin).region →
          (∀ i, 0 ≤ p.1 i) → p ∈ closure e.source := by
  refine ⟨by simp, normalizedInteriorChart k, normalizedInteriorChart_source k, ?_, ?_⟩
  · intro p hp
    exact ⟨fun i ↦ Fin.elim0 i, rfl⟩
  · intro p z hz hp
    simp [normalizedInteriorChart]

end JainFirst.NativeInterface.V2
