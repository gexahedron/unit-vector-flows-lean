module

public import JainFirst.Unconditional.ContinuationActualIndex.SplicedShearDomain
public import JainFirst.Unconditional.ContinuationActualIndex.NormalizedProjection

/-! Keep the actual original trace field under the named physical splice.
The limiting projections are transported by the literal, possibly
different, lower and upper endpoint maps of the same frozen shear. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped Topology
open scoped ContDiff

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4
open JainFirst.Unconditional.ContinuationActualIndex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 95000

local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {D : Type} [Fintype D]

local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Endo" => (Fibre →L[ℝ] Fibre)
local notation "edge" b => (ite (b = true) (1 : ℝ) 0)
local notation "tail" d => (ite (d = true) (atTop : Filter ℝ) atBot)


/-- Transport the actual original smooth idempotents, with their exact
full signed exponential estimates. Both constant transverse limiting
gains remain the given frozen ones. -/
theorem exists_continuationIndexSplicedTraceProjectors
    (P : Bool → ℝ → Submodule ℝ Fibre)
    (Q : Bool → Bool → Submodule ℝ Fibre)
    (X : Bool → ℝ → Endo) (XEnd : Bool → Bool → Endo)
    (hX : ∀ b, ContDiff ℝ ∞ (X b))
    (hP : ∀ b s, (X b s).range = P b s)
    (hQ : ∀ d b, (XEnd d b).range = Q d b)
    (hId : ∀ b s x, X b s (X b s x) = X b s x)
    (hEndId : ∀ d b x, XEnd d b (XEnd d b x) = XEnd d b x)
    {r : ℝ} (hRate : ∀ d b, ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
      ‖X b s - XEnd d b‖ + ‖deriv (X b) s‖ ≤ C * Real.exp (-r*|s|))
    (am ap : ℝ) :
    let P' := continuationIndexNormalizedPlanes P am ap
    let aEnd (d b : Bool) := continuationIndexFibreShear (D := D) ((edge b) * (if d then ap else am))
    let Q' (d b : Bool) := (Q d b).comap (aEnd d b).toLinearMap
    ∃ (Y : Bool → ℝ → Endo) (YEnd : Bool → Bool → Endo),
      (∀ b s, (Y b s).range = P' b s) ∧ (∀ d b, (YEnd d b).range = Q' d b) ∧
      (∀ b s x, Y b s (Y b s x) = Y b s x) ∧
      (∀ d b x, YEnd d b (YEnd d b x) = YEnd d b x) ∧
      (∀ b, ContDiff ℝ ∞ (Y b)) ∧
      ∀ d b, ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
        ‖Y b s - YEnd d b‖ + ‖deriv (Y b) s‖ ≤ C * Real.exp (-r*|s|) := by
  dsimp only
  let A (b : Bool) (s : ℝ) := continuationIndexSplicedShear (D := D) am ap (s,edge b)
  let B (b : Bool) (s : ℝ) := continuationIndexSplicedShear (D := D) (-am) (-ap) (s,edge b)
  let k (d b : Bool) := (edge b) * (if d then ap else am)
  let AE (d b : Bool) := continuationIndexFibreShear (D := D) (k d b)
  let BE (d b : Bool) := continuationIndexFibreShear (D := D) (-k d b)
  let Y (b : Bool) (s : ℝ) := indexConjugateProjection (A b s) (B b s) (X b s)
  let YE (d b : Bool) := indexConjugateProjection (AE d b) (BE d b) (XEnd d b)
  have hA (b : Bool) : ContDiff ℝ ∞ (A b) :=
    (contDiff_continuationIndexSplicedShear (D := D) am ap).comp (contDiff_id.prodMk contDiff_const)
  have hB (b : Bool) : ContDiff ℝ ∞ (B b) :=
    (contDiff_continuationIndexSplicedShear (D := D) (-am) (-ap)).comp (contDiff_id.prodMk contDiff_const)
  have hR (d b : Bool) : ∀ᶠ s in tail d, A b s = AE d b ∧ B b s = BE d b := by
    cases d
    · change ∀ᶠ s in (atBot : Filter ℝ), _
      filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
      constructor
      · change continuationIndexFibreShear ((edge b) *
          ((1 - Real.smoothTransition s)*am + Real.smoothTransition s*ap)) =
          continuationIndexFibreShear (D := D) ((edge b)*am)
        apply congrArg (continuationIndexFibreShear (D := D))
        rw [Real.smoothTransition.zero_of_nonpos hs]
        ring
      · change continuationIndexFibreShear ((edge b) *
          ((1 - Real.smoothTransition s)*(-am) + Real.smoothTransition s*(-ap))) =
          continuationIndexFibreShear (D := D) (-((edge b)*am))
        apply congrArg (continuationIndexFibreShear (D := D))
        rw [Real.smoothTransition.zero_of_nonpos hs]
        ring
    · change ∀ᶠ s in (atTop : Filter ℝ), _
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      constructor
      · change continuationIndexFibreShear ((edge b) *
          ((1 - Real.smoothTransition s)*am + Real.smoothTransition s*ap)) =
          continuationIndexFibreShear (D := D) ((edge b)*ap)
        apply congrArg (continuationIndexFibreShear (D := D))
        rw [Real.smoothTransition.one_of_one_le hs]
        ring
      · change continuationIndexFibreShear ((edge b) *
          ((1 - Real.smoothTransition s)*(-am) + Real.smoothTransition s*(-ap))) =
          continuationIndexFibreShear (D := D) (-((edge b)*ap))
        apply congrArg (continuationIndexFibreShear (D := D))
        rw [Real.smoothTransition.one_of_one_le hs]
        ring
  have hBAv (b : Bool) (s : ℝ) (x : Fibre) : B b s (A b s x) = x :=
    continuationIndexSplicedShear_inverse am ap (s,edge b) x
  have hABv (b : Bool) (s : ℝ) (x : Fibre) : A b s (B b s x) = x := by
    simpa only [neg_neg] using continuationIndexSplicedShear_inverse (-am) (-ap) (s,edge b) x
  have hv (b : Bool) (s : ℝ) := indexConjugateProjection_range_idempotent
    (A b s) (B b s) (X b s) (hABv b s) (hBAv b s) (hId b s)
  have hve (d b : Bool) := indexConjugateProjection_range_idempotent
    (AE d b) (BE d b) (XEnd d b)
    (fun x ↦ by simpa only [neg_neg] using continuationIndexFibreShear_inverse (-k d b) x)
    (continuationIndexFibreShear_inverse (k d b)) (hEndId d b)
  obtain ⟨hs,hd⟩ := indexConjugateProjection_traceRate A B X AE BE XEnd hA hB hX hR hRate
  refine ⟨Y,YE,?_,?_,fun b s ↦ (hv b s).2,fun d b ↦ (hve d b).2,hs,hd⟩
  · intro b s
    change (Y b s).range = (P b s).comap (A b s).toLinearMap
    rw [(hv b s).1,hP]
  · intro d b
    change (YE d b).range = (Q d b).comap (AE d b).toLinearMap
    rw [(hve d b).1,hQ]

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_continuationIndexSplicedTraceProjectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_continuationIndexSplicedTraceProjectors
