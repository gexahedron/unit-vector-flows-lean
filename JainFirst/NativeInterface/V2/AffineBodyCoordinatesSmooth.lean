module

public import JainFirst.NativeInterface.V2.AffineBodyCoordinates
public import JainFirst.NativeInterface.V2.StableNormalizationSmooth
import all JainFirst.NativeInterface.V2.AffineBodyCoordinates
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.StableNormalizationSmooth
import all JainFirst.NativeInterface.V2.NormalizedDomainChart
import all JainFirst.NativeInterface.V2.NormalizedRepresentativePatch
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
The actual inverse body coordinates are smooth along any smooth family
of marked angle lists.
-/

open Function Set
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiffOn_normalized_angles_of_angles {n : ℕ} (hn : 2 ≤ n)
    {d : E → Domain n} {S : Set E} (hd : ContDiffOn ℝ ∞ (fun x ↦ (d x).angle) S) :
    ContDiffOn ℝ ∞ (fun x ↦ (stableNormalizedDomain hn (d x)).val.angle) S := by
  classical
  let A := range (fun e : Domain n ↦ e.angle)
  let D (a : Fin (n + 1) → ℝ) : Domain n := if h : a ∈ A then h.choose else d 0
  have hD (a : Fin (n + 1) → ℝ) (ha : a ∈ A) : (D a).angle = a := by
    change ((if h : a ∈ A then h.choose else d 0) : Domain n).angle = a
    rw [dite_eq_left ha]
    exact ha.choose_spec
  have hAng : ContDiffOn ℝ ∞ (fun a ↦ (D a).angle) A :=
    contDiffOn_id.congr hD
  have hN := stableNormalizedDomain_contDiffOn hn hAng
  have hComp := hN.comp hd (fun x _ ↦ show (d x).angle ∈ A from ⟨d x, rfl⟩)
  apply hComp.congr
  intro x _
  have hE : D (d x).angle = d x := domain_eq_of_angles (hD _ ⟨d x, rfl⟩)
  exact congrArg (fun e : Domain n ↦ (stableNormalizedDomain hn e).val.angle) hE.symm

private theorem contDiffOn_normalizedCoordinates_of_angles {k : ℕ}
    {d : E → NormalizedDomain (k + 2)} {S : Set E}
    (hd : ContDiffOn ℝ ∞ (fun x ↦ (d x).val.angle) S) :
    ContDiffOn ℝ ∞ (fun x ↦ normalizedDomainCoordinates (d x)) S := by
  have hGap (j : Fin (k + 1)) : ContDiffOn ℝ ∞ (fun x ↦ originalGap (d x) j) S := by
    exact ((contDiff_apply ℝ (fun _ : Fin (k + 3) ↦ ℝ) j.succ.succ).comp_contDiffOn hd).sub
      ((contDiff_apply ℝ (fun _ : Fin (k + 3) ↦ ℝ) j.castSucc.succ).comp_contDiffOn hd)
  apply contDiffOn_pi.mpr
  intro i
  unfold normalizedDomainCoordinates
  exact ((hGap i.castSucc).div (hGap (Fin.last k))
    (fun x _ ↦ (originalGap_pos (d x) _).ne')).log
      (fun x _ ↦ (div_pos (originalGap_pos (d x) _) (originalGap_pos (d x) _)).ne')

/-- The actual body's inverse coordinates vary smoothly whenever its marked angles do. -/
theorem contDiffOn_componentBodyCenter_of_angles {n : ℕ} (hn : 2 ≤ n)
    {d : E → Domain n} {S : Set E} (hd : ContDiffOn ℝ ∞ (fun x ↦ (d x).angle) S) :
    ContDiffOn ℝ ∞ (fun x ↦ componentBodyCenter (d x) hn) S := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ k =>
      exact contDiffOn_normalizedCoordinates_of_angles (contDiffOn_normalized_angles_of_angles hn hd)

namespace DomainTree

variable {O : Type}

/-- The actual flattened inverse body coordinates are smooth when the
component representatives have smooth marked angles. -/
theorem contDiffOn_bodyCoordinates_of_angles (T : DomainTree O) (hT : T.Valid)
    {d : E → ∀ v, Domain (T.arity v)} {S : Set E}
    (hd : ∀ v, ContDiffOn ℝ ∞ (fun x ↦ (d x v).angle) S) :
    ContDiffOn ℝ ∞ (fun x ↦ T.bodyCoordinates hT (d x)) S := by
  apply contDiffOn_pi.mpr
  intro j
  let z := T.bodyIndex.symm j
  exact (contDiff_apply ℝ (fun _ : Fin (T.arity z.1 - 2) ↦ ℝ) z.2).comp_contDiffOn
    (contDiffOn_componentBodyCenter_of_angles (hT.1 z.1) (hd z.1))

end DomainTree
end JainFirst.NativeInterface.V2
