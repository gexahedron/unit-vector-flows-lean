module

public import JainFirst.Native.StripAnalysis.StripPlateauPlaneFrame
public import JainFirst.Native.StripAnalysis.StripUnitaryPlaneFrame
import all JainFirst.Native.StripAnalysis.StripProjectedEndFrame

/-! Smooth unitary frames of a pair of Lagrangian edges with literal constant ends. -/

public noncomputable section

open Complex Filter Function Matrix Set
open scoped ContDiff Matrix.Norms.Elementwise

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "H" n => EuclideanSpace ℂ (Fin n)
local notation "U" n => Matrix.unitaryGroup (Fin n) ℂ
local notation "Mat" n => Matrix (Fin n) (Fin n) ℂ
local instance complexEuclideanRealInnerProduct (n : ℕ) : InnerProductSpace ℝ (H n) :=
  InnerProductSpace.rclikeToReal ℂ (H n)

/-- The given planes have exact smooth unitary frames and prescribed constant planes
on the tails. Their limiting unitary frames span those actual end planes. -/
theorem exists_stripUnitaryFrames_of_plateau {n : ℕ}
    (P : Bool → ℝ → Submodule ℝ (H n)) (Q : Bool → Bool → Submodule ℝ (H n))
    (hP : ∀ b, ContDiff ℝ ∞ (fun s ↦ (P b s).starProjection))
    (hRank : ∀ b s, Module.finrank ℝ (P b s) = n)
    (hIso : ∀ b s, ∀ x ∈ P b s, ∀ y ∈ P b s, (inner ℂ x y).im = 0)
    (hEnd : ∀ b d, ∀ᶠ s in stripAxisTail d, P b s = Q d b) :
    ∃ (U₁ : Bool → ℝ → U n) (W : Bool → Bool → U n) (R : ℝ), 0 < R ∧
      (∀ b, ContDiff ℝ ∞ (fun s ↦ (U₁ b s : Mat n))) ∧
      (∀ b s, (U₁ b s : Mat n).realImage = P b s) ∧
      (∀ b d, (W b d : Mat n).realImage = Q d b) ∧
      ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → U₁ b s = W b d := by
  classical
  choose A B hA hAi hAr hAt using fun b ↦ exists_contDiff_stripPlaneFrame_of_plateau
    (P b) (fun d ↦ Q d b) n (hP b) (hRank b) (hEnd b)
  choose U₁ hU hRange hEqual using fun b ↦ exists_smooth_unitary_of_realPlaneFrame
    (A b) (hA b) (hAi b) (by
      intro s x hx y hy
      rw [hAr b s] at hx hy
      exact hIso b s x hx y hy)
  have hImage (b : Bool) (s : ℝ) : (U₁ b s : Mat n).realImage = P b s :=
    (hRange b s).trans (hAr b s)
  have hW (b d : Bool) : ∃ w : U n, (w : Mat n).realImage = Q d b ∧
      ∀ᶠ s in stripAxisTail d, U₁ b s = w := by
    cases d
    · obtain ⟨s, hs⟩ := eventually_atBot.mp ((hAt b false).and (hEnd b false))
      refine ⟨U₁ b s, (hImage b s).trans (hs s le_rfl).2, ?_⟩
      filter_upwards [eventually_le_atBot s] with r hr
      exact hEqual b r s ((hs r hr).1.trans (hs s le_rfl).1.symm)
    · obtain ⟨s, hs⟩ := eventually_atTop.mp ((hAt b true).and (hEnd b true))
      refine ⟨U₁ b s, (hImage b s).trans (hs s le_rfl).2, ?_⟩
      filter_upwards [eventually_ge_atTop s] with r hr
      exact hEqual b r s ((hs r hr).1.trans (hs s le_rfl).1.symm)
  choose W hWs hWt using hW
  obtain ⟨a, ha⟩ := eventually_atBot.mp ((hWt false false).and (hWt true false))
  obtain ⟨b, hb⟩ := eventually_atTop.mp ((hWt false true).and (hWt true true))
  let R := max 1 (max (-a) b)
  have hRa : -R ≤ a := neg_le.mp ((le_max_left (-a) b).trans (le_max_right 1 _))
  have hRb : b ≤ R := (le_max_right (-a) b).trans (le_max_right 1 _)
  refine ⟨U₁, W, R, (show (0 : ℝ) < 1 by norm_num).trans_le (le_max_left _ _),
    hU, hImage, hWs, ?_⟩
  intro e d s hs
  cases d
  · have h := ha s (hs.trans hRa)
    cases e
    · exact h.1
    · exact h.2
  · have h := hb s (hRb.trans hs)
    cases e
    · exact h.1
    · exact h.2

end JainFirst.Native.StripAnalysis

