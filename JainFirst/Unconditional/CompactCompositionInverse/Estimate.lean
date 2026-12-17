module

public import JainFirst.Native.StripAnalysis.StripSmoothWeightSplice
public import JainFirst.Native.StripAnalysis.StripChartLocalInverse

/-! Operator norm estimate for the weighted difference in one common time-dependent chart. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 240000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Jet" => (V × V × V)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => Lp (Jet →L[ℝ] V) ∞ ν
local notation "Endo" => (V →L[ℝ] V)


/-- The extra term from varying the fibre inverse is measured against the
chart residual itself. The scalar weight acts on the identical value slot. -/
theorem middle_defect_bound
    (B : Point → Endo) (z : Point) (A J₀ : Endo) (dA D : V →L[ℝ] Endo)
    (ds dt : V) (E : Endo) (U N : Jet →L[ℝ] V) (b : ℝ)
    {K η : ℝ} (hk : 0 ≤ K) (hη : 0 ≤ η)
    (hB : ‖B z‖ ≤ K) (hD : ‖D‖ ≤ K) (hA : ‖A‖ ≤ K) (hdA : ‖dA‖ ≤ K)
    (hs : ‖ds‖ ≤ η) (ht : ‖dt‖ ≤ η) (hJ : ‖A-J₀‖ ≤ η) (he : ‖E‖ ≤ η)
    (hU : ∀ j : Jet, U (stripFibreJetField B z j) =
      B z (j.2.1 + A j.2.2 + dA j.1 dt) + D (B z j.1) (ds + A dt) + E (B z j.1) -
      b • B z j.1)
    (hN : ∀ j : Jet, N j = j.2.1 + J₀ j.2.2 - b • j.1) :
    ‖U.comp (stripFibreJetField B z) - (B z).comp N‖ ≤
      (K * (1 + K) + K * K * (1 + K) + K) * η := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro j
  have hj : ‖j.1‖ ≤ ‖j‖ := norm_fst_le j
  have htj : ‖j.2.2‖ ≤ ‖j‖ := (norm_snd_le _).trans (norm_snd_le j)
  have heq : (U.comp (stripFibreJetField B z) - (B z).comp N) j =
      B z ((A-J₀) j.2.2 + dA j.1 dt) + D (B z j.1) (ds + A dt) + E (B z j.1) := by
    simp only [sub_apply,ContinuousLinearMap.comp_apply,hU,hN,
      map_smul,map_add,map_sub]
    abel
  have hbj : ‖B z j.1‖ ≤ K * ‖j‖ := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul hB hj (norm_nonneg _) hk)
  have h₁ : ‖(A-J₀) j.2.2‖ ≤ η * ‖j‖ := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul hJ htj (norm_nonneg _) hη)
  have h₂ : ‖dA j.1 dt‖ ≤ K * ‖j‖ * η := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul ((dA.le_opNorm _).trans (mul_le_mul hdA hj (norm_nonneg _) hk))
      ht (norm_nonneg _) (by positivity)
  have h₃ : ‖ds + A dt‖ ≤ η + K * η :=
    (norm_add_le _ _).trans (add_le_add hs ((A.le_opNorm _).trans
      (mul_le_mul hA ht (norm_nonneg _) hk)))
  rw [heq]
  calc
    _ ≤ K * (η * ‖j‖ + K * ‖j‖ * η) + K * (K * ‖j‖) * (η + K * η) +
        η * (K * ‖j‖) := by
      refine norm_add_le_of_le (norm_add_le_of_le ?_ ?_) ?_
      · exact ((B z).le_opNorm _).trans (mul_le_mul hB (norm_add_le_of_le h₁ h₂) (norm_nonneg _) hk)
      · exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul ((D.le_opNorm _).trans (mul_le_mul hD hbj (norm_nonneg _) hk))
            h₃ (norm_nonneg _) (by positivity))
      · exact (E.le_opNorm _).trans (mul_le_mul he hbj (norm_nonneg _) hη)
    _ = _ := by ring

end JainFirst.Native.StripAnalysis
