module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugePrincipal
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmNormalizedEndAttachment
public import JainFirst.Unconditional.ContinuationActualIndex.NormalizedFrozenSignedTest

/-! Base each full transverse gauge at its own lower edge, keeping the original zeroth order cancellation and spectral gap. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

open Floer Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Endo" => (V →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "edge" b:max => (ite (b = true) (1 : ℝ) 0)

open TauCeti NativeInterface.V2
open JainFirst.Pairwise.NativeSelectedContinuationFredholm

variable [FiniteDimensional ℝ V]
    {δ : ℝ} {P₀ P₁ : Submodule ℝ V} {Jp Zp : ℝ → V →L[ℝ] V}
    (F : NormalizedEndAttachment δ P₀ P₁ Jp Zp)

def based (t : ℝ) : V ≃L[ℝ] V := (F.gauge 0).symm.trans (F.gauge t)

theorem based_zero : based F 0 = ContinuousLinearEquiv.refl ℝ V := by
  ext x
  exact (F.gauge 0).apply_symm_apply x

theorem based_smooth :
    ContDiffOn ℝ ∞ (fun t ↦ (based F t).toContinuousLinearMap) Width :=
  F.gauge_smooth.clm_comp (contDiffOn_const (c := (F.gauge 0).symm.toContinuousLinearMap))

theorem based_inv_smooth :
    ContDiffOn ℝ ∞ (fun t ↦ (based F t).symm.toContinuousLinearMap) Width :=
  (contDiffOn_const (c := (F.gauge 0).toContinuousLinearMap)).clm_comp F.inverse_smooth

theorem based_cancels (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (v : V) :
    Jp t (deriv (fun u ↦ (based F u).toContinuousLinearMap) t v) + Zp t (based F t v) = 0 := by
  let G (u : ℝ) := (F.gauge u).toContinuousLinearMap
  let C := (F.gauge 0).symm.toContinuousLinearMap
  have hd : DifferentiableAt ℝ G t :=
    (F.gauge_smooth.differentiableOn (by simp) _ (Ioo_subset_Icc_self ht)).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  have he : HasDerivAt (fun u ↦ (based F u).toContinuousLinearMap) ((deriv G t).comp C) t := by
    change HasDerivAt (fun u ↦ (G u).comp C) _ t
    simpa only [ContinuousLinearMap.comp_zero,add_zero,zero_add] using
      hd.hasDerivAt.clm_comp (hasDerivAt_const t C)
  rw [he.deriv]
  exact F.potential_cancels t ht (C v)

theorem based_apply (t : ℝ) (v : V) : based F t (F.gauge 0 v) = F.gauge t v := by
  simp [based]

theorem based_disjoint (hδ : 0 ≤ δ) :
    Disjoint (P₀.comap (based F 0).toLinearMap) (P₁.comap (based F 1).toLinearMap) := by
  have h := normalizedFrozenPlanes_disjoint_of_zeroShift F.J F.Q₀ F.Q₁
    (F.transverse 0 (by rw [abs_zero]; exact hδ.trans_lt F.retained_lt_gap))
  rw [Submodule.disjoint_def] at h ⊢
  intro x hx hy
  have hm := F.inverse_lower (show F.gauge 0 ((F.gauge 0).symm x) ∈ P₀ from hx)
  have hp := F.inverse_upper (show F.gauge 1 ((F.gauge 0).symm x) ∈ P₁ from hy)
  rw [ContinuousLinearEquiv.symm_apply_apply] at hm hp
  exact (F.gauge 0).symm.injective ((h _ hm hp).trans (map_zero _).symm)

/-- Extend only the auxiliary end matrix away from the closed width. On the open
width its ordinary derivative is exactly the one in the potential cancellation. -/
theorem exists_cancelling_extension :
    ∃ B : ℝ → Endo, ContDiff ℝ 1 B ∧
      (∀ t ∈ Width, B t = (based F t).toContinuousLinearMap) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v : V, Jp t (deriv B t v) + Zp t (B t v) = 0 := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨B,hB,he,hd⟩ := exists_contDiffOne_eqOn_closedInterval ((based_smooth F).of_le (by simp))
  refine ⟨B,hB,fun _ ht ↦ he ht,?_⟩
  intro t ht v
  rw [hd ht,he (Ioo_subset_Icc_self ht)]
  exact based_cancels F t ht v

end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
