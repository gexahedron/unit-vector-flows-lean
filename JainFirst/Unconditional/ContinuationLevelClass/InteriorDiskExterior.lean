module

public import JainFirst.DiscBoundaryWinding
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.Contractible
import all JainFirst.DiscBoundaryWinding
import all TauCeti.Topology.Category.TopPair

/-!
# Preserve the circular exterior, rather than killing the local class

The exterior of the literal unit disk includes into the punctured
plane by a homotopy equivalence, by a positive radial push. Thus a
winding comparison can be lifted back to the real supporting disk
exterior, where the capped map is actually constant.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Metric Set TauCeti Topology
open scoped unitInterval

namespace JainFirst.Unconditional.ContinuationLevelClass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

def nativeDiskExterior : Set ℂ := {z | 1 ≤ ‖z‖}

theorem nativeDiskExterior_subset_punctured :
    nativeDiskExterior ⊆ ({(0:ℂ)}ᶜ : Set ℂ) := by
  intro z hz h
  change 1 ≤ ‖z‖ at hz
  change z = 0 at h
  rw [h,norm_zero] at hz
  linarith

abbrev nativeDiskExteriorPair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of ℂ) nativeDiskExterior

def nativeDiskExterior_to_punctured : nativeDiskExteriorPair ⟶ complexPuncturedPair :=
  TopPair.ofSubsetMap (𝟙 (TopCat.of ℂ)) nativeDiskExterior_subset_punctured

private def nativeExteriorInclusion : C(nativeDiskExterior,({(0:ℂ)}ᶜ : Set ℂ)) :=
  ⟨fun z ↦ ⟨z.val,nativeDiskExterior_subset_punctured z.property⟩,
    continuous_subtype_val.subtype_mk _⟩

private def exteriorWeight (z : ({(0:ℂ)}ᶜ : Set ℂ)) : ℝ :=
  max 1 ‖(z:ℂ)‖⁻¹

private theorem punctured_norm_pos (z : ({(0:ℂ)}ᶜ : Set ℂ)) : 0 < ‖(z:ℂ)‖ :=
  norm_pos_iff.2 z.property

private theorem continuous_exteriorWeight : Continuous exteriorWeight :=
  continuous_const.max (continuous_subtype_val.norm.inv₀ (fun z ↦ (punctured_norm_pos z).ne'))

private theorem exteriorWeight_pos (z : ({(0:ℂ)}ᶜ : Set ℂ)) : 0 < exteriorWeight z :=
  zero_lt_one.trans_le (le_max_left _ _)

private def nativeExteriorPush : C(({(0:ℂ)}ᶜ : Set ℂ),nativeDiskExterior) := by
  have hmem (z : ({(0:ℂ)}ᶜ : Set ℂ)) : exteriorWeight z • (z:ℂ) ∈ nativeDiskExterior := by
    change 1 ≤ ‖exteriorWeight z • (z:ℂ)‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (exteriorWeight_pos z)]
    calc
      1 = ‖(z:ℂ)‖⁻¹ * ‖(z:ℂ)‖ := (inv_mul_cancel₀ (punctured_norm_pos z).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  exact ⟨fun z ↦ ⟨exteriorWeight z • (z:ℂ), hmem z⟩,
    (continuous_exteriorWeight.smul continuous_subtype_val).subtype_mk hmem⟩

private def nativeExteriorInclusionEquiv :
    ContinuousMap.HomotopyEquiv nativeDiskExterior ({(0:ℂ)}ᶜ : Set ℂ) where
  toFun := nativeExteriorInclusion
  invFun := nativeExteriorPush
  left_inv := by
    have h : nativeExteriorPush.comp nativeExteriorInclusion = ContinuousMap.id _ := by
      apply ContinuousMap.ext
      intro z
      apply Subtype.ext
      have h : ‖(z:ℂ)‖⁻¹ ≤ 1 := (inv_le_one₀
        (punctured_norm_pos (nativeExteriorInclusion z))).2 z.property
      change max 1 ‖(z:ℂ)‖⁻¹ • (z:ℂ) = z.val
      rw [max_eq_left h,one_smul]
    rw [h]
  right_inv := by
    let w (q : unitInterval × ({(0:ℂ)}ᶜ : Set ℂ)) :=
      (1-(q.1:ℝ))*exteriorWeight q.2 + (q.1:ℝ)
    have hw : Continuous w :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_exteriorWeight.comp continuous_snd)).add
        (continuous_subtype_val.comp continuous_fst)
    have hpos (q : unitInterval × ({(0:ℂ)}ᶜ : Set ℂ)) : 0 < w q := by
      have h := q.1.property
      have hc := exteriorWeight_pos q.2
      dsimp [w]
      by_cases h₀ : (q.1:ℝ) = 0
      · simpa only [h₀,sub_zero,one_mul,add_zero] using hc
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h.2) hc.le)
          (lt_of_le_of_ne h.1 (Ne.symm h₀))
    have hv (q : unitInterval × ({(0:ℂ)}ᶜ : Set ℂ)) :
        w q • (q.2:ℂ) ∈ ({(0:ℂ)}ᶜ : Set ℂ) := by
      change w q • (q.2:ℂ) ≠ 0
      exact smul_ne_zero (hpos q).ne' q.2.property
    refine ⟨?_⟩
    refine
      { toFun := fun q ↦ ⟨w q • (q.2:ℂ),hv q⟩
        continuous_toFun := (hw.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk hv
        map_zero_left := ?_
        map_one_left := ?_ }
    · intro z
      apply Subtype.ext
      change ((1-(0:ℝ))*exteriorWeight z + (0:ℝ)) • (z:ℂ) =
        exteriorWeight z • (z:ℂ)
      simp
    · intro z
      apply Subtype.ext
      change ((1-(1:ℝ))*exteriorWeight z + (1:ℝ)) • (z:ℂ) = (z:ℂ)
      simp

/-- Exact homology isomorphism from the disk's actual exterior pair
to the puncture pair. No chart, contraction or homological condition
on the *target* of a later physical cap is assumed. -/
theorem isIso_nativeDiskExterior_to_punctured (n : ℕ) :
    IsIso (TopPair.singularHomologyMap nativeDiskExterior_to_punctured Zₘ n) :=
  TopPair.isIso_singularHomologyMap_of_homotopyEquiv nativeDiskExterior_to_punctured
    (ContinuousMap.HomotopyEquiv.refl ℂ) nativeExteriorInclusionEquiv rfl rfl Zₘ n

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.isIso_nativeDiskExterior_to_punctured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.isIso_nativeDiskExterior_to_punctured
