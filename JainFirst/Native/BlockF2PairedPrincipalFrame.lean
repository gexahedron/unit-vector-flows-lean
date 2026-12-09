module

public import JainFirst.Native.BlockF2PairedBoundaryFrame
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Module

/-!
# Paired frames with varying principal structure and fixed edge planes

Each paired basis gives an affine function of the varying principal structure.
Interpolating the two affine maps at a point of the strip preserves their
intertwining relation and fixes the prescribed real plane on each edge.
-/

public noncomputable section

open Function Module Set
open scoped BigOperators ContDiff

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {ι ι' V : Type} [Fintype ι] [Fintype ι']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Endomorphism" => (V →L[ℝ] V)
local notation "Point" => (ℝ × ℝ)

/-- The variation in the paired frame is linear in the change of structure. -/
def stripPairedPrincipalVariation (b : Basis (Sum ι ι) ℝ V) : Endomorphism →L[ℝ] Endomorphism :=
  ∑ i, ((ContinuousLinearMap.smulRightL ℝ V V) (b.coord (Sum.inr i)).toContinuousLinearMap).comp
    (ContinuousLinearMap.apply ℝ V (b (Sum.inl i)))

private theorem stripPairedPrincipalVariation_basis (b : Basis (Sum ι ι) ℝ V)
    (K : Endomorphism) (k : Sum ι ι) :
    stripPairedPrincipalVariation b K (b k) = Sum.elim (fun _ ↦ 0) (K ∘ b ∘ Sum.inl) k := by
  classical
  simp only [stripPairedPrincipalVariation, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.apply_apply, LinearMap.coe_toContinuousLinearMap', Basis.coord_apply,
    Basis.repr_self_apply]
  cases k with
  | inl j => simp
  | inr j =>
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp

/-- The linear variation gives exactly the paired frame that fixes the real
vectors and sends their reference J-images to their new J-images. -/
theorem stripPairedBoundaryFrame_eq_id_add_variation (b : Basis (Sum ι ι) ℝ V)
    (J₀ J : Endomorphism) (hPair : ∀ i, J₀ (b (Sum.inl i)) = b (Sum.inr i)) :
    stripPairedBoundaryFrame b J (fun i ↦ b (Sum.inl i)) =
      ContinuousLinearMap.id ℝ V + stripPairedPrincipalVariation b (J - J₀) := by
  apply ContinuousLinearMap.coe_injective
  apply b.ext
  intro k
  change stripPairedBoundaryFrame b J (fun i ↦ b (Sum.inl i)) (b k) =
    (ContinuousLinearMap.id ℝ V + stripPairedPrincipalVariation b (J - J₀)) (b k)
  rw [stripPairedBoundaryFrame_apply_basis, add_apply, ContinuousLinearMap.id_apply,
    stripPairedPrincipalVariation_basis]
  cases k with
  | inl i => simp
  | inr i => simp [hPair]

/-- The frame intertwines the reference and actual complex structures. -/
theorem stripPairedBoundaryFrame_intertwines_principal (b : Basis (Sum ι ι) ℝ V)
    (J₀ J : Endomorphism) (hSq : ∀ v, J (J v) = -v)
    (hSq₀ : ∀ v, J₀ (J₀ v) = -v)
    (hPair : ∀ i, J₀ (b (Sum.inl i)) = b (Sum.inr i)) (v : V) :
    J (stripPairedBoundaryFrame b J (fun i ↦ b (Sum.inl i)) v) =
      stripPairedBoundaryFrame b J (fun i ↦ b (Sum.inl i)) (J₀ v) := by
  let A := stripPairedBoundaryFrame b J (fun i ↦ b (Sum.inl i))
  suffices h : J.toLinearMap.comp A.toLinearMap = A.toLinearMap.comp J₀.toLinearMap from
    DFunLike.congr_fun h v
  apply b.ext
  intro k
  change J (A (b k)) = A (J₀ (b k))
  have hright (i : ι) : J₀ (b (Sum.inr i)) = -b (Sum.inl i) := by rw [← hPair, hSq₀]
  cases k with
  | inl i => simp [A, stripPairedBoundaryFrame_apply_basis, hPair]
  | inr i => simp [A, stripPairedBoundaryFrame_apply_basis, hSq, hright]

/-- Interpolate the two basis changes using the actual principal structure at
the point. The output maps from the model fibre into the current fibre. -/
@[expose] def stripPairedPrincipalFrame (b₀ : Basis (Sum ι ι) ℝ V)
    (b₁ : Basis (Sum ι' ι') ℝ V) (J : Endomorphism) (r : ℝ) : Endomorphism :=
  (1 - r) • stripPairedBoundaryFrame b₀ J (fun i ↦ b₀ (Sum.inl i)) +
    r • stripPairedBoundaryFrame b₁ J (fun i ↦ b₁ (Sum.inl i))

theorem stripPairedPrincipalFrame_var (b₀ : Basis (Sum ι ι) ℝ V)
    (b₁ : Basis (Sum ι' ι') ℝ V) (J₀ J : Endomorphism) (r : ℝ)
    (h₀ : ∀ i, J₀ (b₀ (Sum.inl i)) = b₀ (Sum.inr i))
    (h₁ : ∀ i, J₀ (b₁ (Sum.inl i)) = b₁ (Sum.inr i)) :
    stripPairedPrincipalFrame b₀ b₁ J r = ContinuousLinearMap.id ℝ V +
      ((1 - r) • stripPairedPrincipalVariation b₀ (J - J₀) +
        r • stripPairedPrincipalVariation b₁ (J - J₀)) := by
  rw [stripPairedPrincipalFrame,
    stripPairedBoundaryFrame_eq_id_add_variation b₀ J₀ J h₀,
    stripPairedBoundaryFrame_eq_id_add_variation b₁ J₀ J h₁]
  module

theorem stripPairedPrincipalFrame_intertwines (b₀ : Basis (Sum ι ι) ℝ V)
    (b₁ : Basis (Sum ι' ι') ℝ V) (J₀ J : Endomorphism) (r : ℝ)
    (hSq : ∀ v, J (J v) = -v) (hSq₀ : ∀ v, J₀ (J₀ v) = -v)
    (h₀ : ∀ i, J₀ (b₀ (Sum.inl i)) = b₀ (Sum.inr i))
    (h₁ : ∀ i, J₀ (b₁ (Sum.inl i)) = b₁ (Sum.inr i)) (v : V) :
    J (stripPairedPrincipalFrame b₀ b₁ J r v) = stripPairedPrincipalFrame b₀ b₁ J r (J₀ v) := by
  simp only [stripPairedPrincipalFrame, add_apply, smul_apply, map_add, map_smul,
    stripPairedBoundaryFrame_intertwines_principal b₀ J₀ J hSq hSq₀ h₀ v,
    stripPairedBoundaryFrame_intertwines_principal b₁ J₀ J hSq hSq₀ h₁ v]

theorem stripPairedPrincipalFrame_map_bottom (b₀ : Basis (Sum ι ι) ℝ V)
    (b₁ : Basis (Sum ι' ι') ℝ V) (J : Endomorphism) (P : Submodule ℝ V)
    (hP : Submodule.span ℝ (range fun i ↦ b₀ (Sum.inl i)) = P) :
    P.map (stripPairedPrincipalFrame b₀ b₁ J 0).toLinearMap = P := by
  rw [← hP]
  simpa only [stripPairedPrincipalFrame, sub_zero, one_smul, zero_smul, add_zero] using
    stripPairedBoundaryFrame_map_span b₀ J (fun i ↦ b₀ (Sum.inl i))

theorem stripPairedPrincipalFrame_map_top (b₀ : Basis (Sum ι ι) ℝ V)
    (b₁ : Basis (Sum ι' ι') ℝ V) (J : Endomorphism) (P : Submodule ℝ V)
    (hP : Submodule.span ℝ (range fun i ↦ b₁ (Sum.inl i)) = P) :
    P.map (stripPairedPrincipalFrame b₀ b₁ J 1).toLinearMap = P := by
  rw [← hP]
  simpa only [stripPairedPrincipalFrame, sub_self, zero_smul, one_smul, zero_add] using
    stripPairedBoundaryFrame_map_span b₁ J (fun i ↦ b₁ (Sum.inl i))

end JainFirst.Native.Slice.Block
