module

public import JainFirst.Native.BlockF2PrincipalStraightening
public import JainFirst.Native.BlockF2LocalBoundaryFrames
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Local simultaneous principal and one-edge plane straightening

The principal straightener transports the moving boundary vectors into a
constant complex structure. A paired-frame change then makes their span
constant. A final constant equivalence places it in the chosen model fibre.
-/

public noncomputable section

open Function Module Set
open scoped ContDiff

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Point" => (ℝ × ℝ)

/-- Smooth boundary vectors and a compatible paired reference basis give a
smooth local frame and inverse that straighten the principal coefficient
and the plane along the indicated edge at height `r`. -/
theorem exists_local_principal_and_boundary_straightening
    {ι V : Type} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V]
    {U : Set Point} (hU : IsOpen U) (s₀ r : ℝ) (hz₀ : (s₀, r) ∈ U)
    (J : Point → V →L[ℝ] V) (hJ : ContDiffOn ℝ ∞ J U)
    (hSq : ∀ z ∈ U, J z * J z = -1)
    (b : Basis (Sum ι ι) ℝ V)
    (hPair : ∀ i, J (s₀, r) (b (Sum.inl i)) = b (Sum.inr i))
    {I : Set ℝ} (hI : IsOpen I) (hs₀ : s₀ ∈ I)
    (u : ℝ → ι → V) (hu : ∀ i, ContDiffOn ℝ ∞ (fun s ↦ u s i) I)
    (hu₀ : ∀ i, u s₀ i = b (Sum.inl i))
    (F : Submodule ℝ V) (Jref : V →L[ℝ] V) (E : V ≃L[ℝ] V)
    (hE : ∀ v, Jref (E v) = E (J (s₀, r) v))
    (hF : (Submodule.span ℝ (range fun i ↦ b (Sum.inl i))).map E.toLinearMap = F) :
    ∃ W ⊆ U, IsOpen W ∧ (s₀, r) ∈ W ∧
      ∃ A B : Point → V →L[ℝ] V,
        ContDiffOn ℝ ∞ A W ∧ ContDiffOn ℝ ∞ B W ∧
        (∀ z ∈ W, LeftInverse (B z) (A z) ∧ RightInverse (B z) (A z) ∧
          ∀ v, Jref (A z v) = A z (J z v)) ∧
        ∀ s : ℝ, (s, r) ∈ W →
          (Submodule.span ℝ (range (u s))).map (A (s, r)).toLinearMap = F := by
  let z₀ : Point := (s₀, r)
  let J₀ := J z₀
  let C := fun z ↦ stripPrincipalStraightener J₀ (J z)
  let Ci := fun z ↦ (C z).inverse
  obtain ⟨U₁, hU₁U, hU₁, hz₁, hC, hCi, hCdata⟩ :=
    exists_local_stripPrincipalStraightener hU J hJ hSq hz₀
  have hCs : ContDiffOn ℝ ∞ C U₁ := hC
  have hCis : ContDiffOn ℝ ∞ Ci U₁ := hCi
  have hJ₀Sq (v : V) : J₀ (J₀ v) = -v :=
    DFunLike.congr_fun (hSq z₀ hz₀) v
  let g := fun s : ℝ ↦ (s, r)
  have hg : ContDiff ℝ ∞ g := by fun_prop
  let I₁ := I ∩ g ⁻¹' U₁
  have hI₁ : IsOpen I₁ := hI.inter (hU₁.preimage hg.continuous)
  have hs₁ : s₀ ∈ I₁ := ⟨hs₀, hz₁⟩
  let w := fun s i ↦ C (g s) (u s i)
  have hgI : MapsTo g I₁ U₁ := fun _ hs ↦ hs.2
  have hw (i : ι) : ContDiffOn ℝ ∞ (fun s ↦ w s i) I₁ :=
    (hCs.comp hg.contDiffOn hgI).clm_apply ((hu i).mono inter_subset_left)
  have hC₀ : C z₀ = ContinuousLinearMap.id ℝ V := stripPrincipalStraightener_self (hSq z₀ hz₀)
  have hw₀ (i : ι) : w s₀ i = b (Sum.inl i) := by
    change C z₀ (u s₀ i) = _
    rw [hC₀, ContinuousLinearMap.id_apply, hu₀]
  let D := fun s ↦ stripPairedBoundaryFrame b J₀ (w s)
  let Di := fun s ↦ (D s).inverse
  obtain ⟨I₂, hI₂I₁, hI₂, hs₂, hDs, hDis, hDdata⟩ :=
    exists_local_stripPairedBoundaryFrame b J₀ hJ₀Sq hPair hI₁ hs₁ w hw hw₀
  let W := U₁ ∩ Prod.fst ⁻¹' I₂
  have hW : IsOpen W := hU₁.inter (hI₂.preimage continuous_fst)
  let A := fun z : Point ↦ E.toContinuousLinearMap.comp ((Di z.1).comp (C z))
  let B := fun z : Point ↦ (Ci z).comp ((D z.1).comp E.symm.toContinuousLinearMap)
  have hCW : ContDiffOn ℝ ∞ C W := hCs.mono inter_subset_left
  have hCiW : ContDiffOn ℝ ∞ Ci W := hCis.mono inter_subset_left
  have hDW : ContDiffOn ℝ ∞ (D ∘ Prod.fst) W :=
    (show ContDiffOn ℝ ∞ D I₂ from hDs).comp contDiff_fst.contDiffOn (fun _ hz ↦ hz.2)
  have hDiW : ContDiffOn ℝ ∞ (Di ∘ Prod.fst) W :=
    (show ContDiffOn ℝ ∞ Di I₂ from hDis).comp contDiff_fst.contDiffOn (fun _ hz ↦ hz.2)
  have hAs : ContDiffOn ℝ ∞ A W := contDiffOn_const.clm_comp (hDiW.clm_comp hCW)
  have hBs : ContDiffOn ℝ ∞ B W := hCiW.clm_comp (hDW.clm_comp contDiffOn_const)
  refine ⟨W, inter_subset_left.trans hU₁U, hW, ⟨hz₁, hs₂⟩, A, B, hAs, hBs, ?_, ?_⟩
  · intro z hz
    have hCl : LeftInverse (Ci z) (C z) := (hCdata z hz.1).1
    have hCr : RightInverse (Ci z) (C z) := (hCdata z hz.1).2.1
    have hDl : LeftInverse (Di z.1) (D z.1) := (hDdata z.1 hz.2).1
    have hDr : RightInverse (Di z.1) (D z.1) := (hDdata z.1 hz.2).2.1
    have hCcomm (v : V) : J₀ (C z v) = C z (J z v) :=
      DFunLike.congr_fun (hCdata z hz.1).2.2 v
    have hDcomm (v : V) : J₀ (D z.1 v) = D z.1 (J₀ v) :=
      DFunLike.congr_fun (hDdata z.1 hz.2).2.2.1 v
    have hDicomm (v : V) : J₀ (Di z.1 v) = Di z.1 (J₀ v) := by
      apply hDl.injective
      rw [← hDcomm, hDr v, hDr (J₀ v)]
    refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
    · change Ci z (D z.1 (E.symm (E (Di z.1 (C z v))))) = v
      rw [E.symm_apply_apply]
      exact (congrArg (Ci z) (hDr (C z v))).trans (hCl v)
    · change E (Di z.1 (C z (Ci z (D z.1 (E.symm v))))) = v
      rw [hCr (D z.1 (E.symm v)), hDl (E.symm v), E.apply_symm_apply]
    · change Jref (E (Di z.1 (C z v))) = E (Di z.1 (C z (J z v)))
      rw [hE, hDicomm, hCcomm]
  · intro s hs
    let F₀ := Submodule.span ℝ (range fun i ↦ b (Sum.inl i))
    have hCD : (Submodule.span ℝ (range (u s))).map (C (s, r)).toLinearMap =
        F₀.map (D s).toLinearMap := by
      rw [(hDdata s hs.2).2.2.2, Submodule.map_span, ← range_comp]
      rfl
    have hDinv : (Di s).toLinearMap.comp (D s).toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ (hDdata s hs.2).1 v
    change (Submodule.span ℝ (range (u s))).map
      (E.toLinearMap.comp ((Di s).toLinearMap.comp (C (s, r)).toLinearMap)) = F
    rw [Submodule.map_comp ((Di s).toLinearMap.comp (C (s, r)).toLinearMap) E.toLinearMap _,
      Submodule.map_comp (C (s, r)).toLinearMap (Di s).toLinearMap _, hCD,
      ← Submodule.map_comp (D s).toLinearMap (Di s).toLinearMap F₀, hDinv, Submodule.map_id]
    exact hF

end JainFirst.Native.Slice.Block
