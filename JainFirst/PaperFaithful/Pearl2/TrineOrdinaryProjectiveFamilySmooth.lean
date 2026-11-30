module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryMorseFrames

/-! A smooth family of linear coordinate changes induces a jointly smooth
family on the actual projective trine coordinates. The proof uses the
homogeneous ratios on the standard open affine charts. -/

public noncomputable section

open Function Projectivization Set TauCeti
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryMorse

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "V" => (Fin 4 → ℝ)
local notation "RP3" => ℙ ℝ V
local notation "I₃" => 𝓘(ℝ, Fin 3 → ℝ)

/-- Joint smoothness of an actual projective coordinate family follows from
joint smoothness on homogeneous vectors. -/
theorem contMDiff_projectiveFamily (A : ℝ → V ≃ₗ[ℝ] V)
    (hA : ContDiff ℝ ∞ (fun q : ℝ × V ↦ A q.1 q.2)) :
    ContMDiff (𝓘(ℝ).prod I₃) I₃ ∞ (fun q : ℝ × RP3 ↦ mapDiffeomorph (A q.1) ∞ q.2) := by
  intro p
  obtain ⟨i, hi⟩ := exists_mem_affineOpen p.2
  let U : Set (ℝ × RP3) := Prod.snd ⁻¹' affineOpen i
  have hU : IsOpen U := (isOpen_affineOpen i).preimage continuous_snd
  let rep : RP3 → V := fun q ↦ Fin.insertNth (α := fun _ ↦ ℝ) i 1 (affineChart i q)
  let w : ℝ × RP3 → V := fun q ↦ A q.1 (rep q.2)
  have hRepDiff : ContDiff ℝ ∞ (fun z : Fin 3 → ℝ ↦ Fin.insertNth (α := fun _ ↦ ℝ) i 1 z) :=
    (contDiff_const (c := (1 : ℝ))).finInsertNth (F := fun _ ↦ ℝ) i contDiff_id
  have hChart : ContMDiffOn (𝓘(ℝ).prod I₃) I₃ ∞ (fun q : ℝ × RP3 ↦ affineChart i q.2) U :=
    (contMDiffOn_affineChart i ∞).comp contMDiff_snd.contMDiffOn (fun _ hq ↦ hq)
  have hA' : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ (fun q : ℝ × V ↦ A q.1 q.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hA.contMDiff
  have hw : ContMDiffOn (𝓘(ℝ).prod I₃) 𝓘(ℝ, V) ∞ w U :=
    hA'.comp_contMDiffOn (contMDiff_fst.contMDiffOn.prodMk
      (hRepDiff.contMDiff.comp_contMDiffOn hChart))
  have hne (q : ℝ × RP3) : w q ≠ 0 :=
    (map_ne_zero_iff (A q.1) (A q.1).injective).2 (Fin.insertNth_one_ne_zero i _)
  have hmk (q : ℝ × RP3) (hq : q ∈ U) : mapDiffeomorph (A q.1) ∞ q.2 = mk ℝ (w q) (hne q) := by
    have hSource : q.2 ∈ affineOpen i := hq
    have he : (affineChart i).symm (affineChart i q.2) = q.2 :=
      (affineChart i).left_inv (by simpa using hSource)
    have hr := congrArg (fun x ↦ mapDiffeomorph (A q.1) ∞ x) he.symm
    rw [affineChart_symm_apply, coe_mapDiffeomorph, map_mk] at hr
    simpa only [coe_mapDiffeomorph, w, rep, LinearEquiv.coe_coe] using hr
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (hne p)
  let W := U ∩ (fun q ↦ w q j) ⁻¹' ({0} : Set ℝ)ᶜ
  have wj (k : Fin 4) : ContMDiffOn (𝓘(ℝ).prod I₃) 𝓘(ℝ) ∞ (fun q ↦ w q k) U :=
    contMDiffOn_pi_module_iff.1 hw k
  have hW : IsOpen W := (wj j).continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  let c : ℝ × RP3 → Fin 3 → ℝ := fun q k ↦ w q (j.succAbove k) / w q j
  have hc : ContMDiffOn (𝓘(ℝ).prod I₃) I₃ ∞ c W := by
    apply contMDiffOn_pi_module_iff.2
    intro k
    exact ((wj (j.succAbove k)).mono inter_subset_left).div₀
      ((wj j).mono inter_subset_left) fun q hq ↦ hq.2
  have hSmooth := (contMDiff_affineChart_symm j ∞).comp_contMDiffOn hc
  apply ContMDiffOn.contMDiffAt (s := W) _ (hW.mem_nhds ⟨hi, hj⟩)
  refine hSmooth.congr fun q hq ↦ ?_
  have hjq : mk ℝ (w q) (hne q) ∈ affineOpen j := (mk_mem_affineOpen_iff _ _ _).2 hq.2
  rw [Function.comp_apply, hmk q hq.1, show c q = affineChart j (mk ℝ (w q) (hne q)) from
    (affineChart_mk j (w q) (hne q)).symm,
    (affineChart j).left_inv (by simpa using hjq)]

end JainFirst.PaperFaithful.Pearl2.OrdinaryMorse
