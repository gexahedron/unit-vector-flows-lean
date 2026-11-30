module

public import JainFirst.Native.StripAnalysis.StripSpliceSymbolBounds
import all JainFirst.Native.BlockF2FibreFieldTransport

/-! Quantitative comparison in the actual inverse moving frame at the
centre of the splice, retaining the same logarithmic weight on both sides. -/

public noncomputable section

open Function

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripFibreJetField)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (V × V × V)
local notation "Endo" => (V →L[ℝ] V)
local notation "Symbol" => (Jet →L[ℝ] V)
local notation "Id" => ContinuousLinearMap.id ℝ V

/-- The principal and lower coefficient differences and the first
derivative of the true central inverse frame suffice for a small defect.
The nonconstant scalar shift cancels pointwise, so its chosen weight is
unchanged throughout the whole middle. -/
theorem norm_neckSpliceSymbol_commutator_le
    (B : Point → Endo) (z : Point) (A A₀ : Symbol) (J J₀ K : Endo) (a : ℝ)
    (hA : ∀ j : Jet, A j = j.2.1 + J j.2.2 + K j.1 - a • j.1)
    (hA₀ : ∀ j : Jet, A₀ j = j.2.1 + J₀ j.2.2 - a • j.1) :
    ‖A.comp (stripFibreJetField B z)-(B z).comp A₀‖ ≤
      ‖fderiv ℝ B z‖*(1+‖J‖) + ‖K‖*‖B z‖ +
      ‖J-J₀‖*‖B z‖ + (2*‖J₀‖)*‖B z-Id‖ := by
  let Ds := fderiv ℝ B z (1,0)
  let Dt := fderiv ℝ B z (0,1)
  have hDs : ‖Ds‖ ≤ ‖fderiv ℝ B z‖ := by
    simpa only [Ds,Prod.norm_def,norm_one,norm_zero,max_eq_left zero_le_one,mul_one]
      using (fderiv ℝ B z).le_opNorm ((1,0) : Point)
  have hDt : ‖Dt‖ ≤ ‖fderiv ℝ B z‖ := by
    simpa only [Dt,Prod.norm_def,norm_one,norm_zero,max_eq_right zero_le_one,mul_one]
      using (fderiv ℝ B z).le_opNorm ((0,1) : Point)
  have h := norm_spliceSymbol_commutator_le B z A A₀ J J₀ (K-a • Id) (-a • Id)
    (fun j ↦ by rw [hA,sub_apply,smul_apply,
      ContinuousLinearMap.id_apply,add_sub_assoc])
    (fun j ↦ by rw [hA₀,smul_apply,ContinuousLinearMap.id_apply,
      neg_smul,sub_eq_add_neg])
  have hCancel : Ds + J.comp Dt + (K-a • Id).comp (B z) -(B z).comp (-a • Id) =
      Ds+J.comp Dt+K.comp (B z) := by
    simp only [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.smul_comp,ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id,
      neg_smul,ContinuousLinearMap.comp_neg]
    abel
  have hPrincipal : J.comp (B z)-(B z).comp J₀ =
      (J-J₀).comp (B z) + (J₀.comp (B z-Id)-(B z-Id).comp J₀) := by
    simp only [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id]
    abel
  change ‖_‖ ≤ ‖Ds + J.comp Dt + (K-a • Id).comp (B z) -(B z).comp (-a • Id)‖ +
      ‖J.comp (B z)-(B z).comp J₀‖ at h
  rw [hCancel,hPrincipal] at h
  have hLow : ‖Ds+J.comp Dt+K.comp (B z)‖ ≤ ‖fderiv ℝ B z‖*(1+‖J‖)+‖K‖*‖B z‖ := calc
    _ ≤ ‖Ds‖+‖J.comp Dt‖+‖K.comp (B z)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖fderiv ℝ B z‖+‖J‖*‖fderiv ℝ B z‖+‖K‖*‖B z‖ :=
      add_le_add (add_le_add hDs ((J.opNorm_comp_le Dt).trans
        (mul_le_mul_of_nonneg_left hDt (norm_nonneg _)))) (K.opNorm_comp_le _)
    _ = _ := by ring
  have hPrinc : ‖(J-J₀).comp (B z) + (J₀.comp (B z-Id)-(B z-Id).comp J₀)‖ ≤
      ‖J-J₀‖*‖B z‖+(2*‖J₀‖)*‖B z-Id‖ := calc
    _ ≤ ‖(J-J₀).comp (B z)‖+‖J₀.comp (B z-Id)-(B z-Id).comp J₀‖ := norm_add_le _ _
    _ ≤ ‖J-J₀‖*‖B z‖+(‖J₀‖*‖B z-Id‖+‖B z-Id‖*‖J₀‖) :=
      add_le_add ((J-J₀).opNorm_comp_le _) ((norm_sub_le _ _).trans
        (add_le_add (J₀.opNorm_comp_le _) ((B z-Id).opNorm_comp_le _)))
    _ = _ := by ring
  exact h.trans ((add_le_add hLow hPrinc).trans_eq (by ring))

end JainFirst.Native.StripAnalysis
