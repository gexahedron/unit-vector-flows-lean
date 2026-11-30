module

public import JainFirst.Native.StripAnalysis.StripFibreSpliceOperator
import all JainFirst.Native.BlockF2FibreFieldTransport

/-! Product-rule bounds for the true first-jet commutator of an actual
local source splice, including differences of principal coefficients. -/

public noncomputable section

open Function Set TauCeti

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (V × V × V)
local notation "Endo" => (V →L[ℝ] V)

/-- The two true operator defects in common physical frames control the
completed commutator. The coefficient (K) includes the genuine chosen
weight correction. -/
theorem norm_spliceSymbol_commutator_le
    (B : Point → Endo) (z : Point) (A A₀ : Jet →L[ℝ] V)
    (J J₀ K K₀ : Endo)
    (hA : ∀ j : Jet, A j = j.2.1+J j.2.2+K j.1)
    (hA₀ : ∀ j : Jet, A₀ j = j.2.1+J₀ j.2.2+K₀ j.1) :
    ‖A.comp (stripFibreJetField B z)-(B z).comp A₀‖ ≤
      ‖fderiv ℝ B z (1,0) + J.comp (fderiv ℝ B z (0,1)) +
        K.comp (B z)-(B z).comp K₀‖ +
      ‖J.comp (B z)-(B z).comp J₀‖ := by
  let Ds := fderiv ℝ B z (1,0)
  let Dt := fderiv ℝ B z (0,1)
  let C := Ds+J.comp Dt+K.comp (B z)-(B z).comp K₀
  let P := J.comp (B z)-(B z).comp J₀
  change ‖A.comp (stripFibreJetField B z)-(B z).comp A₀‖ ≤ ‖C‖+‖P‖
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro j
  have hE : (A.comp (stripFibreJetField B z)-(B z).comp A₀) j = C j.1 + P j.2.2 := by
    simp only [sub_apply,ContinuousLinearMap.comp_apply,hA,hA₀,stripFibreJetField_apply,
      C,P,Ds,Dt,add_apply,map_add]
    abel
  rw [hE]
  calc
    _ ≤ ‖C j.1‖+‖P j.2.2‖ := norm_add_le _ _
    _ ≤ ‖C‖*‖j‖+‖P‖*‖j‖ :=
      add_le_add ((C.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le _) (norm_nonneg _)))
        ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_snd_le j.2).trans (norm_snd_le j)) (norm_nonneg _)))
    _ = _ := (add_mul _ _ _).symm

/-- Exact pointwise algebra of the common scalar value-slot correction.
The difference of logarithmic derivatives is the only extra term. -/
theorem scalar_corrected_splice_symbol
    (G J H : Endo) (a b : ℝ) :
    (G-a • ContinuousLinearMap.id ℝ V).comp H -
      H.comp (J-b • ContinuousLinearMap.id ℝ V) =
    G.comp H-H.comp J+(b-a) • H := by
  simp only [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub,ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul,ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id,sub_smul]
  abel

end JainFirst.Native.StripAnalysis
