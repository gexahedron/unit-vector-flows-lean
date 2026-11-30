module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonConfiguration
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonRayFamilySmooth
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonDiscs
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighDiscs
import all JainFirst.PaperFaithful.Pearl2.MiddleUnarySourcePhase
import all JainFirst.PaperFaithful.Pearl2.RoundMinimumMarkedVariation

/-! Exhaustion of the expected-one top disc data and recovery of the actual source parameter. -/

public noncomputable section

open Bundle Filter Function Set TauCeti
open JainFirst.Floer
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryStrings HighUnary MiddleUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private theorem class_support (a : MarkedOrbit) (hμ : trineRelativeMaslov a.relClass = 2) :
    ∃ i, a.relClass = trineDiagonalBasis i := by
  obtain ⟨i, hi⟩ := triangle_product_maslovTwo_support a.representative.map
    (a.representative.class_eq.symm ▸ hμ)
  exact ⟨i, a.representative.class_eq.symm.trans hi⟩

/-- Every unbroken top-to-top expected-one positive string contains
exactly one nonconstant disc and has one of the three diagonal classes.
The argument applies to any exterior edge equation. -/
theorem topCommonExpectedOne_components (n : ℕ) (disc : Fin (n + 1) → MarkedOrbit)
    (h : (3 : ℤ) + trineRelativeMaslov (∑ j, (disc j).relClass) - 3 - 1 = 1) :
    n = 0 ∧ ∃ i, (∑ j, (disc j).relClass) = trineDiagonalBasis i := by
  rw [map_sum] at h
  have hμ : (∑ j, trineRelativeMaslov (disc j).relClass) = 2 := by linarith only [h]
  have hle : (∑ _ : Fin (n + 1), (2 : ℤ)) ≤ ∑ j, trineRelativeMaslov (disc j).relClass :=
    Finset.sum_le_sum fun j _ ↦ (disc j).two_le_maslov
  rw [hμ] at hle
  have hle' : ((n + 1 : ℕ) : ℤ) * 2 ≤ 2 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hle
  obtain rfl : n = 0 := by omega
  rw [Fin.sum_univ_one] at hμ ⊢
  exact ⟨rfl, class_support (disc 0) hμ⟩

/-- The stabilized source coordinate is read from the actual marked
quotient independently of any choice of representative. -/
def topCommonDomainPhase (i : Fin 3)
    (d : DiscModuli (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i)) : ℝ :=
  let w := triangleTwoMarkedFibreEquiv i (DiscModuli.eval 0 d) ⟨d, rfl⟩
  (w.val : ℂ).im / (1 - (w.val : ℂ).re)

theorem topCommonDomainPhase_spec (i : Fin 3)
    (d : DiscModuli (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i)) :
    triangleTwoMarkedFibreEquiv i (DiscModuli.eval 0 d) ⟨d, rfl⟩ =
      topCommonSecondMark (topCommonDomainPhase i d) := by
  let w := triangleTwoMarkedFibreEquiv i (DiscModuli.eval 0 d) ⟨d, rfl⟩
  obtain ⟨r, hr⟩ := sourcePhase_exhaustive w.val (RoundUnary.phase_not_one w)
  have hread : topCommonDomainPhase i d = r := by
    change (w.val : ℂ).im / (1 - (w.val : ℂ).re) = r
    rw [← hr, phase_parameter_recover]
  rw [hread]
  exact Subtype.ext hr.symm

theorem topCommonConfiguration_domainPhase {i : Fin 3} (u : TopCommonConfiguration i) :
    topCommonDomainPhase i u.disc = u.phase := by
  have h := (topCommonDomainPhase_spec i u.disc).symm.trans u.markedDomain
  exact phaseMark_injective h

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "𝕋" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝕀
local notation "𝕌" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝕋

/-- Dependence on the stabilized source coordinate and on the physical
edge time is smooth for the actual equation used in the carrier. -/
theorem topCommonDomainRayField_smooth (i : Fin 3) :
    ContMDiff 𝕌 (ModelWithCorners.tangent 𝕀) ∞
      (fun p : ℝ × (ℝ × TrineLevel) ↦
        (⟨p.2.2, topCommonRayField (topCommonPhaseCut i p.2.1) p.1 p.2.2⟩ :
          TangentBundle 𝕀 TrineLevel)) := by
  let g (p : ℝ × (ℝ × TrineLevel)) := (p.1, topCommonPhaseCut i p.2.1, p.2.2)
  have hg : ContMDiff 𝕌 𝕌 ∞ g := contMDiff_fst.prodMk
    (((topCommonPhaseCut_smooth i).contMDiff.comp (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd))
  exact topCommonRayField_joint_smooth.comp hg

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
