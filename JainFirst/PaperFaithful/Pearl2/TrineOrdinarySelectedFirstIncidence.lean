module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryFirstStrings
public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryProductFirstUnary
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinaryProductFirstUnary

/-! Classwise agreement of the selected ordinary unary family with the
actual marked boundary sweep at that same model's moving minimum. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Filter Projectivization TauCeti
open JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryUnary

open MorseCarriers OrdinaryFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "P" => ℙ ℝ (Fin 4 → ℝ)

/-- The first-incidence identity on the actual ordinary unary map family,
using its own Morse data and the actual classwise sweep through its own minimum. -/
theorem ordinaryUnary_eventually_firstIncidence (e : ℝ → ProjectiveDiffeomorph)
    (he : ContMDiff ((𝓘(ℝ)).prod Iₜ) Iₜ ∞ (fun a : ℝ × P ↦ e a.1 a.2))
    (he₀ : ∀ p, e 0 p = p)
    (hmin : ContMDiff 𝓘(ℝ) Iₜ ∞ (fun t ↦ shearedMinimum (e t))) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ B,
      (Nat.card (FirstClassFibre triangleProductStructure (shearedModel (e t)) B) : ZMod 2) =
        (TopCat.of TrineLevel).singularKronecker (ZMod 2) 1 Pearl.triangleDegreeOne
          (triangleClasswiseSecondEvaluationCycle (shearedMinimum (e t)) B) := by
  filter_upwards [productRigidFirstIncidence_eventually_sweep e he he₀ hmin] with t ht B
  by_cases hB : trineRelativeMaslov B = 2
  · have hraw := Nat.card_congr
      (firstClassEquivRaw (shearedModel (e t)) triangleProductStructure_tames hB)
    have hrigid := Nat.card_congr (rigidProductEquiv (e t) B hB)
    exact (congrArg (fun n : ℕ ↦ (n : ZMod 2)) (hraw.trans hrigid.symm)).trans (ht B)
  · let hfirst := firstClass_isEmpty_of_ne_maslovTwo (J := triangleProductStructure)
      (shearedModel (e t)) hB
    let hrigid : IsEmpty (RigidProductClassFibre (e t) B) := ⟨fun u ↦ hB u.property⟩
    have hc := Nat.card_congr (@Equiv.equivOfIsEmpty _ _ hfirst hrigid)
    rw [hc]
    exact ht B

private def unshearModel (d : ProjectiveDiffeomorph) : ProjectiveDiffeomorph :=
  (Incidence.shearDiffeomorph.trans d).trans Incidence.shearDiffeomorph.symm

private theorem shear_unshear (d : ProjectiveDiffeomorph) : shearedModel (unshearModel d) = d := by
  ext p
  change Incidence.shearDiffeomorph
    (Incidence.shearDiffeomorph.symm (d (Incidence.shearDiffeomorph
      (Incidence.shearDiffeomorph.symm p)))) = d p
  rw [Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply]

/-- A genuine smooth projective path with smooth inverses carries the
first-incidence identity on its own ordinary Morse data. In particular
the smooth minimum is determined by that actual inverse path. -/
theorem ordinaryUnary_eventually_firstIncidence_of_shearedPath (d : ℝ → ProjectiveDiffeomorph)
    (hd : ContMDiff ((𝓘(ℝ)).prod Iₜ) Iₜ ∞ (fun a : ℝ × P ↦ d a.1 a.2))
    (hds : ContMDiff ((𝓘(ℝ)).prod Iₜ) Iₜ ∞ (fun a : ℝ × P ↦ (d a.1).symm a.2))
    (hd₀ : ∀ p, d 0 p = p) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ B,
      (Nat.card (FirstClassFibre triangleProductStructure (d t) B) : ZMod 2) =
        (TopCat.of TrineLevel).singularKronecker (ZMod 2) 1 Pearl.triangleDegreeOne
          (triangleClasswiseSecondEvaluationCycle (cupInputPoint (d t) 0) B) := by
  let e := fun t ↦ unshearModel (d t)
  have he : ContMDiff ((𝓘(ℝ)).prod Iₜ) Iₜ ∞ (fun a : ℝ × P ↦ e a.1 a.2) :=
    Incidence.shearDiffeomorph.symm.contMDiff.comp
      (hd.comp (contMDiff_fst.prodMk (Incidence.shearDiffeomorph.contMDiff.comp contMDiff_snd)))
  have he₀ (p : P) : e 0 p = p := by
    change Incidence.shearDiffeomorph.symm (d 0 (Incidence.shearDiffeomorph p)) = p
    rw [hd₀, Diffeomorph.symm_apply_apply]
  have hmin : ContMDiff 𝓘(ℝ) Iₜ ∞ (fun t ↦ cupInputPoint (d t) 0) :=
    trineShearCoordinates.symm.contMDiff.comp
      (hds.comp (contMDiff_id.prodMk (contMDiff_const (c := coordinateLine 0))))
  have hmine : ContMDiff 𝓘(ℝ) Iₜ ∞ (fun t ↦ shearedMinimum (e t)) := by
    simpa only [shearedMinimum, e, shear_unshear] using hmin
  simpa only [shearedMinimum, e, shear_unshear] using
    ordinaryUnary_eventually_firstIncidence e he he₀ hmine

end JainFirst.PaperFaithful.Pearl2.OrdinaryUnary
