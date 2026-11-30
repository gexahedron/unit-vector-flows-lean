module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighMixedParameters
public import JainFirst.PaperFaithful.Pearl2.MaslovFourHighEndpointFrame
public import JainFirst.PaperFaithful.Pearl2.MaslovFourRoundOverlap
public import JainFirst.PaperFaithful.Pearl2.MaslovFourModelContacts
public import JainFirst.PaperFaithful.Pearl2.MaslovFourRepeatedDiagonalExclusion
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighMixedParameters
import all JainFirst.PaperFaithful.Pearl2.MaslovFourNormalizedMarked
import all JainFirst.PaperFaithful.Pearl2.MaslovFourHighEndpointFrame
import all JainFirst.PaperFaithful.Pearl2.MaslovFourMarkedRigidity
import all JainFirst.PaperFaithful.Pearl2.MaslovFourTwoContactLifts
import all JainFirst.PaperFaithful.Pearl2.MaslovFourTwoContactDisc
import all JainFirst.PaperFaithful.Pearl2.MaslovFourPhaseOverlap
import all JainFirst.J0ActionFields
import all JainFirst.J0MarkedSourceSlice
import all JainFirst.TrineHolomorphicDisc

/-! No actual one-disc high unary configuration can have two distinct diagonal labels. -/

public noncomputable section

open Complex Function Matrix Metric Set TauCeti WithLp
open JainFirst.Floer
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "p₃" => trineShearMorsePoint (3 : Fin 4)

private def factor (a : RiemannTrineProduct) (k : Fin 3) : OnePoint ℂ := ![a.1, a.2.1, a.2.2] k

private theorem factor_sphereCoords (a : RiemannTrineProduct) (p : TrineLevel)
    (he : riemannTrineToRound a = p.val) (k : Fin 3) :
    OnePoint.sphereCoords (factor a k) = trineRoundFactor p k := by
  fin_cases k
  · have h := congrArg Prod.fst he
    change OnePoint.homeomorphSphere a.1 = p.val.1 at h
    change OnePoint.sphereCoords a.1 = ofLp (p.val.1 : Vec3)
    rw [← h, OnePoint.coe_homeomorphSphere, ofLp_toLp]
  · have h := congrArg (fun t : TrineProduct ↦ t.2.1) he
    change OnePoint.homeomorphSphere a.2.1 = p.val.2.1 at h
    change OnePoint.sphereCoords a.2.1 = ofLp (p.val.2.1 : Vec3)
    rw [← h, OnePoint.coe_homeomorphSphere, ofLp_toLp]
  · have h := congrArg (fun t : TrineProduct ↦ t.2.2) he
    change OnePoint.homeomorphSphere a.2.2 = p.val.2.2 at h
    change OnePoint.sphereCoords a.2.2 = ofLp (p.val.2.2 : Vec3)
    rw [← h, OnePoint.coe_homeomorphSphere, ofLp_toLp]

private theorem normalized_eval {i j : Fin 3} (hij : i ≠ j)
    (q : HighMarkedIncidence (MixedLabel i j)) (k : Fin 2) :
    (highMixedNormalizedRepresentative hij q).map.val.eval
      ((highMixedNormalizedRepresentative hij q).mark k) = DiscModuli.eval k q.val := by
  change DiscModuli.eval k (Quotient.mk _ (highMixedNormalizedRepresentative hij q)) = _
  rw [highMixedNormalizedRepresentative_quotient]

private theorem factored_model_of_normalized (u : TrineHolomorphicDisc) (a : MixedContactData)
    (h : trineMomentCoordinates (riemannTrineToRound a.base) = 0)
    (hclass : u.relClass = MixedLabel a.first a.second)
    (hu₀ : u 1 = a.base) (hfirst : u.diagonalPoints a.first = {0})
    (hsecond : u.diagonalPoints a.second = {(a.root : ℂ)}) :
    EqOn u (a.trineDisc h) (closedBall (0 : ℂ) 1) := by
  obtain ⟨b, c, -, hb, hc, hbm, hcm, hother⟩ := u.distinct_diagonalContacts a.distinct hclass
  have hb0 : b = 0 := by
    have hb' : b ∈ u.diagonalPoints a.first := hb.symm ▸ mem_singleton b
    rwa [hfirst, mem_singleton_iff] at hb'
  have hc0 : c = (a.root : ℂ) := by
    have hc' : c ∈ u.diagonalPoints a.second := hc.symm ▸ mem_singleton c
    rwa [hsecond, mem_singleton_iff] at hc'
  subst b
  subst c
  have hμ : trineRelativeMaslov u.relClass = 4 := by
    rw [hclass, map_add, trineRelativeMaslov_diagonalBasis, trineRelativeMaslov_diagonalBasis]
    norm_num
  have hpoints : ∀ i, (a.trineDisc h).diagonalPoints i = u.diagonalPoints i := by
    intro i
    by_cases hi : i = a.first
    · subst i
      exact (a.trineDisc_firstContact h).trans hfirst.symm
    by_cases hj : i = a.second
    · subst i
      exact (a.trineDisc_secondContact h).trans hsecond.symm
    rw [a.trineDisc_otherContacts h i hi hj, hother i hi hj]
  have horder : ∀ i z, z ∈ u.diagonalPoints i →
      (a.trineDisc h).diagonalMultiplicity i z = u.diagonalMultiplicity i z := by
    intro i z hz
    by_cases hi : i = a.first
    · subst i
      rw [hfirst, mem_singleton_iff] at hz
      subst z
      exact (a.trineDisc_firstContact_simple h).trans hbm.symm
    by_cases hj : i = a.second
    · subst i
      rw [hsecond, mem_singleton_iff] at hz
      subst z
      exact (a.trineDisc_secondContact_simple h).trans hcm.symm
    rw [hother i hi hj] at hz
    exact hz.elim
  have he : u 1 = a.trineDisc h 1 := hu₀.trans (a.trineDisc_one h).symm
  exact u.eqOn_of_matching_divisor_and_boundary_value (a.trineDisc h) hpoints horder
    (fun i j _ hij hz ↦ u.maslovFour_collision_not_triple hμ hij hz) 1 he

/-- Centering at either labelled root is an admissible gauge. For a nonzero
centred label the physical trine endpoint violates strict Hermitian overlap. -/
theorem highMarkedIncidence_mixed_empty_of_first_ne_zero {i j : Fin 3} (hij : i ≠ j) (hi : i ≠ 0) :
    IsEmpty (HighMarkedIncidence (MixedLabel i j)) := by
  refine ⟨fun q ↦ ?_⟩
  let u := highMixedNormalizedRepresentative hij q
  have hu := highMixedNormalizedRepresentative_normalized hij q
  let r := (highMixedIncidenceEmbedding hij q).1
  let p := riemannTrineToRound.symm (p₀).val
  have hp : riemannTrineToRound p = (p₀).val := riemannTrineToRound.apply_symm_apply _
  choose v hvn hvp using fun k : Fin 3 ↦ exists_unit_homogeneous_lift (factor p k)
  have hv0 (k : Fin 3) : v k ≠ 0 := by
    intro he
    have hn := hvn k
    simp [he, trineHomogeneousNormSq] at hn
  have hcoord (k : Fin 3) : OnePoint.sphereCoords (sphereOfHomogeneous (v k)) = trineRoundFactor p₀ k :=
    (congrArg OnePoint.sphereCoords (hvp k)).trans (factor_sphereCoords p p₀ hp k)
  have hwedge (k l : Fin 3) (h : k ≠ l) : trineWedge (v k) (v l) ≠ 0 := by
    intro he
    have he' := (sphereOfHomogeneous_eq_iff (hv0 k) (hv0 l)).2 he
    have hn : trineRoundFactor p₀ k = trineRoundFactor p₀ l :=
      (hcoord k).symm.trans ((congrArg OnePoint.sphereCoords he').trans (hcoord l))
    have hp' := minimum_round_factor_pairing k l h
    rw [← hn, ← hcoord, OnePoint.dotProduct_sphereCoords_self] at hp'
    norm_num at hp'
  let a : MixedContactData := ⟨v, hv0, hwedge, i, j, hij, r.val, r.property⟩
  have hab : a.base = p := Prod.ext (hvp 0) (Prod.ext (hvp 1) (hvp 2))
  have hb : trineMomentCoordinates (riemannTrineToRound a.base) = 0 := by
    rw [hab, hp]
    exact (p₀).property
  obtain ⟨f, hf, hfc⟩ := complexRepresentativeAndClass u.map
  have hclass : f.relClass = MixedLabel a.first a.second := hfc.trans u.class_eq
  have hfirst : f.diagonalPoints a.first = {0} :=
    (triangleDiagonalPoints_eq_complex u.map f hf i).symm.trans hu.2
  have hsecond : f.diagonalPoints a.second = {(a.root : ℂ)} :=
    (triangleDiagonalPoints_eq_complex u.map f hf j).symm.trans
      (highMixedIncidenceEmbedding_contact hij q)
  have hf1 : f 1 = a.base := by
    apply riemannTrineToRound.injective
    rw [hab, hp]
    have h := congrArg Subtype.val ((normalized_eval hij q 0).trans q.property.1)
    change u.map.val (u.mark 0) = (p₀).val at h
    rw [hu.1] at h
    exact (hf (by simp : (1 : ℂ) ∈ closedDisc)).trans h
  have hEq := factored_model_of_normalized f a hb hclass hf1 hfirst hsecond
  let w : Circle := ⟨u.mark 1, (u.mark 1).property⟩
  have hw := sphere_subset_closedBall w.property
  have hroot : (w : ℂ) ≠ (a.root : ℂ) := by
    intro he
    exact a.root.norm_lt_one.ne (he ▸ w.norm_coe)
  have heval := congrArg Subtype.val ((normalized_eval hij q 1).trans q.property.2)
  have hround : riemannTrineToRound (a.trineDisc hb w) = (p₃).val := by
    rw [← hEq hw]
    exact (hf hw).trans heval
  have htarget : OnePoint.sphereCoords (sphereOfHomogeneous (a.matrix w *ᵥ v i)) =
      trineRoundFactor p₃ i := by
    rw [← a.sphereOfHomogeneous_lift_eq_matrix hw w.coe_ne_zero hroot i]
    have he := factor_sphereCoords (a.trineDisc hb w) p₃ hround i
    change OnePoint.sphereCoords ((a.trineDisc hb).sphereFactor i w) = _ at he
    rwa [a.trineDisc_factor] at he
  have hpair : normSq (star (v i) ⬝ᵥ v j) = 1 / 4 := by
    rw [normSq_pairing_eq_round_dot _ _ (hvn i) (hvn j), hcoord, hcoord,
      minimum_round_factor_pairing i j hij]
    norm_num
  have hlow : 1 / 2 < ‖star (v i) ⬝ᵥ (a.matrix w *ᵥ v i)‖ :=
    trineTwoPhase_pairing_gt_half (hvn i) (hvn j) hpair a.root.norm_lt_one
      (a.phase_norm_boundary w) w.norm_coe
  have hm : trineHomogeneousNormSq (a.matrix w *ᵥ v i) = 1 :=
    (trineHomogeneousNormSq_unitary (a.matrix_mem_unitaryGroup w) _).trans (hvn i)
  have ht : normSq (star (v i) ⬝ᵥ (a.matrix w *ᵥ v i)) = 1 / 8 := by
    rw [normSq_pairing_eq_round_dot _ _ (hvn i) hm, hcoord, htarget,
      minimum_top_round_factor_pairing i, ite_eq_right hi]
    norm_num
  rw [normSq_eq_norm_sq] at ht
  let x := ‖star (v i) ⬝ᵥ (a.matrix w *ᵥ v i)‖
  have hpos : 0 < (x - 1 / 2) * (x + 1 / 2) := mul_pos (sub_pos.2 hlow)
    (add_pos_of_nonneg_of_pos (norm_nonneg _) (by norm_num : (0 : ℝ) < 1 / 2))
  change x ^ 2 = 1 / 8 at ht
  nlinarith only [ht, hpos]

theorem highMarkedIncidence_mixed_empty {i j : Fin 3} (hij : i ≠ j) :
    IsEmpty (HighMarkedIncidence (MixedLabel i j)) := by
  by_cases hi : i = 0
  · have hj : j ≠ 0 := fun h ↦ hij (hi.trans h.symm)
    have hc : MixedLabel i j = MixedLabel j i := add_comm _ _
    exact ⟨fun q ↦ (highMarkedIncidence_mixed_empty_of_first_ne_zero hij.symm hj).false (hc ▸ q)⟩
  · exact highMarkedIncidence_mixed_empty_of_first_ne_zero hij hi

/-- No high single-disc configuration survives in the selected actual unary family. -/
theorem highOneDisc_isEmpty : IsEmpty HighOneDisc := by
  refine ⟨fun a ↦ ?_⟩
  obtain ⟨i, j, hij, hB⟩ := highOneDisc_distinct_diagonal_support a
  exact (highMarkedIncidence_mixed_empty hij).false
    ((highOneDiscEquivMarkedIncidence (mixedLabel_maslov i j)).symm ⟨a, hB⟩)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary
