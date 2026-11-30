module

public import JainFirst.PaperFaithful.Pearl2.MorseCarriers
public import JainFirst.PaperFaithful.Pearl2.Positivity
import all JainFirst.Floer.Disc
import all JainFirst.PaperFaithful.Pearl.FiniteCounts
import all JainFirst.PaperFaithful.Pearl2.RegularityMarked
import all JainFirst.PaperFaithful.Pearl2.ZeroClass
import all JainFirst.Floer.V4.Cards.PotentialVertexGeometry

/-!
# The Maslov-two one-disc trine differential fibre

For input index one and output index zero, a one-disc pearl consists of an actual
two-marked holomorphic disc and the two gradient half-trajectories of the same
sheared trine field. Both endpoints at the disc are at time zero. The quotient
acts by actual disc automorphisms and preserves the two trajectory maps.

The minimum forces the first evaluation. Complete-flow uniqueness identifies
the whole quotient with the existing two-marked incidence fibre and supplies
actual normalized representatives and component classes. The last theorem
isolates the unique nonconstant disc in an arbitrary first-entry component list.
-/

public noncomputable section

open Filter Function Projectivization Set TauCeti
open JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped BigOperators ContDiff LinearAlgebra.Projectivization Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryCarrier

open MorseCarriers Pearl

set_option backward.isDefEq.respectTransparency false

/-- The unstable set of the actual minimum is its singleton. -/
theorem unstableSet_minimum :
    trineShearMorseField_adapted.flow.unstableSet (trineShearMorsePoint 0) =
      {trineShearMorsePoint 0} := by
  apply trineShearMorseField_adapted.unstableSet_eq_singleton_of_lt
  intro p hp
  change rp3Function (trineShearCoordinates (trineShearMorsePoint 0)) <
    rp3Function (trineShearCoordinates p)
  rw [trineShearCoordinates_point]
  apply rp3_strict_minimum
  intro h
  exact hp (trineShearCoordinates.injective (h.trans (trineShearCoordinates_point 0).symm))

abbrev TwoMarkedDisc (B : IntegralTrineRelativeSecondHomology) :=
  MarkedDisc (L := triangle) triangleProductStructure 2 B

/-- Actual evaluation of a parametrized disc at one of its two distinct boundary marks. -/
@[expose] def markedEval {B : IntegralTrineRelativeSecondHomology} (u : TwoMarkedDisc B)
    (m : Fin 2) : TrineLevel :=
  u.map.val.eval (u.mark m)

/-- A parametrized one-disc pearl with the two literal gradient ends. -/
structure Raw (B : IntegralTrineRelativeSecondHomology) where
  disc : TwoMarkedDisc B
  output : BackwardEdge trineShearMorseField (markedEval disc 0) (trineShearMorsePoint 0)
  input : ForwardEdge trineShearMorseField (markedEval disc 1) (trineShearMorsePoint 1)

namespace Raw

variable {B : IntegralTrineRelativeSecondHomology}

/-- The backward ray forces the first disc mark to evaluate at the actual minimum. -/
theorem eval_first (u : Raw B) : markedEval u.disc 0 = Incidence.axialBasePoint := by
  have h : markedEval u.disc 0 ∈ trineShearMorseField_adapted.flow.unstableSet
      (trineShearMorsePoint 0) :=
    Flow.mem_unstableSet.2 (HalfTrajectory.flow_tendsto trineShearMorseField_adapted
      isPreconnected_Iic u.output (Iic_mem_atBot 0))
  rw [unstableSet_minimum] at h
  exact (mem_singleton_iff.mp h).trans trineShearMorsePoint_zero

/-- The output ray is constant at the minimum on its entire closed half-line. -/
theorem output_curve_eq_minimum (u : Raw B) (t : Iic (0 : ℝ)) :
    u.output.curve t = trineShearMorsePoint 0 := by
  have h := HalfTrajectory.eqOn_flow trineShearMorseField_adapted isPreconnected_Iic
    u.output t.property
  have he := u.eval_first.trans trineShearMorsePoint_zero.symm
  have hf := trineShearMorseField_adapted.flow_apply_of_mfderiv_eq_zero
    (trineShearMorsePoint_critical 0) t.val
  simpa only [extendCurve_apply _ _ t.property, he, hf] using h

/-- The forward ray is a solution tending to the actual index-one critical point. -/
theorem eval_second_stable (u : Raw B) :
    markedEval u.disc 1 ∈ trineShearMorseField_adapted.flow.stableSet (trineShearMorsePoint 1) :=
  Flow.mem_stableSet.2 (HalfTrajectory.flow_tendsto trineShearMorseField_adapted
    isPreconnected_Ici u.input (Ici_mem_atTop 0))

/-- The two complete flows give the actual outer rays for a two-marked disc with
the specified endpoint incidences. -/
def attach (u : TwoMarkedDisc B) (h0 : markedEval u 0 = Incidence.axialBasePoint)
    (h1 : markedEval u 1 ∈ trineShearMorseField_adapted.flow.stableSet
      (trineShearMorsePoint 1)) : Raw B where
  disc := u
  output := HalfTrajectory.ofFlow trineShearMorseField_adapted (Iic_mem_atBot 0)
    (Flow.mem_unstableSet.1 (by
      rw [unstableSet_minimum, mem_singleton_iff, h0, trineShearMorsePoint_zero]))
  input := HalfTrajectory.ofFlow trineShearMorseField_adapted (Ici_mem_atTop 0)
    (Flow.mem_stableSet.1 h1)

/-- Source automorphisms act on the actual marked disc. The rays are determined by
their evaluated marks, so this pullback also preserves the entire ray maps. -/
@[expose] def reparametrization (B : IntegralTrineRelativeSecondHomology) : Setoid (Raw B) :=
  (MarkedDisc.reparametrization (L := triangle) triangleProductStructure 2 B).comap Raw.disc

private theorem eval_eq_of_reparametrized {a b : TwoMarkedDisc B}
    (h : a.Reparametrized b) (m : Fin 2) : markedEval a m = markedEval b m := by
  obtain ⟨f, hf, hm⟩ := h
  apply Subtype.ext
  exact (hf (Metric.sphere_subset_closedBall (a.mark m).property)).trans
    (congrArg b.map.val (hm m))

private theorem ray_curve_eq_of_node_eq {s : Set ℝ} {h0 : 0 ∈ s} {endFilter : Filter ℝ}
    {p q l : TrineLevel} (heq : p = q) (hs : IsPreconnected s)
    (a : HalfTrajectory trineShearMorseField s h0 endFilter p l)
    (b : HalfTrajectory trineShearMorseField s h0 endFilter q l) : a.curve = b.curve := by
  subst q
  exact congrArg HalfTrajectory.curve
    (HalfTrajectory.eq_of_same_node trineShearMorseField_adapted hs a b)

/-- The quotient identifies exactly an allowed disc automorphism and equality of both
raw half-line maps. The endpoints pinned to the marks fix their origins. -/
theorem reparametrization_iff (u v : Raw B) :
    reparametrization B u v ↔ u.disc.Reparametrized v.disc ∧
      u.output.curve = v.output.curve ∧ u.input.curve = v.input.curve := by
  change u.disc.Reparametrized v.disc ↔ _
  refine ⟨fun h ↦ ⟨h, ?_, ?_⟩, And.left⟩
  · exact ray_curve_eq_of_node_eq (eval_eq_of_reparametrized h 0) isPreconnected_Iic
      u.output v.output
  · exact ray_curve_eq_of_node_eq (eval_eq_of_reparametrized h 1) isPreconnected_Ici
      u.input v.input

/-- All Maslov-two raw one-disc pearls belong to exactly one diagonal class. -/
theorem maslovTwo_basis (u : Raw B) (hμ : trineRelativeMaslov B = 2) :
    ∃! i : Fin 3, B = trineDiagonalBasis i := by
  obtain ⟨i, hi⟩ := triangle_product_maslovTwo_support u.disc.map (u.disc.class_eq.symm ▸ hμ)
  have hBi := u.disc.class_eq.symm.trans hi
  exact ⟨i, hBi, fun j hj ↦ trineDiagonalBasis.injective (hj.symm.trans hBi)⟩

end Raw

/-- The whole one-disc configuration quotient for a fixed integral class. -/
abbrev ClassFibre (B : IntegralTrineRelativeSecondHomology) := Quotient (Raw.reparametrization B)

private def forgetRaw (i : Fin 3) (u : Raw (trineDiagonalBasis i)) :
    Incidence.TwoMarkedIncidenceFibre i :=
  ⟨⟨Quotient.mk _ u.disc, u.eval_first⟩,
    (trineShearMorse_stableOne_iff (markedEval u.disc 1)).1 u.eval_second_stable⟩

/-- Forget the two derivative-constrained half-lines and retain their actual marked incidence. -/
def classToIncidence (i : Fin 3) : ClassFibre (trineDiagonalBasis i) →
    Incidence.TwoMarkedIncidenceFibre i :=
  Quotient.lift (forgetRaw i) (by
    intro u v h
    apply Subtype.ext
    apply Subtype.ext
    exact Quotient.sound (show u.disc.Reparametrized v.disc from h))

private theorem classToIncidence_injective (i : Fin 3) : Injective (classToIncidence i) := by
  intro u v
  refine Quotient.inductionOn₂ u v ?_
  intro a b h
  apply Quotient.sound
  change a.disc.Reparametrized b.disc
  exact Quotient.exact (congrArg (fun q : Incidence.TwoMarkedIncidenceFibre i ↦ q.val.val) h)

private theorem normalizedOrbit_eq (i : Fin 3) (q : Incidence.TwoMarkedIncidenceFibre i) :
    triangleTwoMarkedOrbit i Incidence.axialBasePoint
      (triangleTwoMarkedFibreEquiv i Incidence.axialBasePoint q.val) = q.val := by
  apply (triangleTwoMarkedFibreEquiv i Incidence.axialBasePoint).injective
  exact triangleTwoMarkedFibreEquiv_orbit i Incidence.axialBasePoint _

/-- The chosen actual normalized disc for an incidence point with both complete-flow rays. -/
def fromIncidenceRaw (i : Fin 3) (q : Incidence.TwoMarkedIncidenceFibre i) :
    Raw (trineDiagonalBasis i) := by
  let m := triangleTwoMarkedFibreEquiv i Incidence.axialBasePoint q.val
  let u := triangleTwoMarkedDisc i Incidence.axialBasePoint m
  have h0 : markedEval u 0 = Incidence.axialBasePoint := (triangleTwoMarkedOrbit i _ m).property
  have h1 : Incidence.ShearStableOne (projectiveTrineDiffeomorph.symm (markedEval u 1)) := by
    change Incidence.ShearStableOne (projectiveTrineHomeomorph.symm
      (DiscModuli.eval 1 (triangleTwoMarkedOrbit i Incidence.axialBasePoint m).val))
    rw [normalizedOrbit_eq i q]
    exact q.property
  exact Raw.attach u h0 ((trineShearMorse_stableOne_iff (markedEval u 1)).2 h1)

/-- Each normalized source representative has the two ordered antipodal marks. -/
theorem fromIncidenceRaw_marks (i : Fin 3) (q : Incidence.TwoMarkedIncidenceFibre i) :
    ((fromIncidenceRaw i q).disc.mark 0).val = 1 ∧
      ((fromIncidenceRaw i q).disc.mark 1).val = -1 := by
  refine ⟨rfl, ?_⟩
  let m := triangleTwoMarkedFibreEquiv i Incidence.axialBasePoint q.val
  have hq := q.property
  rw [Incidence.triangleTwoMarked_secondEvaluation_eq_axial] at hq
  have hm := (Incidence.axialBoundary_mem_shearStableOne_iff i m.val).1 hq
  change (m.val : ℂ) = -1
  exact congrArg (fun w : Circle ↦ (w : ℂ)) hm

/-- The inverse reconstructs both outer rays and the normalized actual disc orbit. -/
def classEquivIncidence (i : Fin 3) :
    ClassFibre (trineDiagonalBasis i) ≃ Incidence.TwoMarkedIncidenceFibre i := by
  let inv (q : Incidence.TwoMarkedIncidenceFibre i) : ClassFibre (trineDiagonalBasis i) :=
    Quotient.mk _ (fromIncidenceRaw i q)
  have hr (q : Incidence.TwoMarkedIncidenceFibre i) :
      classToIncidence i (inv q) = q := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg Subtype.val (normalizedOrbit_eq i q)
  exact ⟨classToIncidence i, inv, fun u ↦ classToIncidence_injective i (hr (classToIncidence i u)), hr⟩

/-- The actual one-disc carrier indexed by the three geometric diagonal classes. -/
abbrev Fibre := Σ i : Fin 3, ClassFibre (trineDiagonalBasis i)

/-- The class-preserving carrier equivalence used for the first unary incidence. -/
def equivIncidence : Fibre ≃ Σ i : Fin 3, Incidence.TwoMarkedIncidenceFibre i :=
  Equiv.sigmaCongrRight classEquivIncidence

/-- The whole quotient of all exact Maslov-two one-disc configurations, with unrestricted
integral labels before applying the disc classification. -/
abbrev AllMaslovTwoFibre := Σ B : {B : IntegralTrineRelativeSecondHomology // trineRelativeMaslov B = 2},
  ClassFibre B.val

private def includeDiagonal (u : Fibre) : AllMaslovTwoFibre :=
  ⟨⟨trineDiagonalBasis u.1, trineRelativeMaslov_diagonalBasis u.1⟩, u.2⟩

/-- Every actual Maslov-two one-disc configuration occurs in the diagonal-class carrier. -/
def allMaslovTwoEquiv : AllMaslovTwoFibre ≃ Fibre :=
  (Equiv.ofBijective includeDiagonal ⟨by
    intro a b h
    obtain ⟨he, hv⟩ := Sigma.ext_iff.1 h
    exact Sigma.ext (trineDiagonalBasis.injective (congrArg Subtype.val he)) hv,
    by
      rintro ⟨⟨B, hμ⟩, q⟩
      obtain ⟨u, rfl⟩ := Quotient.exists_rep q
      obtain ⟨i, hB, _⟩ := u.maslovTwo_basis hμ
      change B = trineDiagonalBasis i at hB
      subst B
      exact ⟨⟨i, Quotient.mk _ u⟩, rfl⟩⟩).symm

/-- The exhaustive comparison covers the unrestricted Maslov-two one-disc carrier. -/
def allMaslovTwoEquivIncidence : AllMaslovTwoFibre ≃ Σ i : Fin 3, Incidence.TwoMarkedIncidenceFibre i :=
  allMaslovTwoEquiv.trans equivIncidence

theorem allMaslovTwoEquivIncidence_class (u : AllMaslovTwoFibre) :
    u.1.val = trineDiagonalBasis (allMaslovTwoEquivIncidence u).1 :=
  (congrArg (fun q : AllMaslovTwoFibre ↦ q.1.val) (allMaslovTwoEquiv.symm_apply_apply u)).symm

/-- The actual normalized representative of a carrier point. -/
def representative (u : Fibre) : Raw (trineDiagonalBasis u.1) :=
  fromIncidenceRaw u.1 (classToIncidence u.1 u.2)

theorem representative_quotient (u : Fibre) :
    Quotient.mk _ (representative u) = u.2 :=
  (classEquivIncidence u.1).left_inv u.2

/-- The component list retains the actual unique disc of a representative. -/
def discs (u : Fibre) : List TrineDisc := [(representative u).disc.map]

/-- The full class is read from the actual disc map. -/
def relClass (u : Fibre) : IntegralTrineRelativeSecondHomology :=
  (representative u).disc.map.val.relClass

theorem relClass_eq (u : Fibre) : relClass u = trineDiagonalBasis (equivIncidence u).1 :=
  (representative u).disc.class_eq

/-- The same fibre compared to the class-labelled one-marked evaluation count. -/
def equivEvaluation : Fibre ≃ Pearl.TriangleEvaluationFibre Incidence.axialBasePoint :=
  equivIncidence.trans Incidence.twoMarkedIncidenceEquivEvaluationFibre

theorem relClass_eq_evaluation (u : Fibre) :
    relClass u = Pearl.triangleEvaluationClass Incidence.axialBasePoint (equivEvaluation u) :=
  (relClass_eq u).trans (Incidence.twoMarkedIncidenceEquivEvaluationFibre_class (equivIncidence u)).symm

theorem discClassAccounting (u : Fibre) :
    relClass u = ∑ i : Fin (discs u).length, ((discs u).get i).val.relClass := by
  simp [relClass, discs]

theorem disc_nonconstant (u : Fibre) : (representative u).disc.map.val.Nonconstant := by
  by_contra hc
  have hm := (triangleDisc_maslov_nonneg_and_zero_iff_constant triangleProductStructure_tames
    (representative u).disc.map).2.mpr hc
  rw [(representative u).disc.class_eq, trineRelativeMaslov_diagonalBasis] at hm
  norm_num at hm

/-- The actual one-disc carrier has one configuration in each of the three integral classes. -/
theorem card_classFibre (i : Fin 3) : Nat.card (ClassFibre (trineDiagonalBasis i)) = 1 :=
  (Nat.card_congr (classEquivIncidence i)).trans (Incidence.card_twoMarkedIncidenceFibre i)

theorem card_fibre : Nat.card Fibre = 3 := by
  let (i : Fin 3) := Incidence.twoMarkedIncidenceFibreUnique i
  simpa using Nat.card_congr
    (equivIncidence.trans (Equiv.sigmaUnique (Fin 3) fun i ↦ Incidence.TwoMarkedIncidenceFibre i))

/-- In any full first-entry family with actual disc components, the index equation and class
accounting locate its unique nonconstant Maslov-two disc and its exact integral class. -/
theorem firstEntry_unique_nonconstant
    (D : OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology)
    (components : ∀ n x z, D.moduli n x z → List TrineDisc)
    (hclass : OperationFamily.DiscClassAccounting D components)
    (hindex : D.RigidIndex FloerCountData.trinePearlDegree trineRelativeMaslov.hom.toAddMonoidHom)
    (u : D.moduli 1 ![1] 0) :
    ∃ (i : Fin (components 1 ![1] 0 u).length) (j : Fin 3),
      ((components 1 ![1] 0 u).get i).val.Nonconstant ∧
      ((components 1 ![1] 0 u).get i).val.relClass = trineDiagonalBasis j ∧
      (∀ k, k ≠ i → ¬ ((components 1 ![1] 0 u).get k).val.Nonconstant) ∧
      D.relClass 1 ![1] 0 u = trineDiagonalBasis j := by
  have hd := (hindex 1 ![1] 0 u).2.1
  have hμ : trineRelativeMaslov (D.relClass 1 ![1] 0 u) = 2 := by
    simpa [FloerCountData.trinePearlDegree] using hd
  let cs := components 1 ![1] 0 u
  have hsum := hclass 1 ![1] 0 u
  have hμ' : trineRelativeMaslov (∑ k : Fin cs.length, (cs.get k).val.relClass) = 2 := by
    rw [← hsum]
    exact hμ
  obtain ⟨i, j, hnc, hi, hrest⟩ := triangleDiscFamily_maslovTwo_unique_nonconstant
    (fun k : Fin cs.length ↦ cs.get k) hμ'
  refine ⟨i, j, hnc, hi, hrest, hsum.trans ?_⟩
  calc
    (∑ k : Fin cs.length, (cs.get k).val.relClass) = (cs.get i).val.relClass := by
      apply Finset.sum_eq_single i
      · intro k _ hki
        exact Floer.V4.disc_relClass_eq_zero_of_not_nonconstant _ (hrest k hki)
      · simp
    _ = trineDiagonalBasis j := hi

/-- Filtering the actual component list of any indexed first-entry configuration
retains exactly the one nonconstant map and its diagonal class. -/
theorem firstEntry_nonconstantDiscs_eq_singleton
    (D : OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology)
    (components : ∀ n x z, D.moduli n x z → List TrineDisc)
    (hclass : OperationFamily.DiscClassAccounting D components)
    (hindex : D.RigidIndex FloerCountData.trinePearlDegree trineRelativeMaslov.hom.toAddMonoidHom)
    (u : D.moduli 1 ![1] 0) :
    ∃ (j : Fin 3) (v : TrineDisc),
      nonconstantTriangleDiscs (components 1 ![1] 0 u) = [v] ∧ v.val.Nonconstant ∧
      v.val.relClass = trineDiagonalBasis j ∧ D.relClass 1 ![1] 0 u = trineDiagonalBasis j := by
  let retained n x z c := nonconstantTriangleDiscs (components n x z c)
  let cs := retained 1 ![1] 0 u
  have haccount := OperationFamily.discClassAccounting_nonconstantDiscs D components hclass
  obtain ⟨i, j, hnc, hrel, hrest, htotal⟩ :=
    firstEntry_unique_nonconstant D retained haccount hindex u
  have heq (k : Fin cs.length) : k = i := by
    by_contra hne
    have hk : cs.get k ∈ cs := List.get_mem cs k
    exact hrest k hne (nonconstantTriangleDiscs_nonconstant _ _ hk)
  have hsub : Subsingleton (Fin cs.length) := ⟨fun a b ↦ (heq a).trans (heq b).symm⟩
  have hlen : cs.length = 1 := by
    have hupper : cs.length ≤ 1 := Fin.subsingleton_iff_le_one.mp hsub
    have hi : i.val < cs.length := i.isLt
    exact Nat.le_antisymm hupper (Nat.succ_le_of_lt (i.val.zero_le.trans_lt hi))
  obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp hlen
  have hget : cs.get i = v := by
    apply List.mem_singleton.mp
    rw [← hv]
    exact List.get_mem cs i
  refine ⟨j, v, hv, ?_, ?_, htotal⟩
  · exact hget ▸ hnc
  · exact hget ▸ hrel

end JainFirst.PaperFaithful.Pearl2.FirstUnaryCarrier
