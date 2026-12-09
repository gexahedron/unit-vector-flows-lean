module

public import JainFirst.PaperFaithful.Pearl2.RegMorseIncidenceFrames
public import JainFirst.PaperFaithful.Pearl2.RegularityMarked
public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveCells
public import JainFirst.Floer.V5.Cards.Morse3Transport
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidenceFrames
import all JainFirst.PaperFaithful.Pearl2.RegularityRepresentative
import all JainFirst.PaperFaithful.Pearl2.RegularityMarked
import all JainFirst.J0TriangleRotations
import all JainFirst.J0MarkedSourceSlice
import all JainFirst.Floer.Triangle
import all JainFirst.Floer.Disc
import all JainFirst.Floer.V5.Cards.Morse3Projective
import all JainFirst.TrineRotatedDiscs
import all JainFirst.TrineHolomorphicDisc

/-!
# A fixed actual Morse shear and the three axial disc incidences

The canonical projective index-one stable cell misses all three actual axial
boundaries. A single fixed projective shear corrects that nongeneric choice.
The entire actual twice-marked quotient fibre through the identity-frame
minimum then has one incidence with the actual pulled-back stable cell in
each diagonal relative class. No native pearl quotient, coherent perturbation
or comparison to its counted configurations is inferred from this geometry.
-/

public noncomputable section

open Function Matrix Metric Projectivization Set TauCeti
open JainFirst.Floer
open JainFirst.Floer.V5.Morse3
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2

namespace Incidence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- CE01/LI02, construction-existence. One fixed real shear, independent
of the relative class and source mark, with its explicit inverse. -/
@[expose] def shear : (Fin 4 → ℝ) ≃ₗ[ℝ] Fin 4 → ℝ where
  toFun v := ![v 0, v 1 + v 2 + v 3, v 2, v 3]
  invFun v := ![v 0, v 1 - v 2 - v 3, v 2, v 3]
  left_inv v := by
    ext j
    fin_cases j <;> simp
    ring
  right_inv v := by
    ext j
    fin_cases j <;> simp
    ring
  map_add' v w := by
    ext j
    fin_cases j <;> simp
    ring
  map_smul' r v := by
    ext j
    fin_cases j <;> simp
    ring

/-- CE01/LI02, construction-existence. The actual smooth projective
coordinate change induced by the one fixed shear. -/
@[expose] def shearDiffeomorph :
    ℙ ℝ (Fin 4 → ℝ) ≃ₘ⟮𝓘(ℝ, Fin 3 → ℝ), 𝓘(ℝ, Fin 3 → ℝ)⟯ ℙ ℝ (Fin 4 → ℝ) :=
  mapDiffeomorph shear ∞

/-- CE03/LI02, adaptation. The same fixed shear preserves the canonical
minimum and the index-one critical point as actual projective points. -/
theorem shearDiffeomorph_coordinateLine (k : Fin 4) (hk : k ≤ 1) :
    shearDiffeomorph (coordinateLine k) = coordinateLine k := by
  have hv : shear (Pi.single k (1 : ℝ)) = Pi.single k 1 := by
    have h : k = 0 ∨ k = 1 := by omega
    rcases h with rfl | rfl <;> ext j <;> fin_cases j <;> simp [shear]
  simp only [shearDiffeomorph, coe_mapDiffeomorph, coordinateLine, map_mk]
  rw [mk_eq_mk_iff']
  refine ⟨1, ?_⟩
  rw [one_smul]
  change Pi.single k (1 : ℝ) = shear (Pi.single k 1)
  exact hv.symm

/-- CE01/LI02, construction-existence. The same actual symmetric Morse
field pulled back by the fixed smooth shear. -/
@[expose] def shearField (p : ℙ ℝ (Fin 4 → ℝ)) :
    TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p :=
  VectorField.mpullback 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
    shearDiffeomorph rp3SymmetricField p

/-- CE03/LI02, adaptation. The actual sheared field is adapted to its
literal pulled-back Morse function, for its pulled-back metric. -/
theorem shearField_adapted :
    IsAdaptedPseudoGradient (rp3Function ∘ shearDiffeomorph) shearField :=
  adapted_mpullback rp3SymmetricField_adapted shearDiffeomorph

/-- CE03/LI02, adaptation. Actual stable sets of the fixed pulled-back
field are the full inverse images of the constructed canonical stable sets. -/
theorem shearField_stable_iff (k : Fin 4) (p : ℙ ℝ (Fin 4 → ℝ)) :
    p ∈ shearField_adapted.flow.stableSet (shearDiffeomorph.symm (coordinateLine k)) ↔
      shearDiffeomorph p ∈ rp3SymmetricField_adapted.flow.stableSet (coordinateLine k) := by
  have h := preimage_stable shearField_adapted rp3SymmetricField_adapted
    shearDiffeomorph
    (shearDiffeomorph.mfderiv_apply_mpullback (by simp) rp3SymmetricField)
    (shearDiffeomorph.symm (coordinateLine k))
  rw [← h]
  simp only [mem_preimage, Diffeomorph.apply_symm_apply]

/-- CE03/LI02/AD03, adaptation. The actual index-one stable set of the
fixed sheared Morse field, before a native incidence identification. -/
@[expose] def ShearStableOne (p : ℙ ℝ (Fin 4 → ℝ)) : Prop :=
  p ∈ shearField_adapted.flow.stableSet (shearDiffeomorph.symm (coordinateLine 1))

/-- CE03/LI02, adaptation. The actual sheared stable set is exactly the
displayed open flag cell, with no assumed stable-cell theorem. -/
theorem shearStableOne_iff (p : ℙ ℝ (Fin 4 → ℝ)) :
    ShearStableOne p ↔
      shearDiffeomorph p ∈ affineOpen 1 ∧ shearDiffeomorph p ∉ affineOpen 0 := by
  rw [ShearStableOne, shearField_stable_iff, rp3SymmetricField_mem_stableSet_iff]
  constructor
  · rintro ⟨h₁, h₀⟩
    exact ⟨h₁, h₀ 0 (by decide)⟩
  · rintro ⟨h₁, h₀⟩
    refine ⟨h₁, fun b hb ↦ ?_⟩
    have : b = 0 := by omega
    simpa only [this] using h₀

/-- CE03/LI02, adaptation. The stable set criterion in actual homogeneous
coordinates is real coordinate zero and nonzero sum of imaginary coordinates. -/
theorem shearStableOne_mk_iff (v : Fin 4 → ℝ) (hv : v ≠ 0) :
    ShearStableOne (mk ℝ v hv) ↔ v 0 = 0 ∧ v 1 + v 2 + v 3 ≠ 0 := by
  simp [shearStableOne_iff, shearDiffeomorph, coe_mapDiffeomorph, map_mk,
    mk_mem_affineOpen_iff, shear, and_comm]

private theorem shear_mem_affineOpen_zero_iff (p : ℙ ℝ (Fin 4 → ℝ)) :
    shearDiffeomorph p ∈ affineOpen 0 ↔ p ∈ affineOpen 0 := by
  induction p using Projectivization.ind with
  | h v hv => simp [shearDiffeomorph, coe_mapDiffeomorph, map_mk,
      mk_mem_affineOpen_iff, shear]

private theorem shearAxis_one_ne_zero (i : Fin 3) :
    axialAxis i 1 + axialAxis i 2 + axialAxis i 3 ≠ 0 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  fin_cases i <;> simp [axialAxis] <;> nlinarith

/-- CE03/LI02/AD03, adaptation. Each complete actual axial boundary has
exactly one intersection with the fixed sheared stable cell: source mark minus one. -/
theorem axialBoundary_mem_shearStableOne_iff (i : Fin 3) (w : Circle) :
    ShearStableOne (projectiveTrineHomeomorph.symm (axialBoundary i w)) ↔ w = -1 := by
  constructor
  · intro h
    apply (axialBoundary_not_mem_affineOpen_zero_iff i w).1
    intro hz
    exact ((shearStableOne_iff _).1 h).2
      ((shear_mem_affineOpen_zero_iff _).2 hz)
  · rintro rfl
    rw [axialBoundary_antipode, shearStableOne_mk_iff]
    exact ⟨by fin_cases i <;> simp [axialAxis], shearAxis_one_ne_zero i⟩

/-- CE03/LI02/AD03, adaptation. The canonical unsheared Morse stable cell
misses all three actual axial boundaries. This exhibits the nongeneric choice
that prevents claiming the unary incidence count for the canonical field. -/
theorem axialBoundary_not_mem_canonicalStableOne (i : Fin 3) (w : Circle) :
    projectiveTrineHomeomorph.symm (axialBoundary i w) ∉
      rp3SymmetricField_adapted.flow.stableSet (coordinateLine 1) := by
  intro h
  exact axialBoundary_not_mem_affineOpen_one i w
    ((rp3SymmetricField_mem_stableSet_iff _ _).1 h).1

private theorem triangleProjectiveRotation_riemann (g : TriangleRotationGroup)
    (p : RiemannTrineProduct) :
    triangleProjectiveRotation g (riemannTrineToRound p) =
      riemannTrineToRound (g.val • p) := by
  apply riemannTrineToRound.symm.injective
  have h := triangleProjectiveRotation_coordinates g (riemannTrineToRound p)
  simpa only [triangleCoordinates_apply, Homeomorph.symm_apply_apply] using h

/-- CE03/AD03, adaptation. The actual axial representative has mark one
and its unique complementary-factor collision at the source origin. -/
theorem axialDisc_normalized (i : Fin 3) : TriangleMarkedNormalized i (axialDisc i) := by
  refine ⟨triangleRotatedReference_mark i (normalizeRotation i), ?_⟩
  obtain ⟨a, -, ha⟩ := triangle_basis_unique_collision (axialDisc i).map
    (axialDisc i).class_eq
  have h₀ : (0 : ℂ) ∈ (axialDisc i).map.val.triangleDiagonalPoints i := by
    refine ⟨by simp [openDisc], ?_⟩
    rw [axialDisc, triangleRotatedReference_apply, triangleProjectiveRotation_riemann]
    fin_cases i <;>
      simp [rotatedTrineDisc, JainFirst.rotateTriple, Function.iterate_succ_apply',
        trineDisc, riemannTrineToRound, trineDiagonalProjection]
  have h : a = 0 := by simpa only [ha, mem_singleton_iff, eq_comm] using h₀
  simpa only [h] using ha

/-- CE03/AD03, adaptation. The identity-frame point used as the common
first evaluation of the three actual axial disc classes. -/
@[expose] def axialBasePoint : triangle := trineHomeomorphSO3.symm 1

/-- CE03/LI02/AD03, adaptation. The common actual first evaluation of the
axial discs is the actual minimum in projective homogeneous coordinates. -/
theorem axialBasePoint_projective :
    projectiveTrineHomeomorph.symm axialBasePoint = coordinateLine 0 := by
  apply projector_injective
  rw [← quaternionProjectorOfRotation_trine, axialBasePoint,
    Homeomorph.apply_symm_apply]
  ext j k
  fin_cases j <;> fin_cases k <;>
    norm_num [quaternionProjectorOfRotation, coordinateLine, projector_mk,
      rankOneProjector_apply, dotProduct, Fin.sum_univ_four, Pi.single_apply]

/-- CE03/AD03, adaptation. The chosen normalized actual quotient representative
and the explicit axial representative agree on the entire closed source. -/
theorem triangleNormalizedDisc_eqOn_axial (i : Fin 3) :
    EqOn (triangleNormalizedDisc i axialBasePoint).map.val (axialDisc i).map.val closedDisc := by
  apply triangleNormalized_eqOn_of_evaluation_eq i _ _
    (triangleNormalizedDisc_normalized i axialBasePoint) (axialDisc_normalized i)
  rw [triangleNormalizedDisc_firstMark, triangleNormalizedDisc_evaluation]
  have hm : (axialDisc i).mark 0 =
      (⟨1, by simp [discBoundary]⟩ : discBoundary) :=
    Subtype.ext (triangleRotatedReference_mark i (normalizeRotation i))
  rw [hm]
  exact (axialBoundary_one i).symm.trans (axialBoundary_eval i 1)

/-- CE03/AD03, adaptation. Every orbit of the entire actual twice-marked
evaluation fibre has second evaluation on the computed literal axial boundary. -/
theorem triangleTwoMarked_secondEvaluation_eq_axial (i : Fin 3)
    (q : TriangleTwoMarkedFibre i axialBasePoint) :
    DiscModuli.eval 1 q.val =
      axialBoundary i (triangleTwoMarkedFibreEquiv i axialBasePoint q).val := by
  rw [triangleTwoMarked_secondEvaluation_eq_circle, triangleDiscBoundaryCircleMap_apply,
    axialBoundary_eval]
  apply Subtype.ext
  exact triangleNormalizedDisc_eqOn_axial i
    (sphere_subset_closedBall (triangleTwoMarkedFibreEquiv i axialBasePoint q).val.property)

/-- CE04/LI02/AD03, adaptation. The complete actual two-marked quotient
incidence over the fixed first evaluation, with the actual second evaluation
lying on the actual sheared Morse stable cell. -/
abbrev TwoMarkedIncidenceFibre (i : Fin 3) :=
  {q : TriangleTwoMarkedFibre i axialBasePoint //
    ShearStableOne (projectiveTrineHomeomorph.symm (DiscModuli.eval 1 q.val))}

private def antipodalSecondMark : TriangleSecondMark :=
  ⟨-1, by
    intro h
    have h' := congrArg (fun z : discBoundary ↦ (z.val : ℂ).re) h
    norm_num [triangleFirstMark] at h'⟩

/-- CE03/LI02/AD03, adaptation. The actual entire classwise twice-marked
Morse incidence fibre is a singleton, by the exhaustive quotient parameterization. -/
@[instance_reducible] def twoMarkedIncidenceFibreUnique (i : Fin 3) :
    Unique (TwoMarkedIncidenceFibre i) where
  default := ⟨triangleTwoMarkedOrbit i axialBasePoint antipodalSecondMark, by
    rw [triangleTwoMarked_secondEvaluation_eq_axial, triangleTwoMarkedFibreEquiv_orbit]
    exact (axialBoundary_mem_shearStableOne_iff i _).2 rfl⟩
  uniq q := by
    apply Subtype.ext
    apply (triangleTwoMarkedFibreEquiv i axialBasePoint).injective
    apply Subtype.ext
    rw [triangleTwoMarkedFibreEquiv_orbit]
    exact (axialBoundary_mem_shearStableOne_iff i _).1
      (by simpa only [triangleTwoMarked_secondEvaluation_eq_axial] using q.property)

/-- CE03/LI02/AD03, adaptation. The exact finite cardinality of the entire
actual unary disc/Morse incidence fibre in each of the three relative classes. -/
theorem card_twoMarkedIncidenceFibre (i : Fin 3) :
    Nat.card (TwoMarkedIncidenceFibre i) = 1 := by
  let := twoMarkedIncidenceFibreUnique i
  simp

/-- CE03/LI02/AD03, adaptation. The union of the three complete actual
two-marked Morse incidence fibres is exhaustively equivalent to the actual
one-marked Maslov-two evaluation fibre over the same first evaluation point. -/
def twoMarkedIncidenceEquivEvaluationFibre :
    (Σ i : Fin 3, TwoMarkedIncidenceFibre i) ≃ Pearl.TriangleEvaluationFibre axialBasePoint := by
  let (i : Fin 3) := twoMarkedIncidenceFibreUnique i
  exact (Equiv.sigmaUnique (Fin 3) (fun i ↦ TwoMarkedIncidenceFibre i)).trans
    (triangleEvaluationFibreEquiv axialBasePoint).symm

/-- CE03/LI02/AD03, adaptation. The exhaustive incidence-to-evaluation
equivalence preserves every integral relative class, before mod-two counting. -/
theorem twoMarkedIncidenceEquivEvaluationFibre_class
    (u : Σ i : Fin 3, TwoMarkedIncidenceFibre i) :
    Pearl.triangleEvaluationClass axialBasePoint
        (twoMarkedIncidenceEquivEvaluationFibre u) = trineDiagonalBasis u.1 := by
  rw [triangleEvaluationFibreEquiv_class]
  simp [twoMarkedIncidenceEquivEvaluationFibre]

end Incidence

end JainFirst.PaperFaithful.Pearl2
