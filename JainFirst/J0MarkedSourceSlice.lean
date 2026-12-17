module

public import JainFirst.J0DiscStabilizer
public import JainFirst.StableExtractionReparametrize
public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct
import all JainFirst.Floer.Triangle
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all JainFirst.StableExtraction3Automorphisms

/-!
# A normalized source slice for actual marked triangle discs

The unique collision and one boundary mark fix the three real source-automorphism
parameters: send the collision to zero and the mark to one. Every actual marked
disc in a diagonal basis class has such a representative. Two normalized marked
discs represent the same quotient point exactly when their maps agree on the
closed disc. Global function encodings outside that disc are never identified.

These are geometric normalization and quotient statements. No smooth atlas or
local isolation theorem for the normalized solution set is asserted here.
-/

public noncomputable section

open CategoryTheory Complex Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace DiscAutomorphism

/-- The source automorphism sending an interior point to zero and a boundary mark
to one, obtained from a Blaschke factor followed by a rotation. -/
def markedNormalization (a : Complex.UnitDisc) (w : discBoundary) : DiscAutomorphism :=
  (StableExtraction.moebiusDisc (a : ℂ) a.norm_lt_one).trans
    (StableExtraction.rotationDisc (blaschkeFactor (a : ℂ) w)⁻¹ (by
      rw [norm_inv, norm_blaschkeFactor_eq_one a.norm_lt_one.le
        (mem_sphere_zero_iff_norm.1 w.property), inv_one]))

/-- The explicit formula for the interior-point and boundary-mark normalization. -/
theorem markedNormalization_apply (a : Complex.UnitDisc) (w : discBoundary) (z : ℂ) :
    (markedNormalization a w).toFun z =
      (blaschkeFactor (a : ℂ) w)⁻¹ * blaschkeFactor (a : ℂ) z := by
  simp only [markedNormalization, DiscAutomorphism.trans, StableExtraction.moebiusDisc,
    StableExtraction.rotationDisc, Function.comp_apply]

/-- The normalized interior point is zero. -/
theorem markedNormalization_center (a : Complex.UnitDisc) (w : discBoundary) :
    (markedNormalization a w).toFun a = 0 := by
  simp only [markedNormalization_apply, blaschkeFactor_of_norm_lt_one a.norm_lt_one,
    sub_self, zero_div, mul_zero]

/-- The normalized boundary mark is one. -/
theorem markedNormalization_mark (a : Complex.UnitDisc) (w : discBoundary) :
    (markedNormalization a w).toFun w = 1 := by
  have hn : ‖blaschkeFactor (a : ℂ) w‖ = 1 :=
    norm_blaschkeFactor_eq_one a.norm_lt_one.le (mem_sphere_zero_iff_norm.1 w.property)
  rw [markedNormalization_apply, inv_mul_cancel₀ (norm_pos_iff.1 (hn ▸ one_pos))]

/-- The normalizing formula in ambient parameter coordinates `(centre, mark, source)`. -/
def markedNormalizationFormula (p : ℂ × ℂ × ℂ) : ℂ :=
  ((p.2.1 - p.1) / (1 - (starRingEnd ℂ) p.1 * p.2.1))⁻¹ *
    ((p.2.2 - p.1) / (1 - (starRingEnd ℂ) p.1 * p.2.2))

/-- The ambient formula agrees with the actual normalizing source automorphism. -/
theorem markedNormalizationFormula_eq (a : Complex.UnitDisc) (w : discBoundary) (z : ℂ) :
    markedNormalizationFormula ((a : ℂ), (w : ℂ), z) =
      (markedNormalization a w).toFun z := by
  simp only [markedNormalizationFormula, markedNormalization_apply,
    blaschkeFactor_of_norm_lt_one a.norm_lt_one]

/-- The normalizing source formula is jointly smooth in the centre, boundary mark
and closed-disc source variable. This concerns the finite-dimensional formula;
it does not assert smoothness of composition on a Sobolev mapping space. -/
theorem contDiffOn_markedNormalizationFormula :
    ContDiffOn ℝ ∞ markedNormalizationFormula
      (ball (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) := by
  rintro ⟨a, w, z⟩ ⟨ha, hw, hz⟩
  have hdenw : 1 - (starRingEnd ℂ) a * w ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_sphere_zero_iff_norm.1 hw).le (mem_ball_zero_iff.1 ha)
  have hdenz : 1 - (starRingEnd ℂ) a * z ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.1 hz) (mem_ball_zero_iff.1 ha)
  have hwa : w ≠ a := by
    intro h
    have hlt := mem_ball_zero_iff.1 ha
    rw [← h, mem_sphere_zero_iff_norm.1 hw] at hlt
    exact lt_irrefl _ hlt
  have hquot : (w - a) / (1 - (starRingEnd ℂ) a * w) ≠ 0 :=
    div_ne_zero (sub_ne_zero.2 hwa) hdenw
  have hA : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ × ℂ ↦ p.1) (a, w, z) :=
    contDiff_fst.contDiffAt
  have hW : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ × ℂ ↦ p.2.1) (a, w, z) :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have hZ : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ × ℂ ↦ p.2.2) (a, w, z) :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have hC : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ × ℂ ↦ (starRingEnd ℂ) p.1)
      (a, w, z) := Complex.conjCLE.contDiff.contDiffAt.comp (a, w, z) hA
  have hDW := (contDiffAt_const (c := (1 : ℂ))).sub (hC.mul hW)
  have hDZ := (contDiffAt_const (c := (1 : ℂ))).sub (hC.mul hZ)
  have hQ : (w - a) * (1 - (starRingEnd ℂ) a * w)⁻¹ ≠ 0 := by
    simpa only [div_eq_mul_inv] using hquot
  have hs : ContDiffAt ℝ ∞ markedNormalizationFormula (a, w, z) := by
    simpa only [markedNormalizationFormula, div_eq_mul_inv, Pi.inv_apply,
      Pi.mul_apply, Pi.sub_apply] using!
      (((hW.sub hA).mul (hDW.inv hdenw)).inv hQ).mul
        ((hZ.sub hA).mul (hDZ.inv hdenz))
  exact hs.contDiffWithinAt

/-- A genuine disc automorphism fixing the origin and one boundary point acts as
the identity on the closed disc. The Schwarz rotation theorem supplies rigidity. -/
theorem eqOn_id_of_fixes_zero_one (f : DiscAutomorphism)
    (h0 : f.toFun 0 = 0) (h1 : f.toFun 1 = 1) : EqOn f.toFun id closedDisc := by
  obtain ⟨c, -, hc⟩ := exists_eqOn_const_mul_of_leftInvOn_ball_of_map_zero
    f.holomorphic f.holomorphic_inv f.interior f.interior_inv
    (f.inverse.1.mono ball_subset_closedBall) h0
  have hc' : EqOn f.toFun (fun z ↦ c * z) closedDisc :=
    hc.of_subset_closure f.continuous (continuous_const.mul continuous_id).continuousOn
      ball_subset_closedBall (closure_ball _ one_ne_zero).ge
  have hc1 : c = 1 := by
    simpa only [h1, mul_one] using
      (hc' (show (1 : ℂ) ∈ closedDisc by simp)).symm
  intro z hz
  simpa only [hc1, one_mul, id_eq] using hc' hz

/-- Two normalizing source automorphisms agree on the closed disc. Equality of
their encodings away from the source is neither needed nor claimed. -/
theorem eqOn_of_same_normalization (f g : DiscAutomorphism)
    (a : Complex.UnitDisc) (w : discBoundary)
    (hf0 : f.toFun a = 0) (hg0 : g.toFun a = 0)
    (hf1 : f.toFun w = 1) (hg1 : g.toFun w = 1) :
    EqOn f.toFun g.toFun closedDisc := by
  have ha : (a : ℂ) ∈ closedDisc := ball_subset_closedBall (mem_ball_zero_iff.2 a.norm_lt_one)
  have hfa : f.invFun 0 = a := by simpa only [hf0] using f.inverse.1 ha
  have hfw : f.invFun 1 = w := by
    simpa only [hf1] using f.inverse.1 (sphere_subset_closedBall w.property)
  have hid : EqOn (f.symm.trans g).toFun id closedDisc := by
    apply eqOn_id_of_fixes_zero_one
    · change g.toFun (f.invFun 0) = 0
      rw [hfa, hg0]
    · change g.toFun (f.invFun 1) = 1
      rw [hfw, hg1]
  intro z hz
  have he := hid (f.mapsTo_closed hz)
  change g.toFun (f.invFun (f.toFun z)) = f.toFun z at he
  rw [f.inverse.1 hz] at he
  exact he.symm

end DiscAutomorphism

/-- The intrinsic coincidence set of the two complementary round-sphere factors
of an actual triangle disc. -/
def Disc.triangleDiagonalPoints (u : Disc triangleModel triangle) (i : Fin 3) : Set ℂ :=
  {z ∈ openDisc | (trineDiagonalProjection i (u z)).1 =
    (trineDiagonalProjection i (u z)).2}

private theorem triangleDiagonalPoints_eq_complex
    (u : HolomorphicDisc triangleModel triangle triangleProductStructure)
    (v : TrineHolomorphicDisc) (hv : EqOn v.round u.val closedDisc) (i : Fin 3) :
    u.val.triangleDiagonalPoints i = v.diagonalPoints i := by
  ext z
  by_cases hz : z ∈ openDisc
  · simp only [Disc.triangleDiagonalPoints, TrineHolomorphicDisc.diagonalPoints,
      mem_ofPred_eq, and_iff_right hz]
    rw [← hv (ball_subset_closedBall hz), v.diagonalProjection_round]
    exact OnePoint.homeomorphSphere.injective.eq_iff
  · constructor
    · intro h
      exact False.elim (hz h.1)
    · intro h
      exact False.elim (hz h.1)

/-- Every actual triangle disc in a diagonal basis class has exactly one interior
collision with the corresponding diagonal. -/
theorem triangle_basis_unique_collision
    (u : HolomorphicDisc triangleModel triangle triangleProductStructure) {i : Fin 3}
    (hB : u.val.relClass = trineDiagonalBasis i) :
    ∃ a ∈ openDisc, u.val.triangleDiagonalPoints i = {a} := by
  obtain ⟨v, hv⟩ := eqOn_round u.val u.property
  have hp : v.pairMap = u.val.pairMap := by
    apply TopPair.hom_ext_of_fst
    exact TopCat.ext (fun z ↦ hv (TrineHolomorphicDisc.diskComplexParameter_mem z))
  have hclass : v.relClass = u.val.relClass := by
    rw [TrineHolomorphicDisc.relClass, hp, Disc.relClass,
      complexOrientedDiskClass_eq_neg_standard, map_neg]
    rfl
  obtain ⟨a, ha, -, he⟩ := v.exists_unique_simple_diagonalPoint_of_basis (hclass.trans hB)
  exact ⟨a, ha.1, (triangleDiagonalPoints_eq_complex u v hv i).trans he⟩

/-- Normalization for actual marked triangle discs: the mark is one and the
unique collision is the origin. -/
def TriangleMarkedNormalized (i : Fin 3)
    (u : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i)) : Prop :=
  (u.mark 0 : ℂ) = 1 ∧ u.map.val.triangleDiagonalPoints i = {0}

/-- Every actual one-marked triangle disc in a basis class admits a normalized
representative in the same relative class and the same quotient orbit. -/
theorem exists_normalized_triangleMarkedDisc (i : Fin 3)
    (u : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i)) :
    ∃ v, TriangleMarkedNormalized i v ∧ u.Reparametrized v := by
  obtain ⟨a, ha, hcol⟩ := triangle_basis_unique_collision u.map u.class_eq
  let a' : Complex.UnitDisc := Complex.UnitDisc.mk a (mem_ball_zero_iff.1 ha)
  let f := DiscAutomorphism.markedNormalization a' (u.mark 0)
  have hf0 : f.toFun a = 0 := DiscAutomorphism.markedNormalization_center a' _
  have hf1 : f.toFun (u.mark 0) = 1 := DiscAutomorphism.markedNormalization_mark a' _
  have hfa : f.invFun 0 = a := by
    simpa only [hf0] using f.inverse.1 (ball_subset_closedBall ha)
  let v : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i) :=
    ⟨u.map.reparametrize f.symm,
      by
        change (u.map.val.reparametrize f.symm).relClass = trineDiagonalBasis i
        rw [Disc.relClass_reparametrize, u.class_eq],
      ⟨fun _ ↦ ⟨1, by simp⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  have hvcol : v.map.val.triangleDiagonalPoints i = {0} := by
    ext z
    constructor
    · rintro ⟨hz, he⟩
      have hm : f.invFun z ∈ u.map.val.triangleDiagonalPoints i :=
        ⟨f.interior_inv hz, he⟩
      rw [hcol, mem_singleton_iff] at hm
      have h := congrArg f.toFun hm
      rw [f.inverse.2 (ball_subset_closedBall hz), hf0] at h
      exact h
    · rintro rfl
      refine ⟨by simp, ?_⟩
      have hm : a ∈ u.map.val.triangleDiagonalPoints i := hcol.symm ▸ mem_singleton a
      change (trineDiagonalProjection i (u.map.val (f.invFun 0))).1 =
        (trineDiagonalProjection i (u.map.val (f.invFun 0))).2
      rw [hfa]
      exact hm.2
  refine ⟨v, ⟨rfl, hvcol⟩, f, ?_, ?_⟩
  · intro z hz
    change u.map.val z = u.map.val (f.invFun (f.toFun z))
    rw [f.inverse.1 hz]
  · intro j
    fin_cases j
    exact hf1

/-- On normalized actual representatives, reparametrization is precisely agreement
on the closed disc. In particular the source slice has no residual circle action. -/
theorem reparametrized_triangleNormalized_iff (i : Fin 3)
    (u v : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i))
    (hu : TriangleMarkedNormalized i u) (hv : TriangleMarkedNormalized i v) :
    u.Reparametrized v ↔ EqOn u.map.val v.map.val closedDisc := by
  constructor
  · rintro ⟨f, he, hm⟩
    have h0u : 0 ∈ u.map.val.triangleDiagonalPoints i := hu.2.symm ▸ mem_singleton 0
    have h0v : f.toFun 0 ∈ v.map.val.triangleDiagonalPoints i := by
      refine ⟨f.interior h0u.1, ?_⟩
      have he0 : u.map.val 0 = v.map.val (f.toFun 0) :=
        he (ball_subset_closedBall h0u.1)
      have hp := congrArg (trineDiagonalProjection i) he0
      exact (congrArg Prod.fst hp).symm.trans (h0u.2.trans (congrArg Prod.snd hp))
    have hf0 : f.toFun 0 = 0 := by simpa only [hv.2, mem_singleton_iff] using h0v
    have hf1 : f.toFun 1 = 1 := by
      have h := hm 0
      rwa [hu.1, hv.1] at h
    have hid := f.eqOn_id_of_fixes_zero_one hf0 hf1
    intro z hz
    exact (he hz).trans (congrArg v.map.val (hid hz))
  · intro he
    refine ⟨DiscAutomorphism.refl, he, ?_⟩
    intro j
    fin_cases j
    change (u.mark 0 : ℂ) = (v.mark 0 : ℂ)
    rw [hu.1, hv.1]

/-- Equality in the actual marked quotient is detected by the closed-source maps
of normalized representatives. No auxiliary quotient or topology is introduced. -/
theorem triangleModuli_eq_iff_eqOn_of_normalized (i : Fin 3)
    (u v : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i))
    (hu : TriangleMarkedNormalized i u) (hv : TriangleMarkedNormalized i v) :
    (Quotient.mk _ u : DiscModuli (L := triangle) triangleProductStructure 1
      (trineDiagonalBasis i)) = Quotient.mk _ v ↔ EqOn u.map.val v.map.val closedDisc :=
  Quotient.eq.trans (reparametrized_triangleNormalized_iff i u v hu hv)

/-- Every point of the actual marked quotient has a normalized representative. -/
theorem exists_normalized_triangleModuliRepresentative (i : Fin 3)
    (x : DiscModuli (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i)) :
    ∃ u, TriangleMarkedNormalized i u ∧ Quotient.mk _ u = x := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep x
  obtain ⟨v, hv, huv⟩ := exists_normalized_triangleMarkedDisc i u
  exact ⟨v, hv, (Quotient.sound huv).symm⟩

/-- A normalized representative preserves the actual boundary evaluation constraint. -/
theorem exists_normalized_triangleEvaluationFiberRepresentative (i : Fin 3) {p : triangle}
    (x : DiscEvaluationFiber (L := triangle) triangleProductStructure (trineDiagonalBasis i) p) :
    ∃ u, TriangleMarkedNormalized i u ∧ Quotient.mk _ u = x.val ∧
      u.map.val.eval (u.mark 0) = p := by
  obtain ⟨u, hu, he⟩ := exists_normalized_triangleModuliRepresentative i x.val
  refine ⟨u, hu, he, ?_⟩
  change DiscModuli.eval 0 (Quotient.mk _ u) = p
  rw [he]
  exact x.property

end JainFirst.Floer
