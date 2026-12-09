module

public import JainFirst.Floer.Cards.ClassInvariant3Collars
public import JainFirst.Floer.Cards.ClassInvariant2Sides
import all JainFirst.Floer.PolygonFilling
import all JainFirst.Floer.Cards.ClassInvariant3Collars
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Topology.Instances.AddCircle.Lift

/-!
# Labelled sides of affine compactified changes of source

Invariance of domain identifies the boundary circle intrinsically. Its homeomorphism lifts
to the real line. Affine preservation of one nontrivial end interval fixes the orientation
of this lift, and monotonicity then preserves the intervening labelled sides.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

private theorem boundary_mem_image (φ : closedDisc ≃ₜ closedDisc) (z : discBoundary) :
    (φ (boundaryInclusion z) : ℂ) ∈ discBoundary := by
  have hz : (boundaryInclusion z : ℂ) ∈ frontier closedDisc := by
    rw [frontier_closedBall (0 : ℂ) one_ne_zero]
    exact z.property
  have hh := (φ.coe_apply_mem_frontier_iff (E := ℂ) (F := ℂ) rfl
    (boundaryInclusion z)).mpr hz
  rwa [frontier_closedBall (0 : ℂ) one_ne_zero] at hh

private def boundaryHomeomorph (φ : closedDisc ≃ₜ closedDisc) : Circle ≃ₜ Circle where
  toFun z := ⟨φ (boundaryInclusion z), boundary_mem_image φ z⟩
  invFun z := ⟨φ.symm (boundaryInclusion z), boundary_mem_image φ.symm z⟩
  left_inv z := by
    apply Subtype.ext
    exact congrArg (fun y : closedDisc ↦ (y : ℂ))
      (φ.symm_apply_apply (boundaryInclusion z))
  right_inv z := by
    apply Subtype.ext
    exact congrArg (fun y : closedDisc ↦ (y : ℂ))
      (φ.apply_symm_apply (boundaryInclusion z))
  continuous_toFun := (continuous_subtype_val.comp
    (φ.continuous.comp boundaryInclusion.continuous)).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp
    (φ.symm.continuous.comp boundaryInclusion.continuous)).subtype_mk _

private theorem exists_boundary_lift (φ : closedDisc ≃ₜ closedDisc) :
    ∃ F : ℝ → ℝ, Continuous F ∧
      (∀ θ, (φ (boundaryInclusion (Circle.exp θ)) : ℂ) = (Circle.exp (F θ) : ℂ)) ∧
      ((StrictMono F ∧ ∀ x, F (x + 2 * Real.pi) = F x + 2 * Real.pi) ∨
        (StrictAnti F ∧ ∀ x, F (x + 2 * Real.pi) = F x - 2 * Real.pi)) := by
  let h : AddCircle (2 * Real.pi) ≃ₜ AddCircle (2 * Real.pi) :=
    (AddCircle.homeomorphCircle'.trans (boundaryHomeomorph φ)).trans
      AddCircle.homeomorphCircle'.symm
  obtain ⟨F, hc, hl⟩ := AddCircle.exists_continuous_lift h.continuous
  refine ⟨F, hc, ?_, AddCircle.strictMono_or_strictAnti_of_lift hc hl⟩
  intro θ
  have hh := congrArg AddCircle.homeomorphCircle' (hl θ)
  have heq : boundaryHomeomorph φ (Circle.exp θ) = Circle.exp (F θ) := by
    simpa only [h, Homeomorph.trans_apply, Homeomorph.apply_symm_apply,
      AddCircle.homeomorphCircle'_apply_mk] using hh
  exact congrArg Subtype.val heq

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d e : PolygonDomain n}
  {D : PolygonData d form} {D' : PolygonData e form}

namespace PolygonExpansion

private theorem exists_positive_boundary_lift (P : PolygonExpansion D)
    (Q : PolygonExpansion D') (φ : closedDisc ≃ₜ closedDisc)
    (hend : ∀ i t, φ (P.endBoundary i t) = Q.endBoundary i t) :
    ∃ F : ℝ → ℝ, Continuous F ∧ StrictMono F ∧
      (∀ x, F (x + 2 * Real.pi) = F x + 2 * Real.pi) ∧
      (∀ θ, (φ (boundaryInclusion (Circle.exp θ)) : ℂ) = (Circle.exp (F θ) : ℂ)) := by
  obtain ⟨F, hc, hl, hm⟩ := exists_boundary_lift φ
  let a (t : ChordInterval) := P.beginAngle 0 + (P.endAngle 0 - P.beginAngle 0) * (t : ℝ)
  let b (t : ChordInterval) := Q.beginAngle 0 + (Q.endAngle 0 - Q.beginAngle 0) * (t : ℝ)
  have heq (t : ChordInterval) : Circle.exp (F (a t)) = Circle.exp (b t) := by
    apply Subtype.ext
    exact (hl (a t)).symm.trans (congrArg (fun z : closedDisc ↦ (z : ℂ)) (hend 0 t))
  have hd : Continuous (fun t : ChordInterval ↦ F (a t) - b t) := by
    have ha : Continuous a := by dsimp [a]; fun_prop
    have hb : Continuous b := by dsimp [b]; fun_prop
    exact (hc.comp ha).sub hb
  have hconst : F (a 1) - b 1 = F (a 0) - b 0 :=
    Circle.isCoveringMap_exp.const_of_comp hd (fun t u ↦ by simp [heq]) 1 0
  have hends : F (P.beginAngle 0) < F (P.endAngle 0) := by
    have hh : F (P.endAngle 0) - Q.endAngle 0 = F (P.beginAngle 0) - Q.beginAngle 0 := by
      simpa [a, b] using hconst
    linarith [(Q.angleRange 0).2.1]
  rcases hm with ⟨hm, hp⟩ | ⟨hm, _⟩
  · exact ⟨F, hc, hm, hp, hl⟩
  · exact (not_lt_of_gt (hm (P.angleRange 0).2.1) hends).elim

private theorem beginAngle_zero_le (P : PolygonExpansion D) (i : Fin (n + 1)) :
    P.beginAngle 0 ≤ P.beginAngle i := by
  by_cases hi : i = 0
  · simp [hi]
  · exact ((P.angleRange 0).2.1.trans
      (P.ordered 0 i (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi)))).le

/-- A homeomorphism of expanded discs that maps every end interval affinely with the
same normalized parameter preserves every corresponding closed labelled side. -/
theorem mapsTo_sideSet_of_affine_homeomorph (P : PolygonExpansion D)
    (Q : PolygonExpansion D') (φ : closedDisc ≃ₜ closedDisc)
    (hend : ∀ i t, φ (P.endBoundary i t) = Q.endBoundary i t) :
    ∀ i t, φ (boundaryInclusion (P.sideArc i t)) ∈ Q.sideSet i := by
  obtain ⟨F, _, hm, hp, hl⟩ := P.exists_positive_boundary_lift Q φ hend
  have hbegin (i : Fin (n + 1)) :
      Circle.exp (F (P.beginAngle i)) = Circle.exp (Q.beginAngle i) := by
    apply Subtype.ext
    rw [← hl]
    simpa [endBoundary, boundaryArc, boundaryInclusion] using
      congrArg (fun z : closedDisc ↦ (z : ℂ)) (hend i 0)
  have hend' (i : Fin (n + 1)) :
      Circle.exp (F (P.endAngle i)) = Circle.exp (Q.endAngle i) := by
    apply Subtype.ext
    rw [← hl]
    simpa [endBoundary, boundaryArc, boundaryInclusion] using
      congrArg (fun z : closedDisc ↦ (z : ℂ)) (hend i 1)
  let c := F (P.beginAngle 0) - Q.beginAngle 0
  have hc : Circle.exp c = 1 := by
    dsimp only [c]
    rw [Circle.exp_sub, hbegin]
    exact div_self' _
  have halign (i : Fin (n + 1)) {x y : ℝ}
      (hx : x ∈ Icc (P.beginAngle i) (P.endAngle i))
      (hy : y ∈ Icc (Q.beginAngle i) (Q.endAngle i))
      (he : Circle.exp (F x) = Circle.exp y) : F x = y + c := by
    have hFx : F x ∈ Ico (F (P.beginAngle 0)) (F (P.beginAngle 0) + 2 * Real.pi) := by
      refine ⟨hm.monotone ((P.beginAngle_zero_le i).trans hx.1), ?_⟩
      rw [← hp]
      apply hm
      linarith [hx.2, (P.angleRange i).2.2, (P.angleRange 0).1]
    have hQx : y + c ∈ Ico (F (P.beginAngle 0)) (F (P.beginAngle 0) + 2 * Real.pi) := by
      constructor <;> dsimp [c]
      · linarith [hy.1, Q.beginAngle_zero_le i]
      · linarith [hy.2, (Q.angleRange i).2.2, (Q.angleRange 0).1]
    apply Circle.exp_injOn_Ico (by ring_nf; exact le_rfl) hFx hQx
    simpa only [Circle.exp_add, hc, mul_one] using he
  have hB (i : Fin (n + 1)) : F (P.beginAngle i) = Q.beginAngle i + c :=
    halign i ⟨le_rfl, (P.angleRange i).2.1.le⟩
      ⟨le_rfl, (Q.angleRange i).2.1.le⟩ (hbegin i)
  have hE (i : Fin (n + 1)) : F (P.endAngle i) = Q.endAngle i + c :=
    halign i ⟨(P.angleRange i).2.1.le, le_rfl⟩
      ⟨(Q.angleRange i).2.1.le, le_rfl⟩ (hend' i)
  intro i t
  let aP := if i.val = 0 then P.endAngle (Fin.last n) - 2 * Real.pi
    else P.endAngle ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩
  let aQ := if i.val = 0 then Q.endAngle (Fin.last n) - 2 * Real.pi
    else Q.endAngle ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩
  have haP : aP < P.beginAngle i := (P.sideArc_angleBounds i).1
  have haQ : aQ < Q.beginAngle i := (Q.sideArc_angleBounds i).1
  have hA : F aP = aQ + c := by
    by_cases hi : i.val = 0
    · have hh := hp (P.endAngle (Fin.last n) - 2 * Real.pi)
      have he : P.endAngle (Fin.last n) - 2 * Real.pi + 2 * Real.pi =
          P.endAngle (Fin.last n) := by ring
      rw [he, hE] at hh
      dsimp [aP, aQ]
      simp only [hi, ↓reduceIte]
      linarith
    · simpa only [aP, aQ, hi, ↓reduceIte] using
        hE ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩
  let θ := aP + (P.beginAngle i - aP) * (t : ℝ)
  have hθ : θ ∈ Icc aP (P.beginAngle i) := by
    constructor <;> dsimp [θ] <;> nlinarith [t.property.1, t.property.2]
  let r := F θ - c
  have hr : r ∈ Icc aQ (Q.beginAngle i) := by
    have h₁ := hm.monotone hθ.1
    have h₂ := hm.monotone hθ.2
    rw [hA] at h₁
    rw [hB] at h₂
    constructor <;> dsimp [r] <;> linarith
  let u : ChordInterval := ⟨(r - aQ) / (Q.beginAngle i - aQ),
    div_nonneg (sub_nonneg.mpr hr.1) (sub_pos.mpr haQ).le,
    (div_le_one (sub_pos.mpr haQ)).mpr (by linarith [hr.2])⟩
  have hu : aQ + (Q.beginAngle i - aQ) * (u : ℝ) = r := by
    dsimp [u]
    field_simp [ne_of_gt (sub_pos.mpr haQ)]
    ring
  have he : Circle.exp (F θ) = Circle.exp r := by
    rw [show F θ = r + c by dsimp [r]; ring, Circle.exp_add, hc, mul_one]
  have hsrc : boundaryInclusion (P.sideArc i t) = boundaryInclusion (Circle.exp θ) := rfl
  have hdst : boundaryInclusion (Q.sideArc i u) = boundaryInclusion (Circle.exp r) := by
    apply Subtype.ext
    change Complex.exp (((aQ + (Q.beginAngle i - aQ) * (u : ℝ) : ℝ) : ℂ) * Complex.I) = _
    rw [hu]
    rfl
  refine ⟨u, ?_⟩
  change boundaryInclusion (Q.sideArc i u) = φ (boundaryInclusion (P.sideArc i t))
  rw [hsrc, hdst]
  exact Subtype.ext ((congrArg Subtype.val he).symm.trans (hl θ).symm)

end PolygonExpansion

end JainFirst.Floer
