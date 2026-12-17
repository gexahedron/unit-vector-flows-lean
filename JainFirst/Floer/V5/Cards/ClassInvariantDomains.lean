module

public import JainFirst.Floer.V5.TreedDisks
import all JainFirst.Floer.V5.TreedDisks
import all JainFirst.Floer.PolygonFilling
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import TauCeti.Topology.Instances.AddCircle.Lift

/-!
# Reparametrization of the closed sides of a marked disc

A disc automorphism has an increasing boundary lift: lift its boundary-preserving isotopy
from the identity through the circle covering. Each marked side therefore changes by a
continuous interval parameter fixing both endpoints. The statement includes the single
side going once around a nullary disc.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5

private def boundaryEquiv (f : DiscAutomorphism) : Circle ≃ₜ Circle where
  toFun z := ⟨f.toFun z, f.boundary z.property⟩
  invFun z := ⟨f.invFun z, f.boundary_inv z.property⟩
  left_inv z := Subtype.ext (f.inverse.1 (sphere_subset_closedBall z.property))
  right_inv z := Subtype.ext (f.inverse.2 (sphere_subset_closedBall z.property))
  continuous_toFun := (f.continuous.comp_continuous continuous_subtype_val
    (fun z ↦ sphere_subset_closedBall z.property)).subtype_mk _
  continuous_invFun := (f.continuous_inv.comp_continuous continuous_subtype_val
    (fun z ↦ sphere_subset_closedBall z.property)).subtype_mk _

private theorem positiveLift (f : DiscAutomorphism) :
    ∃ F : ℝ → ℝ, Continuous F ∧ StrictMono F ∧
      (∀ x, F (x + 2 * Real.pi) = F x + 2 * Real.pi) ∧
      ∀ θ, f.toFun (Circle.exp θ) = (Circle.exp (F θ) : ℂ) := by
  obtain ⟨H, h₀, h₁, hb⟩ := f.exists_boundaryPreservingHomotopy
  let B : C(unitInterval × ℝ, Circle) :=
    ⟨fun p ↦ ⟨H (p.1, boundaryInclusion (Circle.exp p.2)),
      hb _ _ (Circle.exp p.2).property⟩,
      (continuous_subtype_val.comp (H.continuous.comp
        (continuous_fst.prodMk (boundaryInclusion.continuous.comp
          (Circle.exp.continuous.comp continuous_snd))))).subtype_mk _⟩
  have hB₀ (θ : ℝ) : B (0, θ) = Circle.exp θ := by
    apply Subtype.ext
    change (H (0, boundaryInclusion (Circle.exp θ)) : ℂ) = (Circle.exp θ : ℂ)
    exact congrArg (fun z : closedDisc ↦ (z : ℂ)) (h₀ _)
  let L := Circle.isCoveringMap_exp.liftHomotopy B (ContinuousMap.id ℝ) hB₀
  have hL (p : unitInterval × ℝ) : Circle.exp (L p) = B p :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts B (ContinuousMap.id ℝ) hB₀) p
  have hL₀ (θ : ℝ) : L (0, θ) = θ :=
    Circle.isCoveringMap_exp.liftHomotopy_zero B (ContinuousMap.id ℝ) hB₀ θ
  have hper (t : unitInterval) (θ : ℝ) :
      L (t, θ + 2 * Real.pi) = L (t, θ) + 2 * Real.pi := by
    have hc : Continuous (fun p : unitInterval × ℝ ↦
        L (p.1, p.2 + 2 * Real.pi) - L p) := by fun_prop
    have hh : ∀ p q : unitInterval × ℝ,
        Circle.exp (L (p.1, p.2 + 2 * Real.pi) - L p) =
          Circle.exp (L (q.1, q.2 + 2 * Real.pi) - L q) := by
      intro p q
      simp only [Circle.exp_sub, hL]
      have hshift (p : unitInterval × ℝ) : B (p.1, p.2 + 2 * Real.pi) = B p := by
        simp [B, Circle.exp_add, Circle.exp_two_pi]
      rw [hshift, hshift, div_self', div_self']
    have hcst := Circle.isCoveringMap_exp.const_of_comp hc hh (t, θ) (0, 0)
    simp only [hL₀] at hcst
    linarith
  let F : ℝ → ℝ := fun θ ↦ L (1, θ)
  have hFc : Continuous F := by fun_prop
  let e : AddCircle (2 * Real.pi) ≃ₜ AddCircle (2 * Real.pi) :=
    (AddCircle.homeomorphCircle'.trans (boundaryEquiv f)).trans
      AddCircle.homeomorphCircle'.symm
  have he (θ : ℝ) : e θ = (F θ : AddCircle (2 * Real.pi)) := by
    apply AddCircle.homeomorphCircle'.injective
    have h := hL (1, θ)
    simp only [e, Homeomorph.trans_apply, Homeomorph.apply_symm_apply,
      AddCircle.homeomorphCircle'_apply_mk]
    apply Subtype.ext
    change f.toFun (Circle.exp θ) = (Circle.exp (L (1, θ)) : ℂ)
    exact (h₁ _).symm.trans (congrArg Subtype.val h).symm
  have hm : StrictMono F := by
    rcases AddCircle.strictMono_or_strictAnti_of_lift hFc he with ⟨hm, _⟩ | ⟨ha, hp⟩
    · exact hm
    · have hpos := Real.pi_pos
      have hh := hper 1 0
      have hh' := hp 0
      dsimp [F] at hh'
      linarith
  refine ⟨F, hFc, hm, hper 1, ?_⟩
  intro θ
  exact (h₁ _).symm.trans (congrArg Subtype.val (hL (1, θ))).symm

private def sideStart {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) : ℝ :=
  if i.val = 0 then d.angle (Fin.last n) - 2 * Real.pi
    else d.angle ⟨i.val - 1, by omega⟩

private theorem sideStart_lt {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    sideStart d i < d.angle i := by
  by_cases hi : i.val = 0
  · simp only [sideStart, hi, ↓reduceIte]
    linarith [d.angle_lt (Fin.last n), d.angle_nonneg i]
  · simp only [sideStart, hi, ↓reduceIte]
    apply d.ordered
    change i.val - 1 < i.val
    omega

/-- A marked conformal change induces endpoint-preserving changes of the parameters on
all closed side arcs, including the once-around arc at a nullary vertex. -/
theorem standardSide_reparametrization {n : ℕ} (d e : PolygonDomain n)
    (f : DiscAutomorphism) (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i) :
    ∃ r : Fin (n + 1) → C(ChordInterval, ChordInterval),
      (∀ i, r i 0 = 0) ∧ (∀ i, r i 1 = 1) ∧
      ∀ i t, f.toFun (standardSide d i t) = (standardSide e i (r i t) : ℂ) := by
  obtain ⟨F, hc, hm, hp, hl⟩ := positiveLift f
  let c := F (d.angle 0) - e.angle 0
  have hmark (i : Fin (n + 1)) : Circle.exp (F (d.angle i)) = Circle.exp (e.angle i) := by
    apply Subtype.ext
    exact (hl _).symm.trans (hf i)
  have hce : Circle.exp c = 1 := by
    simp only [c, Circle.exp_sub, hmark, div_self']
  have hangle (i : Fin (n + 1)) : F (d.angle i) = e.angle i + c := by
    have hd₀ := d.ordered.monotone (Fin.zero_le i)
    have he₀ := e.ordered.monotone (Fin.zero_le i)
    have hd : F (d.angle i) ∈ Ico (F (d.angle 0)) (F (d.angle 0) + 2 * Real.pi) := by
      refine ⟨hm.monotone hd₀, ?_⟩
      rw [← hp]
      apply hm
      linarith [d.angle_lt i, d.angle_nonneg 0]
    have he : e.angle i + c ∈ Ico (F (d.angle 0)) (F (d.angle 0) + 2 * Real.pi) := by
      constructor <;> dsimp [c] <;> linarith [e.angle_lt i, e.angle_nonneg 0]
    apply Circle.exp_injOn_Ico (by ring_nf; exact le_rfl) hd he
    simpa only [Circle.exp_add, hce, mul_one] using hmark i
  have hstart (i : Fin (n + 1)) : F (sideStart d i) = sideStart e i + c := by
    by_cases hi : i.val = 0
    · have hh := hp (d.angle (Fin.last n) - 2 * Real.pi)
      rw [sub_add_cancel, hangle] at hh
      simp only [sideStart, hi, ↓reduceIte]
      linarith
    · simpa only [sideStart, hi, ↓reduceIte] using hangle ⟨i.val - 1, by omega⟩
  let θ (i : Fin (n + 1)) (t : ChordInterval) :=
    sideStart d i + (d.angle i - sideStart d i) * (t : ℝ)
  let q (i : Fin (n + 1)) (t : ChordInterval) :=
    (F (θ i t) - c - sideStart e i) / (e.angle i - sideStart e i)
  have hq (i : Fin (n + 1)) (t : ChordInterval) : q i t ∈ Icc (0 : ℝ) 1 := by
    have ht : θ i t ∈ Icc (sideStart d i) (d.angle i) := by
      constructor <;> dsimp [θ] <;>
        nlinarith [t.property.1, t.property.2, sideStart_lt d i]
    have h₀ := hm.monotone ht.1
    have h₁ := hm.monotone ht.2
    rw [hstart] at h₀
    rw [hangle] at h₁
    constructor
    · exact div_nonneg (by linarith) (sub_pos.mpr (sideStart_lt e i)).le
    · exact (div_le_one (sub_pos.mpr (sideStart_lt e i))).mpr (by linarith)
  have hqc (i : Fin (n + 1)) : Continuous (q i) := by
    dsimp [q, θ]
    fun_prop
  let r (i : Fin (n + 1)) : C(ChordInterval, ChordInterval) :=
    ⟨fun t ↦ ⟨q i t, hq i t⟩, (hqc i).subtype_mk _⟩
  refine ⟨r, ?_, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    simp [r, q, θ, hstart]
  · intro i
    apply Subtype.ext
    simp [r, q, θ, hangle, ne_of_gt (sub_pos.mpr (sideStart_lt e i))]
  · intro i t
    have hθ : sideStart e i + (e.angle i - sideStart e i) * (r i t : ℝ) =
        F (θ i t) - c := by
      dsimp [r, q]
      field_simp [ne_of_gt (sub_pos.mpr (sideStart_lt e i))]
      ring
    change f.toFun (Circle.exp (θ i t)) =
      (Circle.exp (sideStart e i + (e.angle i - sideStart e i) * (r i t : ℝ)) : ℂ)
    rw [hl, hθ, Circle.exp_sub, hce, div_one]

end JainFirst.Floer.V5
