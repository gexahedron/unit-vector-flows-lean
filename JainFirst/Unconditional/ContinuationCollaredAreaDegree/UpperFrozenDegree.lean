module

public import JainFirst.Pairwise.NativeCylindricalBrokenCharacters
import all JainFirst.Pairwise.NativeGraphDegrees
import all TauCeti.AlgebraicTopology.Singular.Relative
import all TauCeti.Topology.Category.TopPair
import all Mathlib.Topology.Category.TopPair

/-!
# The fixed selected pair has zero original stage degree

The already registered remaining-coordinate reader fills the selected
pair by a fixed point of the original stage. Its selected antidiagonal
and pole maps factor through the target subspace. Their relative
homology maps are zero, while every untouched edge keeps its original
degree. No replacement normalization or stage is introduced.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Unconditional.ContinuationCollaredAreaDegree

open JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients
open GraphTrace NativeCylindricalReindex NativeCylindricalGraph
open NativeCylindricalBroken.Characters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)
  {R : ℝ} (hR : 0 < R) (s : Finset E)

/-- The selected edge of the original remaining-factor readback has
zero degree on every relative class, including classes with boundary. -/
theorem upperRemainingPair_selected_degree_zero
    (B : ↥((actualUpperPair edge hR s).singularHomology Zₘ 2)) :
    stageDegrees s
      (TopPair.singularHomologyMap (upperRemainingPair edge hR s) Zₘ 2 B) edge = 0 := by
  let anchor : (stagePair s).snd :=
    ⟨stageAssembly s (fun _ ↦ (NativeTorusWeights.nativePole false, 1, 1)),
      stageAssembly_mem s _⟩
  let F := upperRemainingPair edge hR s
  have hzero (f : stagePair s ⟶ offDiagonalPair)
      (hf : ∀ z : CylindricalTarget edge,
        TopPair.Hom.fst f (upperRemainingAssembly edge s z) =
          TopPair.Hom.fst f anchor.val) :
      TopPair.singularHomologyMap (F ≫ f) Zₘ 2 = 0 := by
    let q : offDiagonalPair.snd := TopPair.Hom.snd f anchor
    apply TopPair.singularHomologyMap_eq_zero_of_fac (F ≫ f) Zₘ
      (TopCat.ofHom (ContinuousMap.const _ q))
    apply TopCat.ext
    intro z
    change offDiagonalPair.map q =
      TopPair.Hom.fst f (upperRemainingAssembly edge s z)
    exact (TopPair.Hom.w_apply f anchor).trans (hf z).symm
  by_cases hs : edge ∈ s
  · have hc : ∀ z : CylindricalTarget edge,
        TopPair.Hom.fst (stageDiagonalPairMap s edge hs) (upperRemainingAssembly edge s z) =
          TopPair.Hom.fst (stageDiagonalPairMap s edge hs) anchor.val := by
      intro z
      change ((upperRemainingAssembly edge s z) (edge, false),
        (upperRemainingAssembly edge s z) (edge, true)) =
          (anchor.val (edge, false), anchor.val (edge, true))
      simp only [upperRemainingAssembly, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        assembleC, assemble_selected_false, assemble_selected_true, anchor]
    have hd : TopPair.singularHomologyMap F Zₘ 2 ≫ stageDiagonalDegree s edge hs = 0 := by
      rw [stageDiagonalDegree, ← Category.assoc, ← TopPair.singularHomologyMap_comp,
        hzero (stageDiagonalPairMap s edge hs) hc, Limits.zero_comp]
    have hv : stageDiagonalDegree s edge hs (TopPair.singularHomologyMap F Zₘ 2 B) = 0 :=
      ConcreteCategory.congr_hom hd B
    erw [stageDegrees, ModuleCat.ofHom_apply, LinearMap.pi_apply, dite_eq_left hs]
    change 2 * stageDiagonalDegree s edge hs (TopPair.singularHomologyMap F Zₘ 2 B) = 0
    rw [hv, mul_zero]
  · have hc (b k : Bool) : ∀ z : CylindricalTarget edge,
        TopPair.Hom.fst (stagePolePairMap s edge hs b k) (upperRemainingAssembly edge s z) =
          TopPair.Hom.fst (stagePolePairMap s edge hs b k) anchor.val := by
      intro z
      change (NativeTorusWeights.nativePole k, (upperRemainingAssembly edge s z) (edge, b)) =
        (NativeTorusWeights.nativePole k, anchor.val (edge, b))
      cases b <;>
        simp only [upperRemainingAssembly, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
          assembleC, assemble_selected_false, assemble_selected_true, anchor]
    have hp (b k : Bool) :
        TopPair.singularHomologyMap F Zₘ 2 ≫ stagePoleDegree s edge hs b k = 0 := by
      rw [stagePoleDegree, ← Category.assoc, ← TopPair.singularHomologyMap_comp,
        hzero (stagePolePairMap s edge hs b k) (hc b k), Limits.zero_comp]
    have hv (b k : Bool) :
        stagePoleDegree s edge hs b k (TopPair.singularHomologyMap F Zₘ 2 B) = 0 :=
      ConcreteCategory.congr_hom (hp b k) B
    erw [stageDegrees, ModuleCat.ofHom_apply, LinearMap.pi_apply, dite_eq_right hs]
    change stagePoleDegree s edge hs false false (TopPair.singularHomologyMap F Zₘ 2 B) +
      stagePoleDegree s edge hs false true (TopPair.singularHomologyMap F Zₘ 2 B) +
      stagePoleDegree s edge hs true false (TopPair.singularHomologyMap F Zₘ 2 B) +
      stagePoleDegree s edge hs true true (TopPair.singularHomologyMap F Zₘ 2 B) = 0
    rw [hv, hv, hv, hv]
    norm_num

/-- The original total upper degree is the complete trace half-Maslov
plus precisely the original remaining-stage total degree. -/
theorem actualUpperDegrees_sum (hsmall : R < 1 / 8)
    (B : ↥((actualUpperPair edge hR s).singularHomology Zₘ 2)) :
    (∑ e : E, actualUpperDegrees edge hR hsmall s B e) =
      cylindricalTraceHalfMaslov hR hsmall
        (TopPair.singularHomologyMap (upperTraceProjection edge hR s) Zₘ 2 B) +
      ∑ e : E, stageDegrees s
        (TopPair.singularHomologyMap (upperRemainingPair edge hR s) Zₘ 2 B) e := by
  let d := cylindricalTraceHalfMaslov hR hsmall
    (TopPair.singularHomologyMap (upperTraceProjection edge hR s) Zₘ 2 B)
  let q := stageDegrees s
    (TopPair.singularHomologyMap (upperRemainingPair edge hR s) Zₘ 2 B)
  have hq : q edge = 0 := upperRemainingPair_selected_degree_zero edge hR s B
  have he (e : E) : actualUpperDegrees edge hR hsmall s B e =
      (if e = edge then d else 0) + q e := by
    by_cases h : e = edge
    · subst e
      rw [actualUpperDegrees_selected, ite_eq_left rfl, hq, add_zero]
    · rw [actualUpperDegrees_remaining edge hR hsmall s B e h, ite_eq_right h, zero_add]
  calc
    _ = ∑ e : E, ((if e = edge then d else 0) + q e) :=
      Finset.sum_congr rfl fun e _ ↦ he e
    _ = d + ∑ e : E, q e := by rw [Finset.sum_add_distrib]; simp

end JainFirst.Unconditional.ContinuationCollaredAreaDegree
