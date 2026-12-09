module

public import JainFirst.Native.NativeCompatibleDirections
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
import all TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Four-companion averaging of native compatible fields

Differential pullback acts on the actual tangent endomorphism bundle. Two
commuting involutions therefore give a four-term sum of compatible Cayley
directions. The sum retains the original field wherever the other three
terms vanish. This normalization is useful for localized parameter tests.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

local notation "End" => E →L[ℝ] E
local notation "Time" => ℝ × M
local notation "EndAt" x:max => TangentSpace I x →L[ℝ] TangentSpace I x
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I

/-- Pull back a time-dependent native tangent endomorphism by a fixed
diffeomorphism, leaving strip time unchanged. -/
def nativeEndPullback (g : M ≃ₘ⟮I, I⟯ M) (C : (∀ q : Time, EndAt q.2)) (q : Time) : EndAt q.2 :=
  (mfderiv I I g q.2).inverse.comp ((C (q.1, g q.2)).comp (mfderiv I I g q.2))

theorem mfderiv_nativeEndPullback (g : M ≃ₘ⟮I, I⟯ M) (C : (∀ q : Time, EndAt q.2))
    (q : Time) (v : E) :
    mfderiv I I g q.2 (nativeEndPullback g C q v) =
      C (q.1, g q.2) (mfderiv I I g q.2 v) := by
  exact (g.isInvertible_mfderiv (x := q.2) (by simp)).self_apply_inverse _

@[simp] theorem nativeEndPullback_zero (g : M ≃ₘ⟮I, I⟯ M) :
    nativeEndPullback g (0 : (∀ q : Time, EndAt q.2)) = 0 := by
  funext q
  ext v
  simp [nativeEndPullback]

theorem nativeEndPullback_add (g : M ≃ₘ⟮I, I⟯ M) (C D : (∀ q : Time, EndAt q.2)) :
    nativeEndPullback g (C + D) = nativeEndPullback g C + nativeEndPullback g D := by
  funext q
  ext v
  simp [nativeEndPullback]

theorem nativeEndPullback_smul (g : M ≃ₘ⟮I, I⟯ M) (a : ℝ) (C : (∀ q : Time, EndAt q.2)) :
    nativeEndPullback g (a • C) = a • nativeEndPullback g C := by
  funext q
  ext v
  simp [nativeEndPullback]

/-- Vanishing is read at the actual companion point. -/
theorem nativeEndPullback_eq_zero (g : M ≃ₘ⟮I, I⟯ M) (C : (∀ q : Time, EndAt q.2))
    (q : Time) (hC : C (q.1, g q.2) = 0) : nativeEndPullback g C q = 0 := by
  ext v
  simp [nativeEndPullback, hC]

/-- Differential pullback preserves joint smoothness on the actual tangent
bundle; the statement is not coordinatewise smoothness in a fixed chart. -/
theorem contMDiff_nativeEndPullback [FiniteDimensional ℝ E] [IsManifold I ∞ M] (g : M ≃ₘ⟮I, I⟯ M) (C : (∀ q : Time, EndAt q.2))
    (hC : ContMDiff Iₜ (I.prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2 (C q))) :
    ContMDiff Iₜ (I.prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        (nativeEndPullback g C q)) := by
  rw [TauCeti.contMDiff_hom_bundle_prod_iff]
  have hC' := (TauCeti.contMDiff_hom_bundle_prod_iff C).1 hC
  have ht := g.contMDiff.contMDiff_tangentMap (m := (∞ : ℕ∞ω)) (by simp)
  have hti := g.symm.contMDiff.contMDiff_tangentMap (m := (∞ : ℕ∞ω)) (by simp)
  refine (hti.comp (hC'.comp (contMDiff_fst.prodMk
    (ht.comp contMDiff_snd)))).congr fun p ↦ ?_
  exact (g.tangentMap_symm_mk (by simp) p.2.proj _).symm

private theorem mfderiv_involution (g : M ≃ₘ⟮I, I⟯ M) (hg : Involutive g)
    (x : M) (v : E) : mfderiv I I g (g x) (mfderiv I I g x v) = v := by
  have h := mfderiv_comp_apply x (g.contMDiff.mdifferentiableAt (by simp))
    (g.contMDiff.mdifferentiableAt (by simp)) v
  rw [show (g : M → M) ∘ g = id from funext hg, mfderiv_id] at h
  exact h.symm

/-- The native pullback by an involution is itself involutive. -/
theorem nativeEndPullback_twice (g : M ≃ₘ⟮I, I⟯ M) (hg : Involutive g)
    (C : (∀ q : Time, EndAt q.2)) : nativeEndPullback g (nativeEndPullback g C) = C := by
  funext q
  ext v
  apply (g.isInvertible_mfderiv (x := q.2) (by simp)).injective
  rw [mfderiv_nativeEndPullback]
  apply (g.isInvertible_mfderiv (x := g q.2) (by simp)).injective
  erw [mfderiv_nativeEndPullback g C (q.1, g q.2), mfderiv_involution g hg, hg,
    mfderiv_involution g hg]

private theorem mfderiv_commute (g h : M ≃ₘ⟮I, I⟯ M) (hgh : Function.Commute (g : M → M) (h : M → M))
    (x : M) (v : E) :
    mfderiv I I h (g x) (mfderiv I I g x v) =
      mfderiv I I g (h x) (mfderiv I I h x v) := by
  rw [← mfderiv_comp_apply x (h.contMDiff.mdifferentiableAt (by simp))
      (g.contMDiff.mdifferentiableAt (by simp)),
    ← mfderiv_comp_apply x (g.contMDiff.mdifferentiableAt (by simp))
      (h.contMDiff.mdifferentiableAt (by simp))]
  rw [show (h : M → M) ∘ g = (g : M → M) ∘ h from funext fun y ↦ (hgh y).symm]

/-- Commuting target diffeomorphisms induce commuting native pullbacks. -/
theorem nativeEndPullback_commute (g h : M ≃ₘ⟮I, I⟯ M) (hgh : Function.Commute (g : M → M) (h : M → M))
    (C : (∀ q : Time, EndAt q.2)) :
    nativeEndPullback g (nativeEndPullback h C) =
      nativeEndPullback h (nativeEndPullback g C) := by
  funext q
  ext v
  apply (g.isInvertible_mfderiv (x := q.2) (by simp)).injective
  apply (h.isInvertible_mfderiv (x := g q.2) (by simp)).injective
  erw [mfderiv_nativeEndPullback g (nativeEndPullback h C) q,
    mfderiv_nativeEndPullback h C (q.1, g q.2),
    mfderiv_commute g h hgh q.2 (nativeEndPullback h (nativeEndPullback g C) q v),
    mfderiv_nativeEndPullback h (nativeEndPullback g C) q,
    mfderiv_nativeEndPullback g C (q.1, h q.2),
    mfderiv_commute g h hgh, hgh q.2]

/-- The unnormalized four-companion sum. Local perturbations retain their
original size on a window whose three companions are disjoint from support. -/
def nativeKleinSum (g h : M ≃ₘ⟮I, I⟯ M) (C : (∀ q : Time, EndAt q.2)) : (∀ q : Time, EndAt q.2) :=
  C + nativeEndPullback g C + nativeEndPullback h C +
    nativeEndPullback g (nativeEndPullback h C)

theorem nativeKleinSum_invariant_left (g h : M ≃ₘ⟮I, I⟯ M)
    (hg : Involutive g) (C : (∀ q : Time, EndAt q.2)) :
    nativeEndPullback g (nativeKleinSum g h C) = nativeKleinSum g h C := by
  simp only [nativeKleinSum, nativeEndPullback_add, nativeEndPullback_twice g hg]
  abel

theorem nativeKleinSum_invariant_right (g h : M ≃ₘ⟮I, I⟯ M)
    (hh : Involutive h) (hgh : Function.Commute (g : M → M) (h : M → M)) (C : (∀ q : Time, EndAt q.2)) :
    nativeEndPullback h (nativeKleinSum g h C) = nativeKleinSum g h C := by
  simp only [nativeKleinSum, nativeEndPullback_add,
    nativeEndPullback_commute h g hgh.symm, nativeEndPullback_twice h hh]
  abel

/-- All three nontrivial orbit terms vanish under their literal pointwise
support conditions, so the sum exactly recovers the original field. -/
theorem nativeKleinSum_eq_of_companion_zero (g h : M ≃ₘ⟮I, I⟯ M)
    (C : (∀ q : Time, EndAt q.2)) (q : Time)
    (hg : C (q.1, g q.2) = 0) (hh : C (q.1, h q.2) = 0)
    (hgh : C (q.1, h (g q.2)) = 0) : nativeKleinSum g h C q = C q := by
  have hg' := nativeEndPullback_eq_zero g C q hg
  have hh' := nativeEndPullback_eq_zero h C q hh
  have hgh' := nativeEndPullback_eq_zero g (nativeEndPullback h C) q
    (nativeEndPullback_eq_zero h C (q.1, g q.2) hgh)
  simp only [nativeKleinSum, Pi.add_apply, hg', hh', hgh', add_zero]

theorem contMDiff_nativeKleinSum [FiniteDimensional ℝ E] [IsManifold I ∞ M] (g h : M ≃ₘ⟮I, I⟯ M) (C : (∀ q : Time, EndAt q.2))
    (hC : ContMDiff Iₜ (I.prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2 (C q))) :
    ContMDiff Iₜ (I.prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        (nativeKleinSum g h C q)) :=
  ((hC.add_sectionAlong (contMDiff_nativeEndPullback g C hC)).add_sectionAlong
    (contMDiff_nativeEndPullback h C hC)).add_sectionAlong
      (contMDiff_nativeEndPullback g (nativeEndPullback h C)
        (contMDiff_nativeEndPullback h C hC))

end JainFirst.Native.Slice.Block.F3
