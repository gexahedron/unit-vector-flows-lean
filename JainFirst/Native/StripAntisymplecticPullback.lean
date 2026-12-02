module

public import JainFirst.Native.StripReversalBetweenData
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# The transported datum for native strip reversal

The negative pullback of a smooth compatible family by an anti-symplectic
involution is constructed as an actual smooth compatible family. Together
with an odd Hamiltonian it gives the two-data strip reversal without assuming
an anti-invariant almost-complex structure or a transported-family identity.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual smooth family `-ρ*J`, with the time parameter unchanged. -/
def antiPullbackFamily (ρ : M ≃ₘ⟮I, I⟯ M)
    (J : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ) ℝ ⊤) :
    ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ) ℝ ⊤ :=
  ContMDiffAlmostComplexStructureFamily.ofContMDiff
    (fun q ↦ (ContMDiffAlmostComplexStructure.pullback ρ ((-J).freeze q.1)
      (by simp)).toEndomorphism q.2)
    (ContMDiffAlmostComplexStructure.contMDiff_pullback_family ρ (by simp)
      (J := fun t ↦ (-J).freeze t) (by
        simpa only [ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply] using
          (-J).contMDiff))
    (fun q v ↦ (ContMDiffAlmostComplexStructure.pullback ρ ((-J).freeze q.1)
      (by simp)).apply_apply q.2 v)

/-- The defining covariance follows from the actual pullback formula. -/
theorem mfderiv_antiPullbackFamily (ρ : M ≃ₘ⟮I, I⟯ M)
    (J : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ) ℝ ⊤)
    (t : ℝ) (x : M) (v : TangentSpace I x) :
    mfderiv I I ρ x ((antiPullbackFamily ρ J).tangentEndomorphism (t, x) v) =
      -J.tangentEndomorphism (t, ρ x) (mfderiv I I ρ x v) := by
  change mfderiv I I ρ x
    ((ContMDiffAlmostComplexStructure.pullback ρ ((-J).freeze t) (by simp)).toEndomorphism x v) = _
  have h := ContMDiffAlmostComplexStructure.mfderiv_pullback_apply
    ρ ((-J).freeze t) (by simp) x v
  exact h

/-- Where a family already has the local anti-invariance identity, its
transport agrees with it pointwise. -/
theorem antiPullbackFamily_eq_at (ρ : M ≃ₘ⟮I, I⟯ M)
    (J : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ) ℝ ⊤)
    (t : ℝ) (x : M)
    (hJ : ∀ v : TangentSpace I x,
      J.tangentEndomorphism (t, ρ x) (mfderiv I I ρ x v) =
        -mfderiv I I ρ x (J.tangentEndomorphism (t, x) v))
    (v : TangentSpace I x) :
    (antiPullbackFamily ρ J).tangentEndomorphism (t, x) v =
      J.tangentEndomorphism (t, x) v := by
  apply (ρ.isInvertible_mfderiv (x := x) (by simp)).injective
  rw [mfderiv_antiPullbackFamily, hJ, neg_neg]

variable {form : SmoothTwoForm I M}

/-- Negative pullback by an anti-symplectic diffeomorphism preserves all
compatibility properties of the actual native datum. -/
def StripData.antiPullback (D : StripData form) (ρ : M ≃ₘ⟮I, I⟯ M)
    (hform : ∀ (x : M) (v w : TangentSpace I x),
      form.eval₂ (ρ x) (mfderiv I I ρ x v) (mfderiv I I ρ x w) = -form.eval₂ x v w) :
    StripData form where
  hamiltonian := D.hamiltonian
  complexStructure := antiPullbackFamily ρ D.complexStructure
  tame t x v hv := by
    have he := hform x v ((antiPullbackFamily ρ D.complexStructure).tangentEndomorphism (t, x) v)
    rw [mfderiv_antiPullbackFamily, SmoothBundleForm.eval₂_neg_right] at he
    rw [neg_injective he.symm]
    have hne : mfderiv I I ρ x v ≠ 0 := by
      intro hz
      apply hv
      apply (ρ.isInvertible_mfderiv (x := x) (by simp)).injective
      simpa only [map_zero] using hz
    exact D.tame t (ρ x) (mfderiv I I ρ x v) hne
  invariant t x v w := by
    have he := hform x
      ((antiPullbackFamily ρ D.complexStructure).tangentEndomorphism (t, x) v)
      ((antiPullbackFamily ρ D.complexStructure).tangentEndomorphism (t, x) w)
    rw [mfderiv_antiPullbackFamily, mfderiv_antiPullbackFamily,
      SmoothBundleForm.eval₂_neg_left, SmoothBundleForm.eval₂_neg_right, neg_neg,
      D.invariant, hform] at he
    exact neg_injective he.symm

@[simp] theorem StripData.antiPullback_hamiltonian (D : StripData form)
    (ρ : M ≃ₘ⟮I, I⟯ M)
    (hform : ∀ (x : M) (v w : TangentSpace I x),
      form.eval₂ (ρ x) (mfderiv I I ρ x v) (mfderiv I I ρ x w) = -form.eval₂ x v w) :
    (D.antiPullback ρ hform).hamiltonian = D.hamiltonian := rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem mfderiv_involutive_twice (ρ : M ≃ₘ⟮I, I⟯ M) (hρ : Involutive ρ)
    (x : M) (v : TangentSpace I x) :
    mfderiv I I ρ (ρ x) (mfderiv I I ρ x v) = v := by
  have he : ρ ∘ ρ = id := funext hρ
  have hm := mfderiv_comp_apply x
    (ρ.contMDiff.mdifferentiableAt (by simp))
    (ρ.contMDiff.mdifferentiableAt (by simp)) v
  rw [he, mfderiv_id] at hm
  exact hm.symm

/-- For an involution the constructed family has the covariance needed for
reversal from `J` to `-ρ*J`. This is a conclusion, not an input. -/
theorem antiPullbackFamily_antiComplex (ρ : M ≃ₘ⟮I, I⟯ M) (hρ : Involutive ρ)
    (J : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ) ℝ ⊤)
    (t : ℝ) (x : M) (v : TangentSpace I x) :
    (antiPullbackFamily ρ J).tangentEndomorphism (t, ρ x) (mfderiv I I ρ x v) =
      -mfderiv I I ρ x (J.tangentEndomorphism (t, x) v) := by
  let dρ (p : M) : E →L[ℝ] E := mfderiv I I ρ p
  let j (p : M) : E →L[ℝ] E := J.tangentEndomorphism (t, p)
  let j' (p : M) : E →L[ℝ] E := (antiPullbackFamily ρ J).tangentEndomorphism (t, p)
  have hd (p : M) (w : E) : dρ (ρ p) (dρ p w) = w :=
    mfderiv_involutive_twice ρ hρ p w
  apply (ρ.isInvertible_mfderiv (x := ρ x) (by simp)).injective
  change dρ (ρ x) (j' (ρ x) (dρ x v)) = dρ (ρ x) (-dρ x (j x v))
  rw [map_neg, hd]
  have he := mfderiv_antiPullbackFamily ρ J t (ρ x) (dρ x v)
  change dρ (ρ x) (j' (ρ x) (dρ x v)) = -j (ρ (ρ x)) (dρ (ρ x) (dρ x v)) at he
  rw [hρ x, hd] at he
  exact he

/-- An arbitrary compatible datum with an odd Hamiltonian has a literal
reversal to its constructed transported datum. -/
def StripData.antiPullbackReversal (D : StripData form) (L₀ L₁ : Set M)
    (ρ : M ≃ₘ⟮I, I⟯ M) (hρ : Involutive ρ)
    (hlower : MapsTo ρ L₀ L₀) (hupper : MapsTo ρ L₁ L₁)
    (hform : ∀ (x : M) (v w : TangentSpace I x),
      form.eval₂ (ρ x) (mfderiv I I ρ x v) (mfderiv I I ρ x w) = -form.eval₂ x v w)
    (hodd : ∀ (t : ℝ) (x : M), D.hamiltonian (t, ρ x) = -D.hamiltonian (t, x)) :
    StripAntiEquivalence D (D.antiPullback ρ hform) L₀ L₁ :=
  StripAntiEquivalence.ofOddHamiltonian D (D.antiPullback ρ hform) L₀ L₁
    ⟨ρ, ρ.contMDiff⟩ hρ hlower hupper hform
    (antiPullbackFamily_antiComplex ρ hρ D.complexStructure) rfl hodd

end JainFirst.Floer
