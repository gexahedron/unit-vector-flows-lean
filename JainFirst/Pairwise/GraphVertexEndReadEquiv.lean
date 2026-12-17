module

public import JainFirst.Pairwise.GraphVertexProductEndOperator
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The exact native dart fibre is continuously linearly equivalent to
its ordered local trine blocks. The equivalence is not asserted to preserve
the block-sum norm or the norm chosen by any local spectral frame. -/

public noncomputable section

open Function TauCeti
open scoped Manifold

namespace JainFirst.Pairwise.GraphCoefficients

open JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "e" => JainFirst.Unconditional.PSS.vertexDartEquiv G φ
local notation "U₂" => EuclideanSpace ℝ (Fin 2)
local notation "W" => (Dart E → U₂)
local notation "Z" => (U₂ × (U₂ × U₂))

private def trineEndCoord (i : Fin 3) : Z →L[ℝ] U₂ :=
  Fin.cases (ContinuousLinearMap.fst ℝ U₂ (U₂ × U₂))
    (Fin.cases ((ContinuousLinearMap.fst ℝ U₂ U₂).comp (ContinuousLinearMap.snd ℝ U₂ (U₂ × U₂)))
      (fun _ ↦ (ContinuousLinearMap.snd ℝ U₂ U₂).comp (ContinuousLinearMap.snd ℝ U₂ (U₂ × U₂)))) i

private def assembleVertexEnd (v : V → Z) : W := fun d ↦
  trineEndCoord ((e).symm d).2 (v ((e).symm d).1)

private def assembleVertexEndL : (V → Z) →L[ℝ] W :=
  ContinuousLinearMap.pi fun d ↦ (trineEndCoord ((e).symm d).2).comp
    (ContinuousLinearMap.proj ((e).symm d).1)

omit [Fintype V] [Fintype E] in
private theorem assembleVertexEndL_apply (z : V → Z) : assembleVertexEndL G φ z = assembleVertexEnd G φ z := rfl

/-- Bounded reindexing between the original dart fibre and ordered local
trine tangent blocks. Both directions are the literal coordinate maps. -/
def vertexEndReadEquiv : W ≃L[ℝ] (V → Z) :=
  ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.pi (vertexEndRead G φ))
    (assembleVertexEndL G φ)
    (by
      intro w
      funext d
      obtain ⟨⟨v,i⟩,rfl⟩ := (e).surjective d
      rw [assembleVertexEndL_apply]
      change trineEndCoord ((e).symm (e ⟨v,i⟩)).2
        (vertexEndRead G φ ((e).symm (e ⟨v,i⟩)).1 w) = w (e ⟨v,i⟩)
      simp only [Equiv.symm_apply_apply]
      fin_cases i <;> rfl)
    (by
      intro z
      funext v
      change vertexEndRead G φ v (assembleVertexEndL G φ z) = z v
      rw [assembleVertexEndL_apply, vertexEndRead_apply]
      simp only [assembleVertexEnd, Equiv.symm_apply_apply]
      rfl)

omit [Fintype V] [Fintype E] in
theorem vertexEndReadEquiv_apply (w : W) (v : V) :
    vertexEndReadEquiv G φ w v = vertexEndRead G φ v w := by
  unfold vertexEndReadEquiv
  rfl

end JainFirst.Pairwise.GraphCoefficients

/-- info: 'JainFirst.Pairwise.GraphCoefficients.vertexEndReadEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.vertexEndReadEquiv

/-- info: 'JainFirst.Pairwise.GraphCoefficients.vertexEndReadEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.vertexEndReadEquiv_apply
