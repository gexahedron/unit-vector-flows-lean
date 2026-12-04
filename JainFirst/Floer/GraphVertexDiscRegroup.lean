module

public import JainFirst.Floer.GraphDiscRegroupTube
public import JainFirst.Floer.V4.Cards.PotentialVertexGeometry
import all JainFirst.Floer.V4.Cards.PotentialVertexGeometry

/-! Literal vertex grouping of the original dart manifold and tangent model. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 140000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "ι" => Floer.V4.vertexDartEquiv G φ
local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ triangleModel)
local notation "Iₛ" => sphereProductModel (Dart E)

/-- The actual incidence enumeration, keeping each trine in its original
three-coordinate order. -/
def graphVertexRegroupEquiv (A : Type) : (Dart E → A) ≃ (V → A × A × A) where
  toFun x v := (x (ι (v, 0)), x (ι (v, 1)), x (ι (v, 2)))
  invFun x d := ![(x ((ι).symm d).1).1, (x ((ι).symm d).1).2.1,
    (x ((ι).symm d).1).2.2] ((ι).symm d).2
  left_inv x := by
    funext d
    obtain ⟨⟨v, i⟩, rfl⟩ := (ι).surjective d
    simp only [Equiv.symm_apply_apply]
    fin_cases i <;> rfl
  right_inv x := by
    funext v
    simp only [Equiv.symm_apply_apply]
    rfl

/-- The original sup-norm tangent model is regrouped isometrically. -/
def graphVertexRegroupLinear : (Dart E → F) ≃ₗᵢ[ℝ] (V → F × F × F) where
  toEquiv := graphVertexRegroupEquiv G φ F
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
      intro v
      exact max_le (norm_le_pi_norm x (ι (v, 0)))
        (max_le (norm_le_pi_norm x (ι (v, 1))) (norm_le_pi_norm x (ι (v, 2))))
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro d
      obtain ⟨⟨v, i⟩, rfl⟩ := (ι).surjective d
      have h := norm_le_pi_norm (graphVertexRegroupEquiv G φ F x) v
      fin_cases i
      · exact (le_max_left _ _).trans h
      · exact ((le_max_left _ _).trans (le_max_right _ _)).trans h
      · exact ((le_max_right _ _).trans (le_max_right _ _)).trans h

/-- The original ambient dart manifold and the entire vertex product are
related by the very same incidence regrouping. -/
def graphVertexRegroupDiffeomorph :
    (Dart E → UnitSphere) ≃ₘ⟮Iₛ, Iᵥ⟯ (V → TrineProduct) where
  toEquiv := graphVertexRegroupEquiv G φ UnitSphere
  contMDiff_toFun := by
    apply contMDiff_pi_iff.2
    intro v
    exact contMDiff_apply.prodMk (contMDiff_apply.prodMk contMDiff_apply)
  contMDiff_invFun := by
    apply contMDiff_pi_iff.2
    intro d
    change ContMDiff Iᵥ (𝓡 2) ∞ (fun x : V → TrineProduct ↦
      ![(x ((ι).symm d).1).1, (x ((ι).symm d).1).2.1,
        (x ((ι).symm d).1).2.2] ((ι).symm d).2)
    generalize hi : ((ι).symm d).2 = i
    fin_cases i
    · exact contMDiff_fst.comp contMDiff_apply
    · exact (contMDiff_fst.comp contMDiff_snd).comp contMDiff_apply
    · exact (contMDiff_snd.comp contMDiff_snd).comp contMDiff_apply

/-- The derivative of the actual manifold regrouping is exactly the
linear map used on the completed raw slots. -/
theorem graphVertexRegroup_mfderiv (x : Dart E → UnitSphere) :
    mfderiv Iₛ Iᵥ (graphVertexRegroupDiffeomorph G φ) x =
      (graphVertexRegroupLinear G φ).toContinuousLinearEquiv.toContinuousLinearMap := by
  let A (v : V) : (Dart E → F) →L[ℝ] F × F × F :=
    (ContinuousLinearMap.proj (ι (v, 0))).prod
      ((ContinuousLinearMap.proj (ι (v, 1))).prod (ContinuousLinearMap.proj (ι (v, 2))))
  have h : HasMFDerivAt Iₛ Iᵥ (graphVertexRegroupDiffeomorph G φ) x
      (ContinuousLinearMap.pi A) := by
    apply TauCeti.hasMFDerivAt_pi
    intro v
    exact (TauCeti.hasMFDerivAt_apply (I := fun _ : Dart E ↦ 𝓡 2) (ι (v, 0)) x).prodMk
      ((TauCeti.hasMFDerivAt_apply (I := fun _ : Dart E ↦ 𝓡 2) (ι (v, 1)) x).prodMk
        (TauCeti.hasMFDerivAt_apply (I := fun _ : Dart E ↦ 𝓡 2) (ι (v, 2)) x))
  exact h.mfderiv.trans (by ext u v <;> rfl)

/-- Regrouping the literal original insertion fixes every inactive vertex
and places the same active trine map in the selected vertex. -/
theorem graphVertexRegroup_originalInsertion [DecidableEq V] (v : V)
    (p : G.vertexConstraint) (x : TrineProduct) :
    graphVertexRegroupDiffeomorph G φ ((TopPair.Hom.fst (G.vertexBraneFactor φ v p)) x) =
      Function.update (fun w ↦ (vertexEvaluationPoint G φ p w).val) v x := by
  funext w
  by_cases hw : w = v
  · subst w
    rw [Function.update_self]
    change ((TopPair.Hom.fst (G.vertexBraneFactor φ v p)) x (φ v 0).val,
      (TopPair.Hom.fst (G.vertexBraneFactor φ v p)) x (φ v 1).val,
      (TopPair.Hom.fst (G.vertexBraneFactor φ v p)) x (φ v 2).val) = x
    simp only [factor_apply, trineSphereProjection_apply]
    rfl
  · rw [Function.update_of_ne hw]
    change ((TopPair.Hom.fst (G.vertexBraneFactor φ v p)) x (φ w 0).val,
      (TopPair.Hom.fst (G.vertexBraneFactor φ v p)) x (φ w 1).val,
      (TopPair.Hom.fst (G.vertexBraneFactor φ v p)) x (φ w 2).val) = _
    simp only [factor_apply_other G φ v p x _
      (show G.vertex (φ w 0).val ≠ v by simpa only [(φ w 0).property] using hw),
      factor_apply_other G φ v p x _
      (show G.vertex (φ w 1).val ≠ v by simpa only [(φ w 1).property] using hw),
      factor_apply_other G φ v p x _
      (show G.vertex (φ w 2).val ≠ v by simpa only [(φ w 2).property] using hw)]
    rfl

end JainFirst.NativeInterface.V2
