module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscTupleRaw
public import JainFirst.Floer.RoundDiscHamiltonianTransportChart
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! Read the same slice and marked-zero quotient in the new native jet
coordinates. Fredholm/surjectivity/marked kernel evaluation are invariant
under the genuine continuous linear equivalences, not new assumptions. -/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 125000

variable {W W' Y Y' V V' : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

variable (S : W ≃L[ℝ] W') (L : Y ≃L[ℝ] Y') (f : W → Y) (s : W →L[ℝ] ℝ × ℝ)

/-- The actual new map of Banach states is conjugate to the old one. -/
@[expose] def roundTorusMovingHemisphereDiscTupleSection : W' → Y' := L ∘ f ∘ S.symm

/-- The original normalization is imposed on the same physical variations. -/
@[expose] def roundTorusMovingHemisphereDiscTupleSlice : W' →L[ℝ] ℝ × ℝ :=
  s.comp S.symm.toContinuousLinearMap

local notation "f'" => roundTorusMovingHemisphereDiscTupleSection S L f
local notation "s'" => roundTorusMovingHemisphereDiscTupleSlice S s

/-- The actual linear normalized slice is exactly pulled back. -/
@[expose] def roundTorusMovingHemisphereDiscTupleSliceInverse : (s').ker ≃L[ℝ] s.ker :=
  ContinuousLinearEquiv.ofSubmodules S.symm (s').ker s.ker (by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hx
      refine ⟨S x, ?_, S.symm_apply_apply x⟩
      change s (S.symm (S x)) = 0
      rw [S.symm_apply_apply]
      exact hx)

local notation "K" => roundTorusMovingHemisphereDiscTupleSliceInverse S s

@[simp] theorem roundTorusMovingHemisphereDiscTupleSliceInverse_val (x : (s').ker) :
    (K x).val = S.symm x.val := rfl

/-- The zero-subspace homeomorphism keeps the original topologies of the
actual nonlinear residual zeros in the actual normalized slice. -/
@[expose] def roundTorusMovingHemisphereDiscTupleZeroHomeomorph :
    {x : (s').ker // f' x.val = 0} ≃ₜ {x : s.ker // f x.val = 0} :=
  (K).toHomeomorph.subtype (fun x ↦ by
    change L (f (S.symm x.val)) = 0 ↔ f (K x).val = 0
    rw [roundTorusMovingHemisphereDiscTupleSliceInverse_val]
    exact ⟨fun h ↦ L.injective (h.trans L.map_zero.symm), fun h ↦ (congrArg L h).trans L.map_zero⟩)

@[simp] theorem roundTorusMovingHemisphereDiscTupleZeroHomeomorph_val
    (x : {x : (s').ker // f' x.val = 0}) :
    ((roundTorusMovingHemisphereDiscTupleZeroHomeomorph S L f s x).val).val = S.symm x.val.val := rfl

private theorem conjugate_hasFDerivAt {g : W → Y} {D : W →L[ℝ] Y} (h : HasFDerivAt g D 0) :
    HasFDerivAt (L ∘ g ∘ S.symm) (L.toContinuousLinearMap.comp (D.comp S.symm.toContinuousLinearMap)) 0 := by
  have h₀ : HasFDerivAt g D (S.symm 0) := by simpa only [map_zero] using h
  exact L.toContinuousLinearMap.hasFDerivAt.comp 0 (h₀.comp 0 S.symm.toContinuousLinearMap.hasFDerivAt)

/-- Both actual derivatives, conformal kernel directions, exact Fredholm
indices, and the evaluation on the actual sliced kernel are preserved. -/
theorem roundTorusMovingHemisphereDiscTuple_operators (e : V ≃L[ℝ] V') (v : s.ker → V)
    (n : ℕ) (o₀ o₁ : W)
    (hf : HasFDerivAt f (fderiv ℝ f 0) 0) (hv : HasFDerivAt v (fderiv ℝ v 0) 0)
    (h₀ : fderiv ℝ f 0 o₀ = 0) (h₁ : fderiv ℝ f 0 o₁ = 0)
    (hF : (fderiv ℝ f 0).IsFredholm) (hI : (fderiv ℝ f 0).index = n + 2)
    (hSF : ((fderiv ℝ f 0).comp s.ker.subtypeL).IsFredholm)
    (hSI : ((fderiv ℝ f 0).comp s.ker.subtypeL).index = n)
    (hS : Surjective ((fderiv ℝ f 0).comp s.ker.subtypeL))
    (hE : ∀ a : V, ∃ x : s.ker, ((fderiv ℝ f 0).comp s.ker.subtypeL) x = 0 ∧ fderiv ℝ v 0 x = a) :
    let v' : (s').ker → V' := e ∘ v ∘ K
    let F' := fderiv ℝ f' 0
    let A' := F'.comp (s').ker.subtypeL
    HasFDerivAt f' F' 0 ∧ HasFDerivAt v' (fderiv ℝ v' 0) 0 ∧
      F' (S o₀) = 0 ∧ F' (S o₁) = 0 ∧ F'.IsFredholm ∧ F'.index = n + 2 ∧
      A'.IsFredholm ∧ A'.index = n ∧ Surjective A' ∧
      ∀ a : V', ∃ x : (s').ker, A' x = 0 ∧ fderiv ℝ v' 0 x = a := by
  dsimp only
  let D := fderiv ℝ f 0
  let A := D.comp s.ker.subtypeL
  let v' : (s').ker → V' := e ∘ v ∘ K
  have hd := conjugate_hasFDerivAt S L hf
  have he := conjugate_hasFDerivAt (K).symm e hv
  have hD : fderiv ℝ f' 0 = L.toContinuousLinearMap.comp (D.comp S.symm.toContinuousLinearMap) := hd.fderiv
  have hV : fderiv ℝ v' 0 = e.toContinuousLinearMap.comp
      ((fderiv ℝ v 0).comp (K).toContinuousLinearMap) := he.fderiv
  have hA : (fderiv ℝ f' 0).comp (s').ker.subtypeL =
      L.toContinuousLinearMap.comp (A.comp (K).toContinuousLinearMap) := by
    rw [hD]
    ext x
    rfl
  have ho (o : W) (ho₀ : D o = 0) : fderiv ℝ f' 0 (S o) = 0 := by
    rw [hD]
    change L (D (S.symm (S o))) = 0
    rw [S.symm_apply_apply, ho₀, map_zero]
  refine ⟨hD.symm ▸ hd, hV.symm ▸ he, ho o₀ h₀, ho o₁ h₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hD]
    exact (hF.comp_equiv S.symm).equiv_comp L
  · rw [hD, ContinuousLinearMap.index_equiv_comp, ContinuousLinearMap.index_comp_equiv]
    exact hI
  · rw [hA]
    exact (hSF.comp_equiv K).equiv_comp L
  · rw [hA, ContinuousLinearMap.index_equiv_comp, ContinuousLinearMap.index_comp_equiv]
    exact hSI
  · rw [hA]
    exact L.surjective.comp (hS.comp (K).surjective)
  · intro a
    obtain ⟨a₀, rfl⟩ := e.surjective a
    obtain ⟨x, hx, hr⟩ := hE a₀
    refine ⟨(K).symm x, ?_, ?_⟩
    · rw [hA]
      change L (A (K ((K).symm x))) = 0
      rw [ContinuousLinearEquiv.apply_symm_apply, hx, map_zero]
    · change fderiv ℝ v' 0 ((K).symm x) = e a₀
      rw [hV]
      change e (fderiv ℝ v 0 (K ((K).symm x))) = e a₀
      rw [ContinuousLinearEquiv.apply_symm_apply, hr]

end JainFirst.NativeInterface.V2
