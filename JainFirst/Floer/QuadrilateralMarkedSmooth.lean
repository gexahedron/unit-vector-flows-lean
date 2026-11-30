module

public import JainFirst.Floer.QuadrilateralBlendedSmooth
public import JainFirst.Floer.StableDescentNormalizedIdentity
public import JainFirst.Floer.StablePerturbationDescentSmooth
public import JainFirst.NativeInterface.V2.StableNormalizationSmooth
import all JainFirst.Floer.TwoInputFloerGeometry
import all JainFirst.Floer.QuadrilateralBlendedSmooth

/-! Smoothness of the same quadrilateral perturbations in arbitrary marked disc representatives. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} {m : ℕ}

variable (P : O → O → StripData form) (Z : Fin 4 → O)
  (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
  (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)

private def quadrilateralDescended (e : PolygonDomain 3) : PolygonData e form :=
  descendStablePolygonData (by decide : 2 ≤ 3) (twoInputBlendedNormalizedPolygonData P Z J hJ) e

private theorem smoothTwoInputFloerGeometry_nonNormalized (e : PolygonDomain 3)
    (he : e ∉ NormalizedDomain 3) :
    (smoothTwoInputFloerGeometry P J hJ degree).polygonData 3 Z e = quadrilateralDescended P Z J hJ e := by
  unfold smoothTwoInputFloerGeometry twoInputFloerGeometry twoInputPolygonFamily
  change twoInputQuadrilateralPolygonData P Z J hJ (twoInputBlendedNormalizedPolygonData P Z J hJ) e = _
  unfold twoInputQuadrilateralPolygonData
  rw [dite_eq_right he]
  unfold quadrilateralDescended
  exact congrArg (fun Q : ∀ d : NormalizedDomain 3, PolygonData d.val form ↦
    descendStablePolygonData (by decide : 2 ≤ 3) Q e)
    (funext (twoInputNormalizedPolygonData_blended P Z J hJ))

private theorem smoothTwoInputFloerGeometry_physicalDescent (e : PolygonDomain 3) :
    let G := (smoothTwoInputFloerGeometry P J hJ degree).polygonData 3 Z e
    let D := quadrilateralDescended P Z J hJ e
    (∀ z ∈ closedDisc, ∀ (x : M) (v : ℂ), G.hamiltonianForm z x v = D.hamiltonianForm z x v) ∧
    (∀ z ∈ closedDisc, G.complexStructure z = D.complexStructure z) ∧
    ∀ i : Fin 4, EqOn (G.endChart i).toFun (D.endChart i).toFun (endHalfStrip (decide (i = 0))) := by
  dsimp only
  by_cases he : e ∈ NormalizedDomain 3
  · let d : NormalizedDomain 3 := ⟨e, he⟩
    change ((∀ z ∈ closedDisc, ∀ x v,
      ((smoothTwoInputFloerGeometry P J hJ degree).polygonData 3 Z d.val).hamiltonianForm z x v =
        (quadrilateralDescended P Z J hJ d.val).hamiltonianForm z x v)) ∧ _
    rw [smoothTwoInputFloerGeometry_quadrilateral]
    unfold quadrilateralDescended
    exact ⟨fun _ hz x v ↦ (descendStablePolygonData_normalized_form _ _ d hz x v).symm,
      fun _ hz ↦ (descendStablePolygonData_normalized_structure _ _ d hz).symm,
      fun i ↦ (descendStablePolygonData_normalized_chart _ _ d i).symm⟩
  · rw [smoothTwoInputFloerGeometry_nonNormalized P Z J hJ degree e he]
    exact ⟨fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Smooth dependence of the actual coefficients, target structures and end charts for
an arbitrary smooth family of marked quadrilateral domains. -/
theorem smoothTwoInputFloerGeometry_markedQuadrilateral_family_smooth
    {d : (Fin m → ℝ) → PolygonDomain 3} {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) :
    let D := fun e ↦ (smoothTwoInputFloerGeometry P J hJ degree).polygonData 3 Z e
    let S : Set ((Fin m → ℝ) × ℂ × M) := {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).surface}
    ContMDiffOn ((𝓘(ℝ, Fin m → ℝ)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun p ↦ (D (d p.1)).hamiltonianReal p.2.1 p.2.2) S ∧
    ContMDiffOn ((𝓘(ℝ, Fin m → ℝ)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun p ↦ (D (d p.1)).hamiltonianImag p.2.1 p.2.2) S ∧
    ContMDiffOn ((𝓘(ℝ, Fin m → ℝ)).prod ((𝓘(ℝ, ℂ)).prod I))
      (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2.2
        (((D (d p.1)).complexStructure p.2.1).toEndomorphism p.2.2)) S ∧
    ∀ i : Fin 4, ContDiffOn ℝ ∞
      (fun p : (Fin m → ℝ) × (ℝ × ℝ) ↦ ((D (d p.1)).endChart i).toFun p.2)
      (U ×ˢ endHalfStrip (decide (i = 0))) := by
  let N := fun a ↦ stableNormalizedDomain (by decide : 2 ≤ 3) (d a)
  let B := twoInputBlendedNormalizedPolygonData P Z J hJ
  have hD : ContDiffOn ℝ ∞ (fun a ↦ (N a).val.angle 2) U :=
    (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 2).comp_contDiffOn (stableNormalizedDomain_contDiffOn (by decide) hd)
  have hF := twoInputBlendedNormalizedPolygonData_form_family_smooth P Z J hJ hU hD
  have hE := twoInputBlendedNormalizedPolygonData_end_family_smooth P Z J hJ hU hD
  have h := descendStablePolygonData_family_smooth (by decide : 2 ≤ 3) B hd (by
    refine ⟨?_, ?_, ?_, hE⟩
    · simpa only [PolygonData.hamiltonianForm_apply, Complex.one_re, Complex.one_im, one_mul, zero_mul, add_zero]
        using hF (1 : ℂ)
    · simpa only [PolygonData.hamiltonianForm_apply, Complex.I_re, Complex.I_im, one_mul, zero_mul, zero_add]
        using hF Complex.I
    · simp only [B, twoInputBlendedNormalizedPolygonData_structure]
      exact J.toEndomorphism.contMDiff.comp_contMDiffOn (contMDiff_snd.comp contMDiff_snd).contMDiffOn)
  dsimp only at h ⊢
  refine ⟨h.1.congr ?_, h.2.1.congr ?_, h.2.2.1.congr ?_, fun i ↦ (h.2.2.2 i).congr ?_⟩
  · intro p hp
    have he := (smoothTwoInputFloerGeometry_physicalDescent P Z J hJ degree (d p.1)).1
      p.2.1 hp.2.1 p.2.2 (1 : ℂ)
    simpa only [quadrilateralDescended, PolygonData.hamiltonianForm_apply, Complex.one_re, Complex.one_im,
      one_mul, zero_mul, add_zero] using he
  · intro p hp
    have he := (smoothTwoInputFloerGeometry_physicalDescent P Z J hJ degree (d p.1)).1
      p.2.1 hp.2.1 p.2.2 Complex.I
    simpa only [quadrilateralDescended, PolygonData.hamiltonianForm_apply, Complex.I_re, Complex.I_im,
      one_mul, zero_mul, zero_add] using he
  · intro p hp
    have he := (smoothTwoInputFloerGeometry_physicalDescent P Z J hJ degree (d p.1)).2.1 p.2.1 hp.2.1
    rw [he, quadrilateralDescended]
  · intro p hp
    exact (smoothTwoInputFloerGeometry_physicalDescent P Z J hJ degree (d p.1)).2.2 i hp.2

end JainFirst.NativeInterface.V2
