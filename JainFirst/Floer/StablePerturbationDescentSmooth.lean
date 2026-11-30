module

public import JainFirst.Floer.StablePerturbationDescent
public import JainFirst.Floer.StableNormalizerFamily
import all JainFirst.Floer.StablePerturbationDescent
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
Smoothness of the actual data on a normalized family passes to every smooth
family of its marked representatives. This includes the pulled-back
Hamiltonian coefficients and the inverse-normalized end charts.
-/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n m : ℕ}

/-- Descent of a smooth family of normalized perturbations is jointly smooth. -/
theorem descendStablePolygonData_family_smooth (hn : 2 ≤ n)
    (P : ∀ a : NormalizedDomain n, PolygonData a.val form)
    {d : (Fin m → ℝ) → Domain n} {U : Set (Fin m → ℝ)}
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U)
    (hN :
      let N := fun a ↦ stableNormalizedDomain hn (d a)
      let S : Set ((Fin m → ℝ) × ℂ × M) := {p | p.1 ∈ U ∧ p.2.1 ∈ (N p.1).val.surface}
      ContMDiffOn ((𝓘(ℝ, Fin m → ℝ)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
        (fun p ↦ (P (N p.1)).hamiltonianReal p.2.1 p.2.2) S ∧
      ContMDiffOn ((𝓘(ℝ, Fin m → ℝ)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
        (fun p ↦ (P (N p.1)).hamiltonianImag p.2.1 p.2.2) S ∧
      ContMDiffOn ((𝓘(ℝ, Fin m → ℝ)).prod ((𝓘(ℝ, ℂ)).prod I))
        (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun p ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2.2
          (((P (N p.1)).complexStructure p.2.1).toEndomorphism p.2.2)) S ∧
      ∀ i : Fin (n + 1), ContDiffOn ℝ ∞
        (fun p : (Fin m → ℝ) × (ℝ × ℝ) ↦ ((P (N p.1)).endChart i).toFun p.2)
        (U ×ˢ endHalfStrip (decide (i = 0)))) :
    let S : Set ((Fin m → ℝ) × ℂ × M) := {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).surface}
    let D := fun a ↦ descendStablePolygonData hn P (d a)
    ContMDiffOn ((𝓘(ℝ, Fin m → ℝ)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun p ↦ (D p.1).hamiltonianReal p.2.1 p.2.2) S ∧
    ContMDiffOn ((𝓘(ℝ, Fin m → ℝ)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun p ↦ (D p.1).hamiltonianImag p.2.1 p.2.2) S ∧
    ContMDiffOn ((𝓘(ℝ, Fin m → ℝ)).prod ((𝓘(ℝ, ℂ)).prod I))
      (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2.2
        (((D p.1).complexStructure p.2.1).toEndomorphism p.2.2)) S ∧
    ∀ i : Fin (n + 1), ContDiffOn ℝ ∞
      (fun p : (Fin m → ℝ) × (ℝ × ℝ) ↦ ((D p.1).endChart i).toFun p.2)
      (U ×ˢ endHalfStrip (decide (i = 0))) := by
  dsimp only at hN ⊢
  obtain ⟨hNRe, hNIm, hNStr, hNEnds⟩ := hN
  let A := Fin m → ℝ
  let N := fun a ↦ stableNormalizedDomain hn (d a)
  let S : Set (A × ℂ × M) := {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).surface}
  let T : Set (A × ℂ × M) := {p | p.1 ∈ U ∧ p.2.1 ∈ (N p.1).val.surface}
  let Q := (𝓘(ℝ, A)).prod ((𝓘(ℝ, ℂ)).prod I)
  let proj : A × ℂ × M → A × ℂ := fun p ↦ (p.1, p.2.1)
  let F : A × ℂ × M → A × ℂ × M := fun p ↦
    (p.1, (stableNormalizer hn (d p.1)).toFun p.2.1, p.2.2)
  have hproj : ContMDiffOn Q 𝓘(ℝ, A × ℂ) ∞ proj S :=
    contMDiffOn_fst.prodMk_space ((contMDiff_fst.comp contMDiff_snd).contMDiffOn)
  have hprojM : MapsTo proj S (U ×ˢ closedDisc) := fun _ hp ↦ ⟨hp.1, hp.2.1⟩
  have hM : ContMDiffOn Q I ∞ (fun p : A × ℂ × M ↦ p.2.2) S :=
    (contMDiff_snd.comp contMDiff_snd).contMDiffOn
  have hnF : ContMDiffOn Q 𝓘(ℝ, ℂ) ∞
      (fun p : A × ℂ × M ↦ (stableNormalizer hn (d p.1)).toFun p.2.1) S :=
    (stableNormalizer_contDiffOn hn hd).contMDiffOn.comp hproj hprojM
  have hF : ContMDiffOn Q Q ∞ F S := contMDiffOn_fst.prodMk (hnF.prodMk hM)
  have hFmaps : MapsTo F S T := fun p hp ↦ ⟨hp.1,
    (d p.1).mapsTo_surface_of_punctures _ (stableNormalizer_puncture hn (d p.1)) hp.2⟩
  have hRe := hNRe.comp hF hFmaps
  have hIm := hNIm.comp hF hFmaps
  have hH (v : ℂ) : ContMDiffOn Q 𝓘(ℝ) ∞ (fun p : A × ℂ × M ↦
      (descendStablePolygonData hn P (d p.1)).hamiltonianForm p.2.1 p.2.2 v) S := by
    let w : A × ℂ → ℂ := fun p ↦ fderivWithin ℝ (stableNormalizer hn (d p.1)).toFun closedDisc p.2 v
    have hw : ContDiffOn ℝ ∞ w (U ×ˢ closedDisc) :=
      (stableNormalizer_fderivWithin_contDiffOn hn hd).clm_apply contDiffOn_const
    have hwRe := (Complex.reCLM.contDiff.comp_contDiffOn hw).contMDiffOn.comp hproj hprojM
    have hwIm := (Complex.imCLM.contDiff.comp_contDiffOn hw).contMDiffOn.comp hproj hprojM
    refine ((hwRe.mul hRe).add (hwIm.mul hIm)).congr fun p _ ↦ ?_
    rw [descendStablePolygonData, PolygonData.pullback_form_apply]
    simp [PolygonData.hamiltonianForm_apply, Function.comp_def, F, w, proj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [PolygonData.hamiltonianForm_apply] using hH (1 : ℂ)
  · simpa [PolygonData.hamiltonianForm_apply] using hH Complex.I
  · simpa only [descendStablePolygonData, PolygonData.pullback_complexStructure,
      Function.comp_def, F, N] using hNStr.comp hF hFmaps
  · intro i
    let Aend : Set (A × (ℝ × ℝ)) := U ×ˢ endHalfStrip (decide (i = 0))
    let Fend : A × (ℝ × ℝ) → A × ℂ := fun p ↦ (p.1, ((P (N p.1)).endChart i).toFun p.2)
    have hFend : ContDiffOn ℝ ∞ Fend Aend := contDiffOn_fst.prodMk (hNEnds i)
    have hFendMaps : MapsTo Fend Aend (U ×ˢ closedDisc) := fun p hp ↦
      ⟨hp.1, (((P (N p.1)).endChart i).mapsTo_surface hp.2).1⟩
    simpa only [descendStablePolygonData, PolygonData.pullback_endChart_apply,
      Function.comp_def, Fend, N] using (stableNormalizer_inv_contDiffOn hn hd).comp hFend hFendMaps

end JainFirst.NativeInterface.V2
